// MIT License, see LICENSE
// Copyright (c) 2026 ARIP / Rysana FTLC Contributors
//
// Compile-time bounded SAT / Macro-Gate Tseitin / Dead-End Quarantine plugin for FTLC.
// Ported from ARIP RISA v0.2 SEQ_MODE_SAT_BCP (32 vars x 256 clauses, 64-bit packed clause words).

#include "plugin/plugin.h"

#include <bit>
#include <cstdint>

namespace Ftl::Plugins::Sat {
using Ftl::Plugin::Attr;
using Ftl::Plugin::Decl;
using Ftl::Plugin::Diags;
using Ftl::Plugin::Field;
using Ftl::Plugin::Files;
using Ftl::Plugin::LiteralIn;
using Ftl::Plugin::Out;
using Ftl::Plugin::Program;

inline constexpr const char* support = R"(namespace sat {
template <std::size_t N>
struct CompiledRule {
    std::uint32_t num_vars = 0;
    std::uint32_t num_clauses = 0;
    bool satisfiable = false;
    std::uint32_t witness_mask = 0;
    std::uint32_t essential_mask = 0;
    std::uint64_t truth_mask64 = 0;
    std::array<std::uint64_t, N> clauses{};

    // Exact constexpr evaluation:
    // - num_vars <= 6: 1-instruction 64-bit bitmask lookup (FTLC ValueTables style)
    // - num_vars > 6:  exact RISA SEQ_MODE_SAT_BCP unit propagation over Tseitin aux vars
    constexpr bool accepts(std::uint32_t assign_mask) const noexcept {
        if (num_vars <= 6u) {
            const std::uint32_t m = assign_mask & ((1u << num_vars) - 1u);
            return ((truth_mask64 >> m) & 1ull) != 0ull;
        }
        const std::uint32_t umask = num_vars == 32u ? 0xFFFFFFFFu : ((1u << num_vars) - 1u);
        std::uint32_t val_t = assign_mask & umask;
        std::uint32_t val_f = (~assign_mask) & umask;
        bool changed = true;
        while (changed) {
            changed = false;
            for (std::size_t i = 0; i < num_clauses; ++i) {
                const std::uint64_t w = clauses[i];
                const std::uint32_t pos = static_cast<std::uint32_t>(w & 0xFFFFFFFFull);
                const std::uint32_t neg = static_cast<std::uint32_t>(w >> 32);
                if ((pos & val_t) || (neg & val_f)) continue;
                const std::uint32_t u_pos = pos & ~val_f;
                const std::uint32_t u_neg = neg & ~val_t;
                const std::uint32_t total = static_cast<std::uint32_t>(std::popcount(u_pos) + std::popcount(u_neg));
                if (total == 0u) return false;
                if (total == 1u) {
                    if (u_pos) val_t |= u_pos;
                    else val_f |= u_neg;
                    changed = true;
                }
            }
        }
        return true;
    }
};
}
)";

// ---------------------------------------------------------------------------
// 1. ARIP RISA v0.2 64-bit Bitset SAT/BCP Engine (32 vars x 256 clauses)
// ---------------------------------------------------------------------------

constexpr u32 max_vars = 32;
constexpr u32 max_clauses = 256;

struct Lit {
    u32 var = 0;
    bool neg = false;
    constexpr Lit operator~() const noexcept { return {var, !neg}; }
};

struct SolveResult {
    bool sat = false;
    u32 model_mask = 0;
    u32 bcp_steps = 0;
    u32 decisions = 0;
};

struct Cnf {
    Vec<String> var_names;
    Vec<u64> clauses;
    u32 naive_vars_equiv = 0;

    i32 find_var(StringView name) const noexcept {
        for (usize i = 0; i < var_names.size(); ++i)
            if (var_names[i] == name) return i32(i);
        return -1;
    }

    i32 add_var(StringView name) {
        if (i32 id = find_var(name); id >= 0) return id;
        if (var_names.size() >= max_vars) return -1;
        i32 id = i32(var_names.size());
        var_names.push_back(String(name));
        ++naive_vars_equiv;
        return id;
    }

    i32 new_aux(StringView prefix, u32 naive_cost = 1) {
        if (var_names.size() >= max_vars) return -1;
        i32 id = i32(var_names.size());
        var_names.push_back("__" + String(prefix) + "_" + std::to_string(id));
        naive_vars_equiv += naive_cost;
        return id;
    }

    bool add_clause(InitList<Lit> lits) {
        u32 pos = 0, neg = 0;
        for (Lit l : lits) {
            u32 bit = u32{1} << l.var;
            if (l.neg) neg |= bit;
            else pos |= bit;
        }
        if (pos & neg) return true;  // tautological clause
        if (clauses.size() >= max_clauses) return false;
        clauses.push_back((u64(neg) << 32) | u64(pos));
        return true;
    }

    bool add_clause_vec(const Vec<Lit>& lits) {
        u32 pos = 0, neg = 0;
        for (Lit l : lits) {
            u32 bit = u32{1} << l.var;
            if (l.neg) neg |= bit;
            else pos |= bit;
        }
        if (pos & neg) return true;
        if (clauses.size() >= max_clauses) return false;
        clauses.push_back((u64(neg) << 32) | u64(pos));
        return true;
    }

    // 1-var Macro-Gate Tseitin encodings (ARIP RISA SAT compression)
    bool g_and(Lit a, Lit b, Lit& out) {
        i32 y = new_aux("and", 1);
        if (y < 0) return false;
        out = {u32(y), false};
        return add_clause({~out, a}) && add_clause({~out, b}) && add_clause({out, ~a, ~b});
    }

    bool g_or(Lit a, Lit b, Lit& out) {
        i32 y = new_aux("or", 1);
        if (y < 0) return false;
        out = {u32(y), false};
        return add_clause({out, ~a}) && add_clause({out, ~b}) && add_clause({~out, a, b});
    }

    bool g_xor(Lit a, Lit b, Lit& out) {
        i32 y = new_aux("xor", 3);
        if (y < 0) return false;
        out = {u32(y), false};
        return add_clause({~out, a, b}) && add_clause({~out, ~a, ~b}) && add_clause({out, ~a, b}) &&
               add_clause({out, a, ~b});
    }

    // 1-var MAJ3(a, b, c): 6 clauses vs 5 naive Tseitin variables
    bool g_maj3(Lit a, Lit b, Lit c, Lit& out) {
        i32 y = new_aux("maj3", 5);
        if (y < 0) return false;
        out = {u32(y), false};
        return add_clause({~a, ~b, out}) && add_clause({~a, ~c, out}) && add_clause({~b, ~c, out}) &&
               add_clause({a, b, ~out}) && add_clause({a, c, ~out}) && add_clause({b, c, ~out});
    }

    // 1-var XOR3(a, b, c): 8 clauses vs 6 naive Tseitin variables
    bool g_xor3(Lit a, Lit b, Lit c, Lit& out) {
        i32 y = new_aux("xor3", 6);
        if (y < 0) return false;
        out = {u32(y), false};
        return add_clause({~a, ~b, ~c, out}) && add_clause({~a, b, c, out}) && add_clause({a, ~b, c, out}) &&
               add_clause({a, b, ~c, out}) && add_clause({a, b, c, ~out}) && add_clause({a, ~b, ~c, ~out}) &&
               add_clause({~a, b, ~c, ~out}) && add_clause({~a, ~b, c, ~out});
    }

    // 1-var MUX(sel, t, f): 4 clauses vs 3 naive Tseitin variables
    bool g_mux(Lit sel, Lit t, Lit f, Lit& out) {
        i32 y = new_aux("mux", 3);
        if (y < 0) return false;
        out = {u32(y), false};
        return add_clause({~sel, ~t, out}) && add_clause({~sel, t, ~out}) && add_clause({sel, ~f, out}) &&
               add_clause({sel, f, ~out});
    }

    // 1-var AT_LEAST_2(lits...): pairwise direct encoding
    bool g_at_least_2(const Vec<Lit>& xs, Lit& out) {
        i32 y = new_aux("ge2", xs.size() >= 2 ? u32(xs.size() * (xs.size() - 1) / 2) : 1);
        if (y < 0) return false;
        out = {u32(y), false};
        for (usize i = 0; i < xs.size(); ++i)
            for (usize j = i + 1; j < xs.size(); ++j)
                if (!add_clause({~xs[i], ~xs[j], out})) return false;
        for (usize skip = 0; skip < xs.size(); ++skip) {
            Vec<Lit> cl;
            cl.push_back(~out);
            for (usize i = 0; i < xs.size(); ++i)
                if (i != skip) cl.push_back(xs[i]);
            if (!add_clause_vec(cl)) return false;
        }
        return true;
    }
};

// Bit-exact RISA SEQ_MODE_SAT_BCP unit propagation
bool bcp(const Vec<u64>& clauses, u32& val_t, u32& val_f, u32& steps) noexcept {
    bool changed = true;
    while (changed) {
        changed = false;
        ++steps;
        for (u64 w : clauses) {
            u32 pos = u32(w & 0xFFFFFFFFull);
            u32 neg = u32(w >> 32);
            if ((pos & val_t) || (neg & val_f)) continue;  // satisfied
            u32 u_pos = pos & ~val_f;
            u32 u_neg = neg & ~val_t;
            u32 total = u32(std::popcount(u_pos) + std::popcount(u_neg));
            if (total == 0) return false;  // conflict
            if (total == 1) {
                if (u_pos) val_t |= u_pos;
                else val_f |= u_neg;
                changed = true;
            }
        }
    }
    return true;
}

bool dpll(const Vec<u64>& clauses, u32 nvars, u32 val_t, u32 val_f, SolveResult& res) noexcept {
    if (!bcp(clauses, val_t, val_f, res.bcp_steps)) return false;
    u32 all_mask = nvars == 32 ? 0xFFFFFFFFu : ((u32{1} << nvars) - 1u);
    u32 unassigned = all_mask & ~(val_t | val_f);
    if (unassigned == 0) {
        res.sat = true;
        res.model_mask = val_t;
        return true;
    }
    if (res.decisions > 65536) return false;
    u32 bit = u32{1} << std::countr_zero(unassigned);
    ++res.decisions;
    if (dpll(clauses, nvars, val_t | bit, val_f, res)) return true;
    return dpll(clauses, nvars, val_t, val_f | bit, res);
}

SolveResult solve_cnf(const Vec<u64>& clauses, u32 nvars, u32 assume_t = 0, u32 assume_f = 0) noexcept {
    SolveResult r{};
    dpll(clauses, nvars, assume_t, assume_f, r);
    return r;
}

String format_model(const Vec<String>& names, u32 user_vars, u32 mask) {
    String s = "{";
    for (u32 i = 0; i < user_vars && i < names.size(); ++i) {
        if (i) s += ", ";
        s += names[i] + "=" + ((mask >> i) & 1u ? "1" : "0");
    }
    s += "}";
    return s;
}

// ---------------------------------------------------------------------------
// 2. Concise Boolean & Macro-Gate DSL Parser (no exceptions, byte-offset diags)
// ---------------------------------------------------------------------------
// Grammar:
//   stmt := 'vars' ':' ident (',' ident)* ';'
//         | 'require' ':' expr ';'
//         | 'rule' ':' expr ';'
//         | 'veto' ':' expr ';'
//         | 'check_sat' ';'
//         | 'check_tautology' ':' expr ';'
//   expr := iff_expr
//   iff_expr := imp_expr ('<->' imp_expr)*
//   imp_expr := or_expr ('->' imp_expr)?
//   or_expr  := xor_expr ('|' xor_expr)*
//   xor_expr := and_expr ('^' and_expr)*
//   and_expr := unary ('&' unary)*
//   unary    := ('!' | '~') unary | primary
//   primary  := '(' expr ')'
//             | ('maj3' | 'xor3' | 'mux' | 'at_least_2') '(' expr (',' expr)* ')'
//             | ident

bool is_space(char c) noexcept { return c == ' ' || c == '\t' || c == '\n' || c == '\r'; }
bool is_id0(char c) noexcept { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'; }
bool is_id(char c) noexcept { return is_id0(c) || (c >= '0' && c <= '9'); }

struct Parser {
    StringView s;
    Cnf& cnf;
    Diags& diags;
    u32 i = 0;
    bool ok = true;
    bool allow_implicit_vars = false;
    u32 user_vars = 0;
    bool want_check_sat = false;
    Vec<Pair<u32, Lit>> tautology_checks;

    void skip() noexcept {
        while (i < s.size()) {
            if (is_space(s[i])) {
                ++i;
            } else if (i + 1 < s.size() && s[i] == '/' && s[i + 1] == '/') {
                while (i < s.size() && s[i] != '\n') ++i;
            } else {
                break;
            }
        }
    }

    char at() const noexcept { return i < s.size() ? s[i] : '\0'; }

    bool consume(StringView tok) noexcept {
        skip();
        if (s.substr(i).starts_with(tok)) {
            i += u32(tok.size());
            return true;
        }
        return false;
    }

    void fail(u32 where, StringView msg, u32 len = 1) {
        if (ok) diags.error(where, msg, len);
        ok = false;
    }

    StringView read_ident(u32& pos) {
        skip();
        pos = i;
        if (i >= s.size() || !is_id0(s[i])) return {};
        while (i < s.size() && is_id(s[i])) ++i;
        return s.substr(pos, i - pos);
    }

    Lit parse_primary() {
        skip();
        u32 b = i;
        if (at() == '(') {
            ++i;
            Lit e = parse_expr();
            if (ok && !consume(")")) fail(b, "unclosed '(' in sat expression");
            return e;
        }
        u32 id_pos = 0;
        StringView id = read_ident(id_pos);
        if (id.empty()) {
            fail(b, "expected a variable name, macro gate, or '('");
            return {};
        }
        skip();
        if (at() == '(') {
            ++i;
            Vec<Lit> args;
            if (!consume(")")) {
                for (;;) {
                    args.push_back(parse_expr());
                    if (!ok) return {};
                    if (consume(",")) continue;
                    if (consume(")")) break;
                    fail(i, "expected ',' or ')' in macro-gate call");
                    return {};
                }
            }
            Lit out{};
            if (id == "maj3") {
                if (args.size() != 3) return fail(id_pos, "maj3 takes exactly 3 arguments", u32(id.size())), Lit{};
                if (!cnf.g_maj3(args[0], args[1], args[2], out))
                    return fail(id_pos, "SAT variable/clause limit exceeded (max 32 vars, 256 clauses)"), Lit{};
                return out;
            }
            if (id == "xor3") {
                if (args.size() != 3) return fail(id_pos, "xor3 takes exactly 3 arguments", u32(id.size())), Lit{};
                if (!cnf.g_xor3(args[0], args[1], args[2], out))
                    return fail(id_pos, "SAT variable/clause limit exceeded (max 32 vars, 256 clauses)"), Lit{};
                return out;
            }
            if (id == "mux") {
                if (args.size() != 3) return fail(id_pos, "mux(sel, t, f) takes exactly 3 arguments", u32(id.size())), Lit{};
                if (!cnf.g_mux(args[0], args[1], args[2], out))
                    return fail(id_pos, "SAT variable/clause limit exceeded (max 32 vars, 256 clauses)"), Lit{};
                return out;
            }
            if (id == "at_least_2") {
                if (args.size() < 2 || args.size() > 6)
                    return fail(id_pos, "at_least_2 takes between 2 and 6 arguments", u32(id.size())), Lit{};
                if (!cnf.g_at_least_2(args, out))
                    return fail(id_pos, "SAT variable/clause limit exceeded (max 32 vars, 256 clauses)"), Lit{};
                return out;
            }
            fail(id_pos, "unknown macro gate '" + String(id) + "' (expected maj3, xor3, mux, or at_least_2)", u32(id.size()));
            return {};
        }

        i32 v = cnf.find_var(id);
        if (v < 0) {
            if (!allow_implicit_vars) {
                fail(id_pos, "undeclared SAT variable '" + String(id) + "' (declare it in 'vars: ...;')", u32(id.size()));
                return {};
            }
            v = cnf.add_var(id);
            if (v < 0) {
                fail(id_pos, "more than 32 SAT variables (RISA SEQ_MODE_SAT_BCP limit)", u32(id.size()));
                return {};
            }
            user_vars = u32(cnf.var_names.size());
        }
        return {u32(v), false};
    }

    Lit parse_unary() {
        skip();
        if (at() == '!' || at() == '~') {
            ++i;
            return ~parse_unary();
        }
        return parse_primary();
    }

    Lit parse_and() {
        Lit lhs = parse_unary();
        while (ok) {
            skip();
            if (at() == '&') {
                ++i;
                if (at() == '&') ++i;
                Lit rhs = parse_unary();
                if (!ok) return {};
                Lit out{};
                if (!cnf.g_and(lhs, rhs, out)) return fail(i, "SAT limit exceeded"), Lit{};
                lhs = out;
            } else {
                break;
            }
        }
        return lhs;
    }

    Lit parse_xor() {
        Lit lhs = parse_and();
        while (ok) {
            skip();
            if (at() == '^') {
                ++i;
                Lit rhs = parse_and();
                if (!ok) return {};
                Lit out{};
                if (!cnf.g_xor(lhs, rhs, out)) return fail(i, "SAT limit exceeded"), Lit{};
                lhs = out;
            } else {
                break;
            }
        }
        return lhs;
    }

    Lit parse_or() {
        Lit lhs = parse_xor();
        while (ok) {
            skip();
            if (at() == '|') {
                ++i;
                if (at() == '|') ++i;
                Lit rhs = parse_xor();
                if (!ok) return {};
                Lit out{};
                if (!cnf.g_or(lhs, rhs, out)) return fail(i, "SAT limit exceeded"), Lit{};
                lhs = out;
            } else {
                break;
            }
        }
        return lhs;
    }

    Lit parse_imp() {
        Lit lhs = parse_or();
        if (ok && consume("->")) {
            Lit rhs = parse_imp();
            if (!ok) return {};
            Lit out{};
            if (!cnf.g_or(~lhs, rhs, out)) return fail(i, "SAT limit exceeded"), Lit{};
            return out;
        }
        return lhs;
    }

    Lit parse_expr() {
        Lit lhs = parse_imp();
        while (ok && consume("<->")) {
            Lit rhs = parse_imp();
            if (!ok) return {};
            Lit x{};
            if (!cnf.g_xor(lhs, rhs, x)) return fail(i, "SAT limit exceeded"), Lit{};
            lhs = ~x;
        }
        return lhs;
    }

    void parse_program() {
        for (;;) {
            skip();
            if (i >= s.size()) break;
            u32 kw_pos = 0;
            StringView kw = read_ident(kw_pos);
            if (kw == "vars") {
                if (!consume(":")) return fail(i, "expected ':' after 'vars'");
                for (;;) {
                    u32 vp = 0;
                    StringView name = read_ident(vp);
                    if (name.empty()) return fail(vp, "expected a variable name in 'vars:'");
                    if (cnf.add_var(name) < 0)
                        return fail(vp, "more than 32 SAT variables (RISA limit)", u32(name.size()));
                    user_vars = u32(cnf.var_names.size());
                    if (consume(",")) continue;
                    if (consume(";")) break;
                    return fail(i, "expected ',' or ';' in 'vars:' declaration");
                }
            } else if (kw == "require" || kw == "rule") {
                if (!consume(":")) return fail(i, "expected ':' after '" + String(kw) + "'");
                Lit e = parse_expr();
                if (!ok) return;
                if (!cnf.add_clause({e})) return fail(kw_pos, "SAT clause limit exceeded (max 256)");
                if (!consume(";")) return fail(i, "expected ';' after constraint");
            } else if (kw == "veto") {
                if (!consume(":")) return fail(i, "expected ':' after 'veto'");
                Lit e = parse_expr();
                if (!ok) return;
                if (!cnf.add_clause({~e})) return fail(kw_pos, "SAT clause limit exceeded (max 256)");
                if (!consume(";")) return fail(i, "expected ';' after veto");
            } else if (kw == "check_sat") {
                want_check_sat = true;
                if (!consume(";")) return fail(i, "expected ';' after 'check_sat'");
            } else if (kw == "check_tautology") {
                if (!consume(":")) return fail(i, "expected ':' after 'check_tautology'");
                u32 ep = i;
                Lit e = parse_expr();
                if (!ok) return;
                tautology_checks.push_back({ep, e});
                if (!consume(";")) return fail(i, "expected ';' after 'check_tautology'");
            } else {
                return fail(kw_pos, "unknown sat directive '" + String(kw) +
                                        "' (expected vars, require, rule, veto, check_sat, or check_tautology)",
                            u32(kw.size() ? kw.size() : 1));
            }
        }
    }
};

// Minimal essential variable mask: a user variable is essential if flipping its value
// can change satisfiability of at least one clause.
u32 compute_essential_mask(const Vec<u64>& clauses, u32 user_vars) noexcept {
    u32 mask = 0;
    for (u64 w : clauses) mask |= u32(w & 0xFFFFFFFFull) | u32(w >> 32);
    u32 user_mask = user_vars == 32 ? 0xFFFFFFFFu : ((u32{1} << user_vars) - 1u);
    return mask & user_mask;
}

// ---------------------------------------------------------------------------
// 3. Literal Hook: sat`vars: a, b, c; require: maj3(a, b, c); veto: a & !b; check_sat;`
// ---------------------------------------------------------------------------

void literal(const LiteralIn& in, Out& out) {
    Cnf cnf;
    Parser p{in.text, cnf, out};
    p.parse_program();
    if (!p.ok) return;

    u32 nvars = u32(cnf.var_names.size());
    SolveResult sr = solve_cnf(cnf.clauses, nvars);
    if (p.want_check_sat && !sr.sat) {
        out.error(0, "SAT constraint set is UNSATISFIABLE (no valid assignment exists across " +
                         std::to_string(p.user_vars) + " variables and " + std::to_string(cnf.clauses.size()) +
                         " clauses)");
        return;
    }

    for (auto [ep, goal] : p.tautology_checks) {
        Vec<u64> neg_clauses = cnf.clauses;
        u32 bit = u32{1} << goal.var;
        neg_clauses.push_back(goal.neg ? u64(bit) : (u64(bit) << 32));
        SolveResult ce = solve_cnf(neg_clauses, nvars);
        if (ce.sat) {
            out.error(ep, "tautology check failed: counterexample " +
                              format_model(cnf.var_names, p.user_vars, ce.model_mask));
            return;
        }
    }

    u32 ess = compute_essential_mask(cnf.clauses, p.user_vars);
    u64 truth64 = 0;
    if (p.user_vars <= 6) {
        u32 limit = u32{1} << p.user_vars;
        u32 umask = limit - 1u;
        for (u32 m = 0; m < limit; ++m) {
            if (solve_cnf(cnf.clauses, nvars, m, (~m) & umask).sat) truth64 |= u64{1} << m;
        }
    }
    usize ncl = cnf.clauses.size();
    String code = "::sat::CompiledRule<" + std::to_string(ncl ? ncl : 1) + ">{";
    code += std::to_string(p.user_vars) + "u, ";
    code += std::to_string(ncl) + "u, ";
    code += sr.sat ? "true, " : "false, ";
    code += std::to_string(sr.sat ? (sr.model_mask & (p.user_vars == 32 ? 0xFFFFFFFFu : ((u32{1} << p.user_vars) - 1u))) : 0u) + "u, ";
    code += std::to_string(ess) + "u, ";
    code += std::to_string(truth64) + "ull, {";
    for (usize k = 0; k < ncl; ++k) {
        if (k) code += ", ";
        code += std::to_string(cnf.clauses[k]) + "ull";
    }
    if (ncl == 0) code += "0ull";
    code += "}}";
    out.code(code, 0);
}

// ---------------------------------------------------------------------------
// 4. Whole-Program Struct/Enum Invariant Check & JSON Witness Emitter
// ---------------------------------------------------------------------------
// Attributes:
//   [[sat::veto("flag_a & flag_b")]]
//   [[sat::require("flag_a -> flag_c")]]
//   [[sat::exhaustive]]

bool has_sat_attr(const Decl& d) noexcept {
    for (const Attr& a : d.attrs)
        if (a.ns == "sat") return true;
    return false;
}

struct ProofEntry {
    String name;
    u32 user_vars = 0;
    u32 total_vars = 0;
    u32 naive_vars = 0;
    u32 clauses = 0;
    bool sat = false;
    String witness;
};

bool analyze_decl(const Decl& d, Diags* out, ProofEntry* proof) {
    Cnf cnf;
    if (d.is(Decl::Kind::Class)) {
        for (const Field& f : d.fields)
            if (cnf.add_var(f.name) < 0) {
                if (out) out->error(f.pos, "struct '" + d.qualified + "' exceeds 32 SAT flag fields");
                return false;
            }
    } else if (d.is(Decl::Kind::Enum)) {
        for (const auto& e : d.enumerators)
            if (cnf.add_var(e.name) < 0) {
                if (out) out->error(e.pos, "enum '" + d.qualified + "' exceeds 32 SAT enumerators");
                return false;
            }
    } else {
        if (out) out->error(d.pos, "[[sat::...]] attributes apply to structs or enums");
        return false;
    }

    u32 user_vars = u32(cnf.var_names.size());
    bool want_exhaustive = false;
    for (const Attr& a : d.attrs) {
        if (a.ns != "sat") continue;
        if (a.name == "exhaustive") {
            want_exhaustive = true;
            continue;
        }
        if (a.name != "veto" && a.name != "require") {
            if (out) out->error(a.pos, "unknown attribute [[sat::" + String(a.name) + "]]");
            return false;
        }
        if (a.args.size() != 1 || a.args[0].kind != Ftl::Plugin::Value::Kind::String) {
            if (out) out->error(a.pos, "[[sat::" + String(a.name) + "]] expects one string expression");
            return false;
        }
        Diags sub;
        Parser p{a.args[0].s, cnf, sub};
        p.user_vars = user_vars;
        Lit expr = p.parse_expr();
        p.skip();
        if (!p.ok || p.i < a.args[0].s.size()) {
            if (out) {
                if (!sub.messages.empty()) out->error(a.pos, sub.messages[0].text);
                else out->error(a.pos, "unexpected trailing tokens in [[sat::" + String(a.name) + "]]");
            }
            return false;
        }
        bool added = a.name == "veto" ? cnf.add_clause({~expr}) : cnf.add_clause({expr});
        if (!added) {
            if (out) out->error(a.pos, "SAT clause budget (256) exceeded on '" + d.qualified + "'");
            return false;
        }
    }

    SolveResult sr = solve_cnf(cnf.clauses, u32(cnf.var_names.size()));
    if (!sr.sat) {
        if (out)
            out->error(d.pos, "'" + d.qualified + "' has contradictory [[sat::...]] invariants (UNSATISFIABLE)");
        return false;
    }
    if (want_exhaustive && user_vars > 0) {
        // Require at least one non-zero state to be admissible.
        Vec<Lit> non_zero;
        for (u32 v = 0; v < user_vars; ++v) non_zero.push_back({v, false});
        Vec<u64> with_nz = cnf.clauses;
        u32 pos = 0;
        for (Lit l : non_zero) pos |= u32{1} << l.var;
        with_nz.push_back(u64(pos));
        if (!solve_cnf(with_nz, u32(cnf.var_names.size())).sat) {
            if (out)
                out->error(d.pos, "'" + d.qualified + "' marked [[sat::exhaustive]] admits only the all-zero state");
            return false;
        }
    }

    if (proof) {
        proof->name = d.qualified;
        proof->user_vars = user_vars;
        proof->total_vars = u32(cnf.var_names.size());
        proof->naive_vars = cnf.naive_vars_equiv;
        proof->clauses = u32(cnf.clauses.size());
        proof->sat = sr.sat;
        proof->witness = format_model(cnf.var_names, user_vars, sr.model_mask);
    }
    return true;
}

void check(const Program& p, Diags& out) {
    for (const Decl* d : p.decls)
        if (has_sat_attr(*d)) analyze_decl(*d, &out, nullptr);
}

void emit(const Program& p, Files& files) {
    Vec<ProofEntry> proofs;
    for (const Decl* d : p.decls) {
        if (!has_sat_attr(*d)) continue;
        ProofEntry pe;
        if (analyze_decl(*d, nullptr, &pe)) proofs.push_back(std::move(pe));
    }
    if (proofs.empty()) return;
    String json = "{\"ftlc_sat_proofs\": 1, \"declarations\": [\n";
    for (usize i = 0; i < proofs.size(); ++i) {
        const ProofEntry& e = proofs[i];
        json += i ? ",\n" : "";
        json += "  {\"name\": " + Ftl::Plugin::json_string(e.name) +
                ", \"user_vars\": " + std::to_string(e.user_vars) +
                ", \"packed_vars\": " + std::to_string(e.total_vars) +
                ", \"naive_vars\": " + std::to_string(e.naive_vars) +
                ", \"clauses\": " + std::to_string(e.clauses) +
                ", \"satisfiable\": " + (e.sat ? "true" : "false") +
                ", \"witness\": " + Ftl::Plugin::json_string(e.witness) + "}";
    }
    json += "\n]}\n";
    files.write("sat_proof.json", json);
}

}  // namespace Ftl::Plugins::Sat

FTLC_PLUGIN({.name = "sat",
             .support = Ftl::Plugins::Sat::support,
             .literals = {"sat"},
             .named_use = true,
             .literal = Ftl::Plugins::Sat::literal,
             .check = Ftl::Plugins::Sat::check,
             .emit = Ftl::Plugins::Sat::emit,
             .support_headers = {"array", "bit", "cstdint"},
             .attributes = {"veto", "require", "exhaustive"}});
