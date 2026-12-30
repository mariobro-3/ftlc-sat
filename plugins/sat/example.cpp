// Example usage with FTLC built with plugins/sat/sat.cpp:
//   ./ftlc-plugins plugins/sat/example.cpp -o sat_example && ./sat_example

#include <cstdio>

struct [[sat::require("zero_dsp -> !uses_fp64")]]
       [[sat::veto("paywall_only & open_release")]]
       [[sat::exhaustive]]
AripTileConfig {
    bool zero_dsp;
    bool uses_fp64;
    bool paywall_only;
    bool open_release;
};

int main() {
    constexpr auto rule = sat`
        vars: a, b, c, guard;
        require: maj3(a, b, c) -> guard;
        veto: a & b & !guard;
        check_sat;
        check_tautology: (a & b) -> guard;
    `;

    static_assert(rule.satisfiable);
    static_assert(rule.accepts(0b1011u));   // a=1, b=1, c=0, guard=1 -> accepted
    static_assert(!rule.accepts(0b0011u));  // a=1, b=1, c=0, guard=0 -> vetoed

    std::printf("SAT rule compiled: %u vars, %u clauses, witness=0x%x\n",
                rule.num_vars, rule.num_clauses, rule.witness_mask);
    return 0;
}
