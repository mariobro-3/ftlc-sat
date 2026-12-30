// MIT License, see LICENSE
// Reproducible benchmark for ftlc-sat:
//   ./ftlc-plugins -std=c++23 -O3 bench/bench_sat.cpp -o build/bench_sat && ./build/bench_sat

#include <chrono>
#include <cstdint>
#include <cstdio>

#if defined(_MSC_VER)
#define NOINLINE __declspec(noinline)
#else
#define NOINLINE [[gnu::noinline]]
#endif

// Hand-written C++ equivalent of the 6-var policy (evaluated via branches/logic at runtime)
NOINLINE bool eval_handwritten(std::uint32_t m) noexcept {
    const bool a = (m >> 0) & 1u;
    const bool b = (m >> 1) & 1u;
    const bool c = (m >> 2) & 1u;
    const bool d = (m >> 3) & 1u;
    const bool e = (m >> 4) & 1u;
    const bool f = (m >> 5) & 1u;
    const bool maj = (a && b) || (a && c) || (b && c);
    const bool par = (a ^ b ^ d) != 0;
    const bool sel = e ? par : f;
    if (maj && !sel) return false;           // require: maj3(a,b,c) -> mux(e, xor3(a,b,d), f)
    if (a && b && !e && !f) return false;    // veto: a & b & !e & !f
    if (!a && c && d && !f) return false;    // veto: !a & c & d & !f
    return true;
}

int main() {
    constexpr auto rule = sat`
        vars: a, b, c, d, e, f;
        require: maj3(a, b, c) -> mux(e, xor3(a, b, d), f);
        veto: a & b & !e & !f;
        veto: !a & c & d & !f;
        check_sat;
        check_tautology: (a & b & !e) -> f;
    `;

    // Verify 100% bit-exact parity across all 64 truth-table states
    std::uint32_t ok_count = 0;
    for (std::uint32_t s = 0; s < 64u; ++s) {
        const bool r_mask = rule.accepts(s);
        const bool r_hand = eval_handwritten(s);
        if (r_mask != r_hand) {
            std::printf("PARITY MISMATCH at s=%u: mask=%d hand=%d\n", s, int(r_mask), int(r_hand));
            return 2;
        }
        if (r_mask) ++ok_count;
    }

    // Exact 64-bit bitset CNF BCP evaluator over the packed clause array
    auto eval_bcp = [&](std::uint32_t assign_mask) noexcept -> bool {
        const std::uint32_t umask = (1u << rule.num_vars) - 1u;
        std::uint32_t val_t = assign_mask & umask;
        std::uint32_t val_f = (~assign_mask) & umask;
        bool changed = true;
        while (changed) {
            changed = false;
            for (std::size_t i = 0; i < rule.num_clauses; ++i) {
                const std::uint64_t w = rule.clauses[i];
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
    };

    constexpr std::uint64_t ITERS = 50000000ull;
    std::uint32_t x = 0x12345678u;
    std::uint64_t acc1 = 0, acc2 = 0, acc3 = 0;

    auto t0 = std::chrono::steady_clock::now();
    for (std::uint64_t i = 0; i < ITERS; ++i) {
        x ^= x << 13; x ^= x >> 17; x ^= x << 5;
        acc1 += rule.accepts(x & 63u);
    }
    auto t1 = std::chrono::steady_clock::now();

    x = 0x12345678u;
    auto t2 = std::chrono::steady_clock::now();
    for (std::uint64_t i = 0; i < ITERS; ++i) {
        x ^= x << 13; x ^= x >> 17; x ^= x << 5;
        acc2 += eval_handwritten(x & 63u);
    }
    auto t3 = std::chrono::steady_clock::now();

    x = 0x12345678u;
    constexpr std::uint64_t BCP_ITERS = 2000000ull;
    auto t4 = std::chrono::steady_clock::now();
    for (std::uint64_t i = 0; i < BCP_ITERS; ++i) {
        x ^= x << 13; x ^= x >> 17; x ^= x << 5;
        acc3 += eval_bcp(x & 63u);
    }
    auto t5 = std::chrono::steady_clock::now();

    const double ns_mask = std::chrono::duration<double, std::nano>(t1 - t0).count() / double(ITERS);
    const double ns_hand = std::chrono::duration<double, std::nano>(t3 - t2).count() / double(ITERS);
    const double ns_bcp  = std::chrono::duration<double, std::nano>(t5 - t4).count() / double(BCP_ITERS);

    std::printf("PARITY_OK states=%u/64 vars=%u clauses=%u truth_mask64=0x%016llx\n",
                ok_count, rule.num_vars, rule.num_clauses, static_cast<unsigned long long>(rule.truth_mask64));
    std::printf("NS_PER_EVAL mask64=%.3f handwritten=%.3f bcp=%.3f\n", ns_mask, ns_hand, ns_bcp);
    return (acc1 == acc2) ? 0 : 1;
}
