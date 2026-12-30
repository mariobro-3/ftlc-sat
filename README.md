# ftlc-sat

Zero-dependency **compile-time SAT, tautology proving, and branchless boolean rule lowering** plugin for [FTLC](https://github.com/rysana-os/ftlc), ported from ARIP's RISA v0.2 `SEQ_MODE_SAT_BCP` 64-bit bitset SAT engine (`32 vars × 256 clauses`).

![FTLC + ARIP Benchmark Comparison](assets/ftlc_sat_benchmark.png)

## What It Gives FTLC

1. **``sat`...` `` compile-time literal DSL** with 1-var macro-gate Tseitin packing (`maj3`, `xor3`, `mux`, `at_least_2`):
   - `check_sat;` rejects contradictory rule sets at compile time.
   - `check_tautology: <expr>;` proves implications at compile time or emits a caret diagnostic with a concrete counterexample assignment.
   - Compiles rules with `<= 6` variables down to a **1-instruction 64-bit `truth_mask64` lookup** (`(truth_mask64 >> m) & 1`), and rules with `7..32` variables to `constexpr` 64-bit bitset BCP (`accepts(mask)`).
2. **Whole-program struct & enum invariant checking** via `[[sat::require("...")]]`, `[[sat::veto("...")]]`, and `[[sat::exhaustive]]`.
3. **Machine-readable proof witness emission** (`sat_proof.json`) written alongside the binary (`<out>.out/sat_proof.json`) with variable compression stats and concrete satisfying witnesses.

## Quick Example

```cpp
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
```

### Real `ftlc-plugins` Diagnostics (Verified on FTLC 0.5.5)

If a tautology fails:
```text
build/bad_tautology.cpp:5:25: error: tautology check failed: counterexample {a=1, b=0, c=0, guard=0}
  5 │         check_tautology: (a | b) -> guard;
    │                         ^
    note: in expansion of literal from plugin sat
```

If struct invariants contradict:
```text
build/bad_struct.cpp:3:1: error: 'BrokenConfig' has contradictory [[sat::...]] invariants (UNSATISFIABLE)
  3 │ BrokenConfig {
    │ ^^^^^^^^^^^^
```

And on clean builds, `sat_proof.json` is emitted automatically:
```json
{"ftlc_sat_proofs": 1, "declarations": [
  {"name": "AripTileConfig", "user_vars": 4, "packed_vars": 6, "naive_vars": 6, "clauses": 8, "satisfiable": true, "witness": "{zero_dsp=1, uses_fp64=0, paywall_only=1, open_release=0}"}
]}
```

## Install Into `rysana-os/ftlc` (3 Steps)

1. Copy `plugins/sat/sat.cpp` into your `ftlc/plugins/sat/` directory.
2. Add `#include "sat/sat.cpp"` to `plugins/ftlc_plugins.inc`.
3. Rebuild `ftlc-plugins` (takes ~1.7s with `ftlc 0.5.5`):
   - **Linux / macOS:** `sh plugins/build.sh`
   - **Windows x64 (with `ftlc 0.5.5`):**
     ```powershell
     ftlc -std=c++23 -O3 -DFTLC_PLUGINS -DFTL_ARCH_X64 -DFTL_OS_WINDOWS -Isrc -Iplugins -Ibuild/gen src/unity.cpp -o ftlc-plugins.exe
     .\ftlc-plugins.exe --plugins
     ```
     *(Tip on Windows: clone `rysana-os/ftlc` with `git config core.autocrlf false` so `mkembed` and `mkimage` hash LF source bytes identically.)*

## Measured Benchmarks (FTLC 0.5.5 x64-windows vs MSVC 2022 `/O2`)

All numbers measured on the same machine (`bench/bench_sat.cpp`, 50M randomized evaluations, bit-exact parity across all 64 truth-table states, `FTLC_NOCACHE=1` cold compiles):

| Metric | Baseline | `ftlc-sat` (FTLC 0.5.5 `-O3`) | Improvement |
| --- | ---: | ---: | ---: |
| Cold compile + native link (`-O3`/`/O2`) | `627.9 ms` (MSVC `/O2`, no proof) | **`20.3 ms`** (with SAT + tautology proof) | **30.9× faster** |
| Standalone executable size | `141.8 KB` (MSVC `/O2`) | **`41.5 KB`** | **3.4× smaller** |
| Policy eval vs runtime CNF BCP | `51.49 ns / eval` (`19.4 M/s`) | **`1.25 ns / eval`** (`801.3 M/s`) | **41.3× faster** |
| Policy eval vs handwritten C++ (FTLC `-O3`) | `8.83 ns / eval` (`113.3 M/s`) | **`1.25 ns / eval`** (`801.3 M/s`) | **7.1× faster** |
| Policy eval vs handwritten C++ (MSVC `/O2`) | `10.59 ns / eval` (`94.4 M/s`) | **`1.25 ns / eval`** (`801.3 M/s`) | **8.5× faster** |
| Macro-gate Tseitin variables (`maj3`/`xor3`/`mux`/`at_least_2`) | `32 vars` (naive 2-input Tseitin) | **`16 vars`** (49 clauses) | **2.0× denser** |

## License

MIT — same as FTLC's `plugins/` directory.
