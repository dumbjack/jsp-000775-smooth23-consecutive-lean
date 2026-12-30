# JSP-000775 / Erdős #933 (Upper Bound): $\{2,3\}$-Smooth Part of Products of Consecutive Integers (Lean 4)

Independent Lean 4 formalization of the **Mahler-type upper bound** on the $\{2,3\}$-smooth part of products of two and three consecutive integers, derived from effective *abc* (`AbcNumberFields.abcQEff`). Letting $s_{2,3}(m) = 2^{v_2(m)} 3^{v_3(m)}$ denote the part of $m$ supported on powers of $2$ and $3$, we prove that for every $\delta > 0$ there exists $C > 0$ such that

$$s_{2,3}(n(n+1)) \le C \cdot n^{1 + \delta} \quad (n \ge 1), \qquad s_{2,3}((n-1)n(n+1)) \le C \cdot n^{1 + \delta} \quad (n \ge 2).$$

## Scope & Mathematical Status Note

- **Does NOT resolve the open conjecture in JSP-000775 (Erdős Problem #933).** The open question of Erdős Problem #933 asks the **lower-bound** problem of whether
  $$\limsup_{n \to \infty} \frac{s_{2,3}(n(n+1))}{n \log n} = \infty$$
  (formalized in `google-deepmind/formal-conjectures` as `Erdos933.erdos_933`). That lower-bound question is not implied by *abc* and remains open.
- **What this repository proves.** It formalizes the complementary **upper bound** $s_{2,3}(n(n+1)) \ll_\delta n^{1+\delta}$ — a classical result originally due to Mahler (`Erdos933.erdos_933.variants.mahler`) — together with the matching upper bound $s_{2,3}((n-1)n(n+1)) \ll_\delta n^{1+\delta}$ for three consecutive integers, via an explicit *abc* proof in Lean 4.
- This repository is maintained as an independent Lean 4 formalization record and does not claim priority or completion of the open lower-bound problem in `JSP-000775`.

## Architecture

- **`Jsp000775Core.lean`** (original): proves the exact prime-factorization inequality $\operatorname{rad}(m) \cdot s_{2,3}(m) \le 6m$ and deduces the $O_\delta(n^{1+\delta})$ upper bounds for both two consecutive integers ($1 + n = n + 1$) and three consecutive integers ($1 + (n^2 - 1) = n^2$) from `AbcVojtaHyperbolicity.AbcQEff`.
- **`Jsp000775Closure.lean`**: instantiates both theorems with `AbcNumberFields.abcQEff` from [`constantterm/gln`](https://github.com/constantterm/gln) (commit `9924a353b78b2920c20fdf585ae0e302d6206451`, Apache-2.0) in Lean 4 (`v4.34.1`).

## Verification

Compiled against `constantterm/gln@9924a353b78b2920c20fdf585ae0e302d6206451` (`lake build Jsp000775Closure`, exit code 0, zero errors, zero warnings, zero `sorry`/`admit`/custom axioms):

```text
'Jsp000775Closure.jsp_000775_smooth23_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Attribution & License

Licensed under the Apache License, Version 2.0 (see `LICENSE` and `NOTICE`). Upstream effective *abc* (`AbcNumberFields.abcQEff`) is imported from [`constantterm/gln`](https://github.com/constantterm/gln) under Apache-2.0.
