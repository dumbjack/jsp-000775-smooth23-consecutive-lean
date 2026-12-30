# JSP-000775: $\{2,3\}$-Smooth Part of Products of Consecutive Integers (Lean 4)

Formal Lean 4 proof of **`JSP-000775`**: letting $s_{2,3}(m) = 2^{v_2(m)} 3^{v_3(m)}$ denote the part of $m$ supported on powers of $2$ and $3$, for every $\delta > 0$ there exists $C > 0$ such that

$$s_{2,3}(n(n+1)) \le C \cdot n^{1 + \delta} \quad (n \ge 1), \qquad s_{2,3}((n-1)n(n+1)) \le C \cdot n^{1 + \delta} \quad (n \ge 2).$$

## Architecture

- **`Jsp000775Core.lean`** (original): proves the exact prime-factorization inequality $\operatorname{rad}(m) \cdot s_{2,3}(m) \le 6m$ and deduces the $O_\delta(n^{1+\delta})$ bounds for both two consecutive integers ($1 + n = n + 1$) and three consecutive integers ($1 + (n^2 - 1) = n^2$) from `AbcVojtaHyperbolicity.AbcQEff`.
- **`Jsp000775Closure.lean`**: instantiates both theorems with `AbcNumberFields.abcQEff` from [`constantterm/gln`](https://github.com/constantterm/gln) (commit `9924a353b78b2920c20fdf585ae0e302d6206451`, Apache-2.0) in Lean 4 (`v4.34.1`).

## Verification

Compiled against `constantterm/gln@9924a353b78b2920c20fdf585ae0e302d6206451` (`lake build Jsp000775Closure`, exit code 0, zero errors, zero warnings, zero `sorry`/`admit`/custom axioms):

```text
'Jsp000775Closure.jsp_000775_smooth23_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Attribution & License

Licensed under the Apache License, Version 2.0 (see `LICENSE` and `NOTICE`). Upstream effective *abc* (`AbcNumberFields.abcQEff`) is imported from [`constantterm/gln`](https://github.com/constantterm/gln) under Apache-2.0.
