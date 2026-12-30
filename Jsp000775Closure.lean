import AbcConjecture.NumberFields.Effective.Main
import Jsp000775Core

namespace Jsp000775Closure

open AbcVojtaHyperbolicity Jsp000775Core

/-- JSP-000775 (two and three consecutive integers):
    For every `δ > 0`, the `{2, 3}`-smooth part of `n(n + 1)` and of `(n - 1)n(n + 1)`
    is `O_δ(n ^ (1 + δ))`.
    Derived unconditionally as a direct corollary of `AbcNumberFields.abcQEff`. -/
theorem jsp_000775_smooth23_consecutive :
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (smooth23Part (n * (n + 1)) : ℝ) ≤ C * (n : ℝ) ^ (1 + δ)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (smooth23Part ((n - 1) * n * (n + 1)) : ℝ) ≤ C * (n : ℝ) ^ (1 + δ)) :=
  ⟨jsp_000775_two_consecutive_of_abcQEff AbcNumberFields.abcQEff,
   jsp_000775_three_consecutive_of_abcQEff AbcNumberFields.abcQEff⟩

#print axioms jsp_000775_smooth23_consecutive

end Jsp000775Closure
