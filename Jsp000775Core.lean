import AbcConjecture.NumberFields.Foundations.Statement

namespace Jsp000775Core

open AbcVojtaHyperbolicity Real

/-- The `{2, 3}`-smooth part of a natural number `n`:
    `2 ^ v_2(n) * 3 ^ v_3(n)`. -/
def smooth23Part (n : ℕ) : ℕ :=
  2 ^ n.factorization 2 * 3 ^ n.factorization 3

/-- Core factorization inequality: `rad(n) * smooth23Part(n) ≤ 6 * n` for all `n > 0`. -/
theorem natRadical_mul_smooth23Part_le {n : ℕ} (hn : 0 < n) :
    natRadical n * smooth23Part n ≤ 6 * n := by
  have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h1 := Nat.prod_factorization_pow_eq_self hn.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using h1
  set S : Finset ℕ := n.primeFactors ∪ {2, 3}
  have hsub_pf : n.primeFactors ⊆ S := Finset.subset_union_left
  have hprod_n : ∏ p ∈ S, p ^ n.factorization p = n := by
    have hsub_eq : ∏ p ∈ n.primeFactors, p ^ n.factorization p =
        ∏ p ∈ S, p ^ n.factorization p := by
      refine Finset.prod_subset hsub_pf fun p _ hp_not => ?_
      have hz : n.factorization p = 0 := by
        by_contra hne
        exact hp_not ((Nat.support_factorization n).symm ▸ Finsupp.mem_support_iff.2 hne)
      rw [hz, pow_zero]
    rw [← hsub_eq, hfac]
  have h2_mem : (2 : ℕ) ∈ S := Finset.mem_union_right _ (by simp)
  have h3_mem : (3 : ℕ) ∈ S := Finset.mem_union_right _ (by simp)
  have hrad_le : natRadical n ≤ ∏ p ∈ S, p := by
    unfold natRadical
    refine Finset.prod_le_prod_of_subset_of_one_le hsub_pf ?_
    intro p hp _
    rcases Finset.mem_union.1 hp with hpf | h23
    · exact (Nat.prime_of_mem_primeFactors hpf).one_lt.le
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h23
      rcases h23 with rfl | rfl <;> norm_num
  have hsmooth_eq : smooth23Part n =
      ∏ p ∈ S, (if p = 2 ∨ p = 3 then p ^ n.factorization p else 1) := by
    have hpair : ({2, 3} : Finset ℕ) ⊆ S := Finset.subset_union_right
    have hsub_eq : ∏ p ∈ S, (if p = 2 ∨ p = 3 then p ^ n.factorization p else 1) =
        ∏ p ∈ ({2, 3} : Finset ℕ), (if p = 2 ∨ p = 3 then p ^ n.factorization p else 1) := by
      symm
      refine Finset.prod_subset hpair ?_
      intro p _ hp_not
      have hne : ¬(p = 2 ∨ p = 3) := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hp_not
      simp [hne]
    rw [hsub_eq, Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]
    simp [smooth23Part]
  have h6_eq : (6 : ℕ) = ∏ p ∈ S, (if p = 2 ∨ p = 3 then p else 1) := by
    have hpair : ({2, 3} : Finset ℕ) ⊆ S := Finset.subset_union_right
    have hsub_eq : ∏ p ∈ S, (if p = 2 ∨ p = 3 then p else 1) =
        ∏ p ∈ ({2, 3} : Finset ℕ), (if p = 2 ∨ p = 3 then p else 1) := by
      symm
      refine Finset.prod_subset hpair ?_
      intro p _ hp_not
      have hne : ¬(p = 2 ∨ p = 3) := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hp_not
      simp [hne]
    rw [hsub_eq, Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]
    norm_num
  have hbound : (∏ p ∈ S, p) * smooth23Part n ≤ 6 * n := by
    calc
      (∏ p ∈ S, p) * smooth23Part n
          = (∏ p ∈ S, p) * (∏ p ∈ S, if p = 2 ∨ p = 3 then p ^ n.factorization p else 1) := by
              rw [hsmooth_eq]
      _ = ∏ p ∈ S, p * (if p = 2 ∨ p = 3 then p ^ n.factorization p else 1) := by
              rw [← Finset.prod_mul_distrib]
      _ ≤ ∏ p ∈ S, (if p = 2 ∨ p = 3 then p else 1) * p ^ n.factorization p := by
              refine Finset.prod_le_prod fun p hp => ?_
              by_cases h23 : p = 2 ∨ p = 3
              · simp only [h23, ↓reduceIte]
                exact Nat.le_refl _
              · simp only [h23, ↓reduceIte, mul_one, one_mul]
                have hpf : p ∈ n.primeFactors := by
                  rcases Finset.mem_union.1 hp with h | h
                  · exact h
                  · exfalso
                    exact h23 (by simpa [Finset.mem_insert, Finset.mem_singleton] using h)
                have he : 1 ≤ n.factorization p :=
                  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 ((Nat.support_factorization n).symm ▸ hpf))
                have hp_pos : 1 ≤ p := (Nat.prime_of_mem_primeFactors hpf).one_lt.le
                calc p = p ^ 1 := (pow_one p).symm
                  _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hp_pos he
      _ = (∏ p ∈ S, if p = 2 ∨ p = 3 then p else 1) * (∏ p ∈ S, p ^ n.factorization p) := by
              rw [Finset.prod_mul_distrib]
      _ = 6 * n := by rw [← h6_eq, hprod_n]
  exact (Nat.mul_le_mul_right _ hrad_le).trans hbound

lemma natRadical_mul_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    natRadical (m * n) ≤ natRadical m * natRadical n := by
  unfold natRadical
  rw [Nat.primeFactors_mul hm.ne' hn.ne']
  have h_eq := Finset.prod_union_inter (s₁ := m.primeFactors) (s₂ := n.primeFactors) (f := id)
  have h_inter_pos : 1 ≤ ∏ p ∈ m.primeFactors ∩ n.primeFactors, p := by
    refine Finset.one_le_prod fun p hp => ?_
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).one_lt.le
  calc
    ∏ p ∈ m.primeFactors ∪ n.primeFactors, p
        ≤ (∏ p ∈ m.primeFactors ∪ n.primeFactors, p) *
            (∏ p ∈ m.primeFactors ∩ n.primeFactors, p) :=
          Nat.le_mul_of_pos_right _ h_inter_pos
    _ = (∏ p ∈ m.primeFactors, p) * (∏ p ∈ n.primeFactors, p) := by
          simpa using h_eq

lemma natRadical_mul_sq_eq (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    natRadical (a * b ^ 2) = natRadical (a * b) := by
  unfold natRadical
  rw [Nat.primeFactors_mul ha.ne' (pow_pos hb 2).ne',
      Nat.primeFactors_pow b (by norm_num),
      Nat.primeFactors_mul ha.ne' hb.ne']

/-- JSP-000775 (Part 1, two consecutive integers):
    For every `δ > 0`, there exists `C > 0` such that for all `n ≥ 1`,
    `smooth23Part (n * (n + 1)) ≤ C * n ^ (1 + δ)`. -/
theorem jsp_000775_two_consecutive_of_abcQEff (h : AbcQEff) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (smooth23Part (n * (n + 1)) : ℝ) ≤ C * (n : ℝ) ^ (1 + δ) := by
  rcases h with ⟨K, _, hK⟩
  intro δ hδ
  set m : ℕ := ⌈(2 : ℝ) / δ⌉₊
  set ε : ℝ := 1 / ((m : ℝ) + 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hε_pos : 0 < ε := by positivity
  have h1e_pos : (0 : ℝ) < 1 + ε := by linarith
  have h2ε_le : 2 * ε ≤ δ := by
    have hceil : (2 : ℝ) / δ ≤ (m : ℝ) := Nat.le_ceil _
    have hlt : (2 : ℝ) / δ ≤ (m : ℝ) + 1 := hceil.trans (by linarith)
    have hmul : (2 : ℝ) ≤ ((m : ℝ) + 1) * δ := (div_le_iff₀ hδ).1 hlt
    rw [show 2 * ε = 2 / ((m : ℝ) + 1) by ring]
    exact (div_le_iff₀ hm_pos).2 (by linarith)
  have habc : NatAt ε (K m : ℝ) := hK m
  set Kr : ℝ := max (K m : ℝ) 1
  have hKr_pos : 0 < Kr := by positivity
  set C : ℝ := (Kr * (6 : ℝ) ^ (1 + ε) * (2 : ℝ) ^ ε) ^ (1 / (1 + ε))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hkey := habc 1 n (n + 1) Nat.one_pos hn (Nat.coprime_one_left n) (by omega)
  set R : ℝ := (natRadical (n * (n + 1)) : ℝ)
  set S : ℝ := (smooth23Part (n * (n + 1)) : ℝ)
  have hR_nonneg : 0 ≤ R := by positivity
  have hS_nonneg : 0 ≤ S := by positivity
  have hkey' : ((n + 1 : ℕ) : ℝ) ≤ Kr * R ^ (1 + ε) := by
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ Kr * (natRadical (1 * n * (n + 1)) : ℝ) ^ (1 + ε) :=
      hkey.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    simpa [R, one_mul] using h1
  have hRS : R * S ≤ 6 * ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
    have hnat := natRadical_mul_smooth23Part_le (Nat.mul_pos hn (Nat.succ_pos n))
    have hr : ((natRadical (n * (n + 1)) * smooth23Part (n * (n + 1)) : ℕ) : ℝ) ≤
        ((6 * (n * (n + 1)) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [R, S, Nat.cast_mul, mul_assoc] using hr
  have hmulS : ((n + 1 : ℕ) : ℝ) * S ^ (1 + ε) ≤
      Kr * (6 * ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) ^ (1 + ε) := by
    calc
      ((n + 1 : ℕ) : ℝ) * S ^ (1 + ε)
          ≤ (Kr * R ^ (1 + ε)) * S ^ (1 + ε) :=
            mul_le_mul_of_nonneg_right hkey' (Real.rpow_nonneg hS_nonneg _)
      _ = Kr * (R ^ (1 + ε) * S ^ (1 + ε)) := by ring
      _ = Kr * (R * S) ^ (1 + ε) := by rw [Real.mul_rpow hR_nonneg hS_nonneg]
      _ ≤ Kr * (6 * ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hRS h1e_pos.le) hKr_pos.le
  have hrhs_split : (6 * ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) ^ (1 + ε) =
      ((n + 1 : ℕ) : ℝ) * ((6 : ℝ) ^ (1 + ε) * (n : ℝ) ^ (1 + ε) * ((n + 1 : ℕ) : ℝ) ^ ε) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hn_pos.le hnp1_pos.le,
        Real.rpow_add hnp1_pos, Real.rpow_one]
    ring
  have hS_pow : S ^ (1 + ε) ≤
      Kr * (6 : ℝ) ^ (1 + ε) * (2 : ℝ) ^ ε * (n : ℝ) ^ (1 + 2 * ε) := by
    rw [hrhs_split] at hmulS
    have hdiv : S ^ (1 + ε) ≤
        Kr * ((6 : ℝ) ^ (1 + ε) * (n : ℝ) ^ (1 + ε) * ((n + 1 : ℕ) : ℝ) ^ ε) := by
      have h' : ((n + 1 : ℕ) : ℝ) * S ^ (1 + ε) ≤
          ((n + 1 : ℕ) : ℝ) * (Kr * ((6 : ℝ) ^ (1 + ε) * (n : ℝ) ^ (1 + ε) * ((n + 1 : ℕ) : ℝ) ^ ε)) := by
        linarith
      exact le_of_mul_le_mul_left h' hnp1_pos
    have hnp1_le_2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have : n + 1 ≤ 2 * n := by omega
      exact_mod_cast this
    have hnp1_rpow : ((n + 1 : ℕ) : ℝ) ^ ε ≤ (2 : ℝ) ^ ε * (n : ℝ) ^ ε := by
      calc
        ((n + 1 : ℕ) : ℝ) ^ ε ≤ (2 * (n : ℝ)) ^ ε :=
          Real.rpow_le_rpow hnp1_pos.le hnp1_le_2n hε_pos.le
        _ = (2 : ℝ) ^ ε * (n : ℝ) ^ ε := Real.mul_rpow (by norm_num) hn_pos.le
    calc
      S ^ (1 + ε)
          ≤ Kr * ((6 : ℝ) ^ (1 + ε) * (n : ℝ) ^ (1 + ε) * ((n + 1 : ℕ) : ℝ) ^ ε) := hdiv
      _ ≤ Kr * ((6 : ℝ) ^ (1 + ε) * (n : ℝ) ^ (1 + ε) * ((2 : ℝ) ^ ε * (n : ℝ) ^ ε)) := by
            gcongr
      _ = Kr * (6 : ℝ) ^ (1 + ε) * (2 : ℝ) ^ ε * ((n : ℝ) ^ (1 + ε) * (n : ℝ) ^ ε) := by ring
      _ = Kr * (6 : ℝ) ^ (1 + ε) * (2 : ℝ) ^ ε * (n : ℝ) ^ (1 + 2 * ε) := by
            rw [← Real.rpow_add hn_pos]
            congr 2
            ring
  have hinv_pos : (0 : ℝ) ≤ 1 / (1 + ε) := by positivity
  have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hS_nonneg _) hS_pow hinv_pos
  rw [← Real.rpow_mul hS_nonneg, mul_one_div_cancel h1e_pos.ne', Real.rpow_one] at hraise
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le] at hraise
  have hexp : (1 + 2 * ε) * (1 / (1 + ε)) ≤ 1 + δ := by
    rw [mul_one_div, div_le_iff₀ h1e_pos]
    nlinarith
  calc
    S ≤ C * (n : ℝ) ^ ((1 + 2 * ε) * (1 / (1 + ε))) := hraise
    _ ≤ C * (n : ℝ) ^ (1 + δ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp) hC_pos.le

/-- JSP-000775 (Part 2, three consecutive integers):
    For every `δ > 0`, there exists `C > 0` such that for all `n ≥ 2`,
    `smooth23Part ((n - 1) * n * (n + 1)) ≤ C * n ^ (1 + δ)`. -/
theorem jsp_000775_three_consecutive_of_abcQEff (h : AbcQEff) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (smooth23Part ((n - 1) * n * (n + 1)) : ℝ) ≤ C * (n : ℝ) ^ (1 + δ) := by
  rcases h with ⟨K, _, hK⟩
  intro δ hδ
  set m : ℕ := ⌈(3 : ℝ) / δ⌉₊
  set ε : ℝ := 1 / ((m : ℝ) + 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hε_pos : 0 < ε := by positivity
  have h1e_pos : (0 : ℝ) < 1 + ε := by linarith
  have h3ε_le : 3 * ε ≤ δ := by
    have hceil : (3 : ℝ) / δ ≤ (m : ℝ) := Nat.le_ceil _
    have hlt : (3 : ℝ) / δ ≤ (m : ℝ) + 1 := hceil.trans (by linarith)
    have hmul : (3 : ℝ) ≤ ((m : ℝ) + 1) * δ := (div_le_iff₀ hδ).1 hlt
    rw [show 3 * ε = 3 / ((m : ℝ) + 1) by ring]
    exact (div_le_iff₀ hm_pos).2 (by linarith)
  have habc : NatAt ε (K m : ℝ) := hK m
  set Kr : ℝ := max (K m : ℝ) 1
  have hKr_pos : 0 < Kr := by positivity
  set C : ℝ := (Kr * (6 : ℝ) ^ (1 + ε)) ^ (1 / (1 + ε))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hb_pos : 0 < n ^ 2 - 1 := by
    have : 4 ≤ n ^ 2 := by nlinarith
    omega
  have hsum : 1 + (n ^ 2 - 1) = n ^ 2 := by
    have : 1 ≤ n ^ 2 := by nlinarith
    omega
  have hfact : n ^ 2 - 1 = (n - 1) * (n + 1) := by
    zify [show 1 ≤ n by omega, show 1 ≤ n ^ 2 by nlinarith]
    ring
  have hkey := habc 1 (n ^ 2 - 1) (n ^ 2) Nat.one_pos hb_pos (Nat.coprime_one_left _) hsum
  have hrad_eq : natRadical (1 * (n ^ 2 - 1) * n ^ 2) = natRadical ((n - 1) * n * (n + 1)) := by
    rw [one_mul, natRadical_mul_sq_eq (n ^ 2 - 1) n hb_pos (by omega), hfact]
    congr 1
    ring
  set M : ℕ := (n - 1) * n * (n + 1)
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hM_le : M ≤ n ^ 3 := by
    have hdiff : (n - 1) * (n + 1) ≤ n ^ 2 := by
      rw [← hfact]
      exact Nat.sub_le (n ^ 2) 1
    calc
      M = ((n - 1) * (n + 1)) * n := by ring
      _ ≤ n ^ 2 * n := Nat.mul_le_mul_right n hdiff
      _ = n ^ 3 := by ring
  set R : ℝ := (natRadical M : ℝ)
  set S : ℝ := (smooth23Part M : ℝ)
  have hR_nonneg : 0 ≤ R := by positivity
  have hS_nonneg : 0 ≤ S := by positivity
  have hkey' : (n : ℝ) ^ 2 ≤ Kr * R ^ (1 + ε) := by
    have h1 : ((n ^ 2 : ℕ) : ℝ) ≤ Kr * (natRadical (1 * (n ^ 2 - 1) * n ^ 2) : ℝ) ^ (1 + ε) :=
      hkey.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    rw [hrad_eq] at h1
    simpa [R, M, Nat.cast_pow] using h1
  have hRS : R * S ≤ 6 * (n : ℝ) ^ 3 := by
    have hnat : natRadical M * smooth23Part M ≤ 6 * n ^ 3 :=
      (natRadical_mul_smooth23Part_le hM_pos).trans (Nat.mul_le_mul_left 6 hM_le)
    have hr : ((natRadical M * smooth23Part M : ℕ) : ℝ) ≤ ((6 * n ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [R, S, Nat.cast_mul, Nat.cast_pow] using hr
  have hmulS : (n : ℝ) ^ 2 * S ^ (1 + ε) ≤ Kr * (6 * (n : ℝ) ^ 3) ^ (1 + ε) := by
    calc
      (n : ℝ) ^ 2 * S ^ (1 + ε)
          ≤ (Kr * R ^ (1 + ε)) * S ^ (1 + ε) :=
            mul_le_mul_of_nonneg_right hkey' (Real.rpow_nonneg hS_nonneg _)
      _ = Kr * (R ^ (1 + ε) * S ^ (1 + ε)) := by ring
      _ = Kr * (R * S) ^ (1 + ε) := by rw [Real.mul_rpow hR_nonneg hS_nonneg]
      _ ≤ Kr * (6 * (n : ℝ) ^ 3) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hRS h1e_pos.le) hKr_pos.le
  have hn3_split : (6 * (n : ℝ) ^ 3) ^ (1 + ε) =
      (n : ℝ) ^ 2 * ((6 : ℝ) ^ (1 + ε) * (n : ℝ) ^ (1 + 3 * ε)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast (n : ℝ) 2]
    have hadd : (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 + 3 * ε) = (n : ℝ) ^ ((3 : ℕ) * (1 + ε)) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      push_cast
      ring
    calc
      (6 : ℝ) ^ (1 + ε) * (n : ℝ) ^ ((3 : ℕ) * (1 + ε))
          = (6 : ℝ) ^ (1 + ε) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 + 3 * ε)) := by rw [← hadd]
      _ = (n : ℝ) ^ (2 : ℝ) * ((6 : ℝ) ^ (1 + ε) * (n : ℝ) ^ (1 + 3 * ε)) := by ring
  have hS_pow : S ^ (1 + ε) ≤ Kr * (6 : ℝ) ^ (1 + ε) * (n : ℝ) ^ (1 + 3 * ε) := by
    rw [hn3_split] at hmulS
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have h' : (n : ℝ) ^ 2 * S ^ (1 + ε) ≤
        (n : ℝ) ^ 2 * (Kr * (6 : ℝ) ^ (1 + ε) * (n : ℝ) ^ (1 + 3 * ε)) := by linarith
    exact le_of_mul_le_mul_left h' hn2_pos
  have hinv_pos : (0 : ℝ) ≤ 1 / (1 + ε) := by positivity
  have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hS_nonneg _) hS_pow hinv_pos
  rw [← Real.rpow_mul hS_nonneg, mul_one_div_cancel h1e_pos.ne', Real.rpow_one] at hraise
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le] at hraise
  have hexp : (1 + 3 * ε) * (1 / (1 + ε)) ≤ 1 + δ := by
    rw [mul_one_div, div_le_iff₀ h1e_pos]
    nlinarith
  calc
    S ≤ C * (n : ℝ) ^ ((1 + 3 * ε) * (1 / (1 + ε))) := hraise
    _ ≤ C * (n : ℝ) ^ (1 + δ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp) hC_pos.le

end Jsp000775Core
