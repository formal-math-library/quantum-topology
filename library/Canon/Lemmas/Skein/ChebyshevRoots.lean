/-
Roots of the Chebyshev polynomials `T_k - 2ε`, `ε = ±1`, over the complex numbers.
-/
import Canon.Lemmas.Skein.Chebyshev
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.LinearCombination

/-!
# Roots of `T_k - 2ε` for a sign `ε`

For the Chebyshev polynomials `T_k` with `T_0 = 2`, `T_1 = x` (Mathlib's
`Polynomial.Chebyshev.C`) one has `T_k (μ + μ⁻¹) = μ ^ k + μ ^ (-k)`.  Over `ℂ` every number is of
the form `μ + μ⁻¹`, so the roots of `T_k - 2ε`, for `ε = ±1`, are the numbers `μ + μ⁻¹` with
`μ ^ k = ε`.  The main results count them:

* `Polynomial.Chebyshev.two_mul_ncard_roots_C_sub`: for `k > 0`, twice the number of complex `t`
  with `T_k (t) = 2ε`, `t ≠ ±2`, is `k` minus the number of `μ ∈ {1, -1}` with `μ ^ k = ε`.
* `Polynomial.Chebyshev.ncard_setOf_eval_C_eq_two`: for `k > 0` the equation `T_k (t) = 2` has
  exactly `k / 2 + 1` complex solutions.
-/

namespace Polynomial.Chebyshev

open Polynomial

/-- Every complex number is of the form `μ + μ⁻¹` with `μ ≠ 0`. -/
theorem exists_add_inv_eq (t : ℂ) : ∃ μ : ℂ, μ ≠ 0 ∧ μ + μ⁻¹ = t := by
  obtain ⟨μ, hμ⟩ := exists_quadratic_eq_zero (a := (1 : ℂ)) (b := -t) (c := 1) one_ne_zero
    (IsAlgClosed.exists_eq_mul_self _)
  have h0 : μ ≠ 0 := by
    rintro rfl
    simp at hμ
  refine ⟨μ, h0, ?_⟩
  field_simp
  linear_combination hμ

/-- For `μ ≠ 0` and `ε` with `ε² = 1`, the value of `T_k` at `μ + μ⁻¹` is `2ε` exactly when
`μ ^ k = ε`. -/
theorem eval_C_add_inv_eq_two_mul_iff {k : ℕ} {ε μ : ℂ} (hε : ε * ε = 1) (hμ : μ ≠ 0) :
    (C ℂ k).eval (μ + μ⁻¹) = 2 * ε ↔ μ ^ k = ε := by
  rw [eval_C_add_of_mul_eq_one (mul_inv_cancel₀ hμ)]
  have h1 : μ ^ k * μ⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hμ, one_pow]
  constructor
  · intro h
    have h2 : (μ ^ k - ε) ^ 2 = 0 := by
      linear_combination μ ^ k * h - h1 + hε
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  · intro h
    have h3 : μ⁻¹ ^ k = ε := by
      have : ε * μ⁻¹ ^ k = ε * ε := by rw [← h, h1, h, hε]
      have hε0 : ε ≠ 0 := by
        rintro rfl
        simp at hε
      exact mul_left_cancel₀ hε0 this
    rw [h, h3]
    ring

/-- For `μ ≠ 0`, `μ + μ⁻¹ = 2` exactly when `μ = 1`. -/
theorem add_inv_eq_two_iff {μ : ℂ} (hμ : μ ≠ 0) : μ + μ⁻¹ = 2 ↔ μ = 1 := by
  constructor
  · intro h
    have h2 : (μ - 1) ^ 2 = 0 := by
      field_simp at h
      linear_combination h
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  · rintro rfl
    norm_num

/-- For `μ ≠ 0`, `μ + μ⁻¹ = -2` exactly when `μ = -1`. -/
theorem add_inv_eq_neg_two_iff {μ : ℂ} (hμ : μ ≠ 0) : μ + μ⁻¹ = -2 ↔ μ = -1 := by
  constructor
  · intro h
    have h2 : (μ + 1) ^ 2 = 0 := by
      field_simp at h
      linear_combination h
    exact eq_neg_of_add_eq_zero_left (pow_eq_zero_iff two_ne_zero |>.1 h2)
  · rintro rfl
    norm_num

/-- For nonzero `μ`, `ν`: `ν + ν⁻¹ = μ + μ⁻¹` exactly when `ν = μ` or `ν = μ⁻¹`. -/
theorem add_inv_eq_add_inv_iff {μ ν : ℂ} (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    ν + ν⁻¹ = μ + μ⁻¹ ↔ ν = μ ∨ ν = μ⁻¹ := by
  constructor
  · intro h
    have h2 : (ν - μ) * (ν - μ⁻¹) = 0 := by
      field_simp at h ⊢
      linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Or.inl (sub_eq_zero.1 h3)
    · exact Or.inr (sub_eq_zero.1 h3)
  · rintro (rfl | rfl)
    · rfl
    · rw [inv_inv, add_comm]

open Classical in
/-- Let `k > 0` and `ε² = 1`.  Twice the number of complex numbers `t ≠ ±2` with `T_k (t) = 2ε`,
plus one if `ε = 1` and plus one if `(-1) ^ k = ε`, equals `k`: these `t` are the values
`μ + μ⁻¹` on the `k` solutions of `μ ^ k = ε` other than `±1`, each taken twice. -/
theorem two_mul_ncard_roots_C_sub (k : ℕ) (hk : 0 < k) (ε : ℂ) (hε : ε * ε = 1) :
    2 * {t : ℂ | (C ℂ k).eval t = 2 * ε ∧ t ≠ 2 ∧ t ≠ -2}.ncard
      + (if ε = 1 then 1 else 0) + (if (-1 : ℂ) ^ k = ε then 1 else 0) = k := by
  have hε0 : ε ≠ 0 := by
    rintro rfl
    simp at hε
  have hεinv : ε⁻¹ = ε := inv_eq_of_mul_eq_one_left hε
  have hprim := Complex.isPrimitiveRoot_exp k hk.ne'
  set S0 : Finset ℂ := (nthRoots k ε).toFinset with hS0
  have hcard0 : S0.card = k := by
    rw [hS0, Multiset.toFinset_card_of_nodup (hprim.nthRoots_nodup hε0), hprim.card_nthRoots,
      if_pos (IsAlgClosed.exists_pow_nat_eq ε hk)]
  have hmem0 : ∀ μ, μ ∈ S0 ↔ μ ^ k = ε := fun μ => by
    rw [hS0, Multiset.mem_toFinset, mem_nthRoots hk]
  have hne0 : ∀ μ, μ ∈ S0 → μ ≠ 0 := by
    rintro μ hμ rfl
    rw [hmem0, zero_pow hk.ne'] at hμ
    exact hε0 hμ.symm
  set S : Finset ℂ := S0.filter (fun μ => μ ≠ 1 ∧ μ ≠ -1) with hS
  have hmemS : ∀ μ, μ ∈ S ↔ μ ^ k = ε ∧ μ ≠ 1 ∧ μ ≠ -1 := fun μ => by
    rw [hS, Finset.mem_filter, hmem0]
  have hcardS : S.card + (if ε = 1 then 1 else 0) + (if (-1 : ℂ) ^ k = ε then 1 else 0) = k := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S0) (fun μ => μ ≠ 1 ∧ μ ≠ -1)
    have h2 : S0.filter (fun μ => ¬(μ ≠ 1 ∧ μ ≠ -1)) =
        S0.filter (fun μ => μ = 1) ∪ S0.filter (fun μ => μ = -1) := by
      ext μ
      simp only [Finset.mem_filter, Finset.mem_union]
      tauto
    have h3 : Disjoint (S0.filter (fun μ => μ = 1)) (S0.filter (fun μ => μ = -1)) := by
      rw [Finset.disjoint_left]
      intro μ h h'
      rw [Finset.mem_filter] at h h'
      have : (1 : ℂ) = -1 := h.2.symm.trans h'.2
      norm_num at this
    have h4 : (S0.filter (fun μ => μ = 1)).card = if ε = 1 then 1 else 0 := by
      rw [Finset.filter_eq']
      have : (1 : ℂ) ∈ S0 ↔ ε = 1 := by rw [hmem0, one_pow, eq_comm]
      simp only [this]
      split_ifs <;> simp
    have h5 : (S0.filter (fun μ => μ = -1)).card = if (-1 : ℂ) ^ k = ε then 1 else 0 := by
      rw [Finset.filter_eq']
      have : (-1 : ℂ) ∈ S0 ↔ (-1 : ℂ) ^ k = ε := hmem0 _
      simp only [this]
      split_ifs <;> simp
    rw [h2, Finset.card_union_of_disjoint h3, h4, h5, hcard0] at h1
    rw [add_assoc]
    exact h1
  set f : ℂ → ℂ := fun μ => μ + μ⁻¹ with hf
  have himage : {t : ℂ | (C ℂ k).eval t = 2 * ε ∧ t ≠ 2 ∧ t ≠ -2} = ↑(S.image f) := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨μ, hμ0, rfl⟩ := exists_add_inv_eq t
      refine ⟨μ, ?_, rfl⟩
      rw [hmemS]
      exact ⟨(eval_C_add_inv_eq_two_mul_iff hε hμ0).1 h1,
        fun h => h2 ((add_inv_eq_two_iff hμ0).2 h), fun h => h3 ((add_inv_eq_neg_two_iff hμ0).2 h)⟩
    · rintro ⟨μ, hμ, rfl⟩
      rw [hmemS] at hμ
      have hμ0 : μ ≠ 0 := hne0 μ ((hmem0 μ).2 hμ.1)
      exact ⟨(eval_C_add_inv_eq_two_mul_iff hε hμ0).2 hμ.1,
        fun h => hμ.2.1 ((add_inv_eq_two_iff hμ0).1 h),
        fun h => hμ.2.2 ((add_inv_eq_neg_two_iff hμ0).1 h)⟩
  have hfib : ∀ b ∈ S.image f, (S.filter (fun a => f a = b)).card = 2 := by
    intro b hb
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hb
    have hμ' := (hmemS μ).1 hμ
    have hμ0 : μ ≠ 0 := hne0 μ ((hmem0 μ).2 hμ'.1)
    have hinv : μ⁻¹ ∈ S := by
      rw [hmemS]
      refine ⟨by rw [inv_pow, hμ'.1, hεinv], fun h => hμ'.2.1 ?_, fun h => hμ'.2.2 ?_⟩
      · rw [← inv_inv μ, h, inv_one]
      · rw [← inv_inv μ, h]
        norm_num
    have hne : μ ≠ μ⁻¹ := by
      intro h
      have h2 : (μ - 1) * (μ + 1) = 0 := by
        have h3 : μ * μ = 1 := by
          nth_rewrite 2 [h]
          exact mul_inv_cancel₀ hμ0
        linear_combination h3
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact hμ'.2.1 (sub_eq_zero.1 h3)
      · exact hμ'.2.2 (eq_neg_of_add_eq_zero_left h3)
    have hset : S.filter (fun a => f a = f μ) = {μ, μ⁻¹} := by
      ext ν
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hν, hfν⟩
        have hν0 : ν ≠ 0 := hne0 ν ((hmem0 ν).2 ((hmemS ν).1 hν).1)
        exact (add_inv_eq_add_inv_iff hμ0 hν0).1 hfν
      · rintro (rfl | rfl)
        · exact ⟨hμ, rfl⟩
        · refine ⟨hinv, ?_⟩
          simp only [hf, inv_inv]
          rw [add_comm]
    rw [hset, Finset.card_pair hne]
  have h2 : S.card = (S.image f).card * 2 := by
    rw [Finset.card_eq_sum_card_image f S]
    exact Finset.sum_const_nat hfib
  rw [himage, Set.ncard_coe_finset]
  omega

/-- For `k > 0` and `ε = ±1` the equation `T_k (t) = 2ε` has finitely many complex solutions. -/
theorem finite_setOf_eval_C_eq (k : ℕ) (hk : 0 < k) (ε : ℂ) (hε : ε * ε = 1) :
    {t : ℂ | (C ℂ k).eval t = 2 * ε}.Finite := by
  have h2 : ¬ (C ℂ k).eval ((2 : ℂ) + 2⁻¹) = 2 * ε := by
    rw [eval_C_add_inv_eq_two_mul_iff hε two_ne_zero]
    intro h
    have h1 : ‖(2 : ℂ) ^ k‖ = ‖ε‖ := by rw [h]
    have h3 : ‖ε‖ = 1 := by
      have h4 : ‖ε‖ * ‖ε‖ = 1 := by rw [← norm_mul, hε, norm_one]
      nlinarith [norm_nonneg ε]
    rw [norm_pow, h3, Complex.norm_ofNat] at h1
    have h5 : (2 : ℝ) ^ 1 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  have hf : C ℂ k - Polynomial.C (2 * ε) ≠ 0 := by
    intro h0
    apply h2
    have := congrArg (Polynomial.eval ((2 : ℂ) + 2⁻¹)) h0
    simpa [sub_eq_zero] using this
  refine (Polynomial.finite_setOfPred_isRoot hf).subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq, IsRoot.def, eval_sub, eval_C, sub_eq_zero]
  exact ht

/-- The number `2` is a solution of `T_k (t) = 2 (-1) ^ q` exactly when `q` is even. -/
theorem eval_C_two_eq_iff (k q : ℤ) : (C ℂ k).eval 2 = 2 * (-1) ^ q ↔ Even q := by
  rw [C_eval_two]
  rcases Int.even_or_odd q with h | h
  · simp [h.neg_one_zpow, h]
  · have h' : ¬ Even q := Int.not_even_iff_odd.2 h
    simp only [h.neg_one_zpow, h', iff_false]
    norm_num

/-- The number `-2` is a solution of `T_k (t) = 2 (-1) ^ q` exactly when `k` and `q` have the
same parity. -/
theorem eval_C_neg_two_eq_iff (k q : ℤ) :
    (C ℂ k).eval (-2) = 2 * (-1) ^ q ↔ (Even k ↔ Even q) := by
  rw [C_eval_neg_two]
  rcases Int.even_or_odd k with hk | hk <;> rcases Int.even_or_odd q with hq | hq
  · simp [Int.negOnePow_even _ hk, hq.neg_one_zpow, hk, hq]
  · have hq' : ¬ Even q := Int.not_even_iff_odd.2 hq
    simp only [Int.negOnePow_even _ hk, hq.neg_one_zpow, hk, hq', iff_false]
    norm_num
  · have hk' : ¬ Even k := Int.not_even_iff_odd.2 hk
    simp only [Int.negOnePow_odd _ hk, hq.neg_one_zpow, hk', hq, iff_true]
    norm_num
  · have hk' : ¬ Even k := Int.not_even_iff_odd.2 hk
    have hq' : ¬ Even q := Int.not_even_iff_odd.2 hq
    simp [Int.negOnePow_odd _ hk, hq.neg_one_zpow, hk', hq']

/-- For `k > 0` the equation `T_k (t) = 2` has exactly `k / 2 + 1` complex solutions (integer
division): the numbers `μ + μ⁻¹` for the `k`-th roots of unity `μ`, each counted once. -/
theorem ncard_setOf_eval_C_eq_two (k : ℕ) (hk : 0 < k) :
    {t : ℂ | (C ℂ k).eval t = 2}.ncard = k / 2 + 1 := by
  have key := two_mul_ncard_roots_C_sub k hk 1 (one_mul 1)
  have hfin : {t : ℂ | (C ℂ k).eval t = 2}.Finite := by
    simpa only [mul_one] using finite_setOf_eval_C_eq k hk 1 (one_mul 1)
  simp only [mul_one, if_true] at key
  have hfin' : {t : ℂ | (C ℂ k).eval t = 2 ∧ t ≠ 2 ∧ t ≠ -2}.Finite :=
    hfin.subset fun t ht => ht.1
  have h2S' : (2 : ℂ) ∉ {t : ℂ | (C ℂ k).eval t = 2 ∧ t ≠ 2 ∧ t ≠ -2} := fun h => h.2.1 rfl
  have hm2S' : (-2 : ℂ) ∉ {t : ℂ | (C ℂ k).eval t = 2 ∧ t ≠ 2 ∧ t ≠ -2} := fun h => h.2.2 rfl
  have h2S : (C ℂ k).eval 2 = 2 := C_eval_two ℂ k
  have hne : (2 : ℂ) ≠ -2 := by norm_num
  rcases Nat.even_or_odd k with he | ho
  · have hm2S : (C ℂ k).eval (-2) = 2 := by
      rw [C_eval_neg_two]
      simp [he]
    have hSS' : {t : ℂ | (C ℂ k).eval t = 2} =
        insert 2 (insert (-2) {t : ℂ | (C ℂ k).eval t = 2 ∧ t ≠ 2 ∧ t ≠ -2}) := by
      ext t
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
      constructor
      · intro ht
        by_cases ht2 : t = 2
        · exact Or.inl ht2
        · by_cases ht3 : t = -2
          · exact Or.inr (Or.inl ht3)
          · exact Or.inr (Or.inr ⟨ht, ht2, ht3⟩)
      · rintro (rfl | rfl | ht)
        · exact h2S
        · exact hm2S
        · exact ht.1
    rw [he.neg_one_pow, if_pos rfl] at key
    rw [hSS', Set.ncard_insert_of_notMem (by simp [hne, h2S']) (hfin'.insert _),
      Set.ncard_insert_of_notMem hm2S' hfin']
    omega
  · have hm2S : ¬ (C ℂ k).eval (-2) = 2 := by
      rw [C_eval_neg_two]
      simp [ho]
      norm_num
    have hSS' : {t : ℂ | (C ℂ k).eval t = 2} =
        insert 2 {t : ℂ | (C ℂ k).eval t = 2 ∧ t ≠ 2 ∧ t ≠ -2} := by
      ext t
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
      constructor
      · intro ht
        by_cases ht2 : t = 2
        · exact Or.inl ht2
        · refine Or.inr ⟨ht, ht2, ?_⟩
          rintro rfl
          exact hm2S ht
      · rintro (rfl | ht)
        · exact h2S
        · exact ht.1
    have h1 : ¬ ((-1 : ℂ) = 1) := by norm_num
    rw [ho.neg_one_pow, if_neg h1] at key
    rw [hSS', Set.ncard_insert_of_notMem h2S' hfin']
    omega

end Polynomial.Chebyshev
