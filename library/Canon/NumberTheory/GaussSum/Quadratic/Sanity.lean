import Canon.NumberTheory.GaussSum.Quadratic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination

open Complex

namespace GaussSumQuadraticSanity

/-- `5` is prime, so that `legendreSym 5` and `quadraticGaussSum 5` are defined.
See more: Stein, *Elementary Number Theory*, Definition 4.4.3.
Catalogue: nt-def-gauss-sum-3. -/
instance factPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- `1` is an `n`-th root of unity for every `n` and `−1` is a
`2`nd root of unity; `i` is not a `2`nd root of unity.
See more: Stein, *Elementary Number Theory*, Definition 4.4.1.
Catalogue: nt-def-root-of-unity. -/
theorem rootsOfUnity_test :
    (∀ n : ℕ, (1 : ℂˣ) ∈ rootsOfUnity n ℂ) ∧ (-1 : ℂˣ) ∈ rootsOfUnity 2 ℂ ∧
      Units.mk0 I I_ne_zero ∉ rootsOfUnity 2 ℂ := by
  refine ⟨fun n => one_mem _, ?_, ?_⟩
  · rw [_root_.mem_rootsOfUnity]
    simp
  · rw [mem_rootsOfUnity', Units.val_mk0, I_sq]
    norm_num

/-- Degenerate case outside the source (`n = 0`): every unit of `ℂ` is a `0`th root of unity,
so `rootsOfUnity 0 ℂ` is all of `ℂˣ`.
See more: Stein, *Elementary Number Theory*, Definition 4.4.1.
Catalogue: nt-def-root-of-unity. -/
theorem rootsOfUnity_zero_eq_top : rootsOfUnity 0 ℂ = ⊤ := by
  ext u
  simp

/-- Agreement with the source for `n ≥ 1`: every complex number `ζ` with `ζ ^ n = 1` is the
value of a unit in `rootsOfUnity n ℂ`.
See more: Stein, *Elementary Number Theory*, Definition 4.4.1.
Catalogue: nt-def-root-of-unity. -/
theorem exists_mem_rootsOfUnity_of_pow_eq_one (n : ℕ) (hn : n ≠ 0) (ζ : ℂ) (h : ζ ^ n = 1) :
    ∃ u ∈ rootsOfUnity n ℂ, (u : ℂ) = ζ := by
  have h0 : ζ ≠ 0 := by
    rintro rfl
    simp [zero_pow hn] at h
  exact ⟨Units.mk0 ζ h0, by rw [mem_rootsOfUnity']; simpa using h, rfl⟩

/-- The standard primitive `4`th root of unity is `i` (not `−i`, not `e^{πi/4}`).
See more: Stein, *Elementary Number Theory*, §4.4, unnumbered (prose).
Catalogue: nt-con-standard-primitive-nth-root-of-unity. -/
theorem stdRootOfUnity_four : stdRootOfUnity 4 = I := by
  unfold stdRootOfUnity
  convert exp_pi_div_two_mul_I using 2
  push_cast
  ring

/-- For `n ≥ 1`, `ζ_n` is a primitive `n`-th root of unity.
See more: Stein, *Elementary Number Theory*, §4.4, unnumbered (prose).
Catalogue: nt-con-standard-primitive-nth-root-of-unity. -/
theorem isPrimitiveRoot_stdRootOfUnity (n : ℕ) (hn : n ≠ 0) :
    IsPrimitiveRoot (stdRootOfUnity n) n :=
  isPrimitiveRoot_exp n hn

/-- Degenerate case outside the source: `ζ_0 = 1`.
See more: Stein, *Elementary Number Theory*, §4.4, unnumbered (prose).
Catalogue: nt-con-standard-primitive-nth-root-of-unity. -/
theorem stdRootOfUnity_zero : stdRootOfUnity 0 = 1 := by
  simp [stdRootOfUnity]

/-- The relations `ζ⁵ = 1` and `1 + ζ + ζ² + ζ³ + ζ⁴ = 0` for `ζ = ζ_5`. -/
theorem stdRootOfUnity_five_rels :
    stdRootOfUnity 5 ^ 5 = 1 ∧
      1 + stdRootOfUnity 5 + stdRootOfUnity 5 ^ 2 + stdRootOfUnity 5 ^ 3 +
        stdRootOfUnity 5 ^ 4 = 0 := by
  have hζ := isPrimitiveRoot_stdRootOfUnity 5 (by norm_num)
  refine ⟨hζ.pow_eq_one, ?_⟩
  have h := hζ.geom_sum_eq_zero (by norm_num)
  simpa [Finset.sum_range_succ] using h

/-- The Legendre symbols modulo `5` and `3`. -/
theorem legendreSym_five_three :
    legendreSym 5 1 = 1 ∧ legendreSym 5 2 = -1 ∧ legendreSym 5 3 = -1 ∧
      legendreSym 5 4 = 1 ∧ legendreSym 3 1 = 1 ∧ legendreSym 3 2 = -1 := by
  refine ⟨legendreSym.at_one 5, (legendreSym.eq_neg_one_iff 5).2 ?_,
    (legendreSym.eq_neg_one_iff 5).2 ?_, (legendreSym.eq_one_iff 5 (by decide)).2 ?_,
    legendreSym.at_one 3, (legendreSym.eq_neg_one_iff 3).2 ?_⟩ <;>
  · simp only [Int.cast_ofNat]
    unfold IsSquare
    decide

/-- For `p = 5`, `g_2 = 2ζ³ + 2ζ² + 1` with `ζ = ζ_5`.
See more: Stein, *Elementary Number Theory*, Definition 4.4.3.
Catalogue: nt-def-gauss-sum-3. -/
theorem quadraticGaussSum_five_two :
    quadraticGaussSum 5 2 =
      2 * stdRootOfUnity 5 ^ 3 + 2 * stdRootOfUnity 5 ^ 2 + 1 := by
  obtain ⟨h5, hs⟩ := stdRootOfUnity_five_rels
  obtain ⟨l1, l2, l3, l4, -, -⟩ := legendreSym_five_three
  simp only [quadraticGaussSum, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    Finset.sum_range_zero]
  norm_num [l1, l2, l3, l4]
  linear_combination (stdRootOfUnity 5 ^ 3 - stdRootOfUnity 5) * h5 - hs

/-- For `p = 5`, `g_2² = 5`.
See more: Stein, *Elementary Number Theory*, Definition 4.4.3.
Catalogue: nt-def-gauss-sum-3. -/
theorem quadraticGaussSum_five_two_sq : quadraticGaussSum 5 2 ^ 2 = 5 := by
  obtain ⟨h5, hs⟩ := stdRootOfUnity_five_rels
  rw [quadraticGaussSum_five_two]
  linear_combination (4 * stdRootOfUnity 5 + 8) * h5 + 4 * hs

/-- Degenerate case of `nt-def-gauss-sum-3`: for `p = 5`, `g_0 = Σ (n/5) = 0`.
See more: Stein, *Elementary Number Theory*, Definition 4.4.3.
Catalogue: nt-def-gauss-sum-3. -/
theorem quadraticGaussSum_five_zero : quadraticGaussSum 5 0 = 0 := by
  obtain ⟨l1, l2, l3, l4, -, -⟩ := legendreSym_five_three
  simp only [quadraticGaussSum, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    Finset.sum_range_zero]
  norm_num [l1, l2, l3, l4]

/-- For `p = 3` and the negative integer `a = −1`, `g_{−1} = ζ^{−1} − ζ^{−2} = ζ² − ζ` with
`ζ = ζ_3` (so `g_{−1} = −g_1`, as `(−1/3) = −1`).
See more: Stein, *Elementary Number Theory*, Definition 4.4.3.
Catalogue: nt-def-gauss-sum-3. -/
theorem quadraticGaussSum_three_neg_one :
    quadraticGaussSum 3 (-1) = stdRootOfUnity 3 ^ 2 - stdRootOfUnity 3 := by
  obtain ⟨-, -, -, -, l1, l2⟩ := legendreSym_five_three
  have hζ := isPrimitiveRoot_stdRootOfUnity 3 (by norm_num)
  have h3 : stdRootOfUnity 3 ^ 3 = 1 := hζ.pow_eq_one
  have hinv : (stdRootOfUnity 3)⁻¹ = stdRootOfUnity 3 ^ 2 :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact h3)
  have hz : ∀ k : ℕ, stdRootOfUnity 3 ^ ((-1 : ℤ) * k) = stdRootOfUnity 3 ^ (2 * k) :=
    fun k => by
      rw [neg_one_mul, zpow_neg, zpow_natCast, ← inv_pow, hinv, ← pow_mul]
  simp only [quadraticGaussSum, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    Finset.sum_range_zero, hz]
  norm_num [l1, l2]
  linear_combination (-stdRootOfUnity 3) * h3

end GaussSumQuadraticSanity
