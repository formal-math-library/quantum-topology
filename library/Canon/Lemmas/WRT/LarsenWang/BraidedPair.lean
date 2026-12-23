import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Braided pairs of matrices of size two

Two invertible matrices `X`, `Y` of size two that do not commute and satisfy the braid relation
have the same trace `s` and determinant `p`, and `X adj(Y)` has the trace `s² - p`
(`trace_mul_adjugate_of_braid`). For the eigenvalue ratio `ω` this is `ω + ω⁻¹ + 1` times the
determinant, a number with a Galois conjugate above `2` when `ω` has prime order `r ≥ 7`. Then
`X Y⁻¹` has infinite order modulo scalars (`pow_ne_one_of_braid`).

## Main results

* `WRT.LarsenWang.trace_mul_adjugate_of_braid`
* `WRT.LarsenWang.pow_ne_one_of_add_inv_eq_aeval`
* `WRT.LarsenWang.pow_ne_one_of_braid`
-/

namespace WRT.LarsenWang

open Matrix Polynomial

variable {R : Type*} [CommRing R]

/-- The Cayley–Hamilton relation of a matrix of size two. -/
lemma mul_self_eq (X : Matrix (Fin 2) (Fin 2) R) :
    X * X = X.trace • X - X.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring

/-- The adjugate of a matrix of size two is its trace minus the matrix. -/
lemma adjugate_eq (Y : Matrix (Fin 2) (Fin 2) R) :
    Y.adjugate = Y.trace • (1 : Matrix (Fin 2) (Fin 2) R) - Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, trace_fin_two]

variable {K : Type*} [Field K] {X Y : Matrix (Fin 2) (Fin 2) K}

/-- Braided matrices of size two that do not commute: the traces of `X`, of `Y` and of `X Y`,
and the determinants. -/
lemma braid_invariants (hX : X.det ≠ 0) (hY : Y.det ≠ 0) (hne : X * Y ≠ Y * X)
    (hbr : X * Y * X = Y * X * Y) :
    Y.det = X.det ∧ Y.trace = X.trace ∧ (X * Y).trace = X.det := by
  have hdet : Y.det = X.det := by
    have h := congrArg Matrix.det hbr
    rw [det_mul, det_mul, det_mul, det_mul] at h
    exact mul_left_cancel₀ (mul_ne_zero hX hY) (by linear_combination -h)
  have hC : IsUnit (X * Y).det := by rw [det_mul]; exact (mul_ne_zero hX hY).isUnit
  have htr : Y.trace = X.trace := by
    have h : (X * Y) * X * (X * Y)⁻¹ = Y := by
      rw [show X * Y * X = Y * (X * Y) by rw [hbr, mul_assoc], mul_assoc,
        mul_nonsing_inv _ hC, mul_one]
    rw [← h, trace_mul_comm, ← mul_assoc, nonsing_inv_mul _ hC, one_mul]
  refine ⟨hdet, htr, ?_⟩
  obtain ⟨D, hD⟩ : ∃ D, D = X * Y * X := ⟨_, rfl⟩
  have hD' : D = Y * X * Y := hD.trans hbr
  have hDX : D * X = Y * D := by
    calc D * X = Y * X * Y * X := by rw [hD']
      _ = Y * D := by rw [hD]; simp only [mul_assoc]
  have hDY : D * Y = X * D := by
    calc D * Y = X * (Y * X * Y) := by rw [hD]; simp only [mul_assoc]
      _ = X * D := by rw [hD']
  have hDD : D * D * X = X * (D * D) := by
    rw [mul_assoc, hDX, ← mul_assoc, hDY, mul_assoc]
  have ht : D.trace = 0 := by
    by_contra h0
    rw [mul_self_eq D, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, sub_left_inj] at hDD
    have hDX' : D * X = X * D := smul_right_injective _ h0 hDD
    have hXY : Y * D = X * D := hDX.symm.trans hDX'
    have hu : IsUnit D := by
      rw [isUnit_iff_isUnit_det, hD, det_mul, det_mul]
      exact (mul_ne_zero (mul_ne_zero hX hY) hX).isUnit
    exact hne (by rw [hu.mul_right_cancel hXY])
  have hC3 : (X * Y) * ((X * Y) * (X * Y)) = -(X.det ^ 3) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    have h : (X * Y) * ((X * Y) * (X * Y)) = D * (Y * X * Y) := by
      rw [hD]; simp only [mul_assoc]
    rw [h, ← hD', mul_self_eq D, ht, zero_smul, zero_sub, hD, det_mul, det_mul, hdet,
      neg_smul]
    congr 2
    ring
  set q := (X * Y).trace
  set C := X * Y with hCdef
  have hdC : C.det = X.det ^ 2 := by rw [hCdef, det_mul, hdet]; ring
  have hlin : (q ^ 2 - X.det ^ 2) • C =
      (q * X.det ^ 2 - X.det ^ 3) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [mul_self_eq C, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, mul_self_eq C, hdC] at hC3
    linear_combination (norm := module) hC3
  by_cases hq : q ^ 2 - X.det ^ 2 = 0
  · rw [hq, zero_smul, eq_comm, smul_eq_zero] at hlin
    have h0 : q * X.det ^ 2 - X.det ^ 3 = 0 := hlin.resolve_right one_ne_zero
    exact mul_right_cancel₀ (pow_ne_zero 2 hX) (by linear_combination h0)
  · -- `X Y` is not a scalar
    obtain ⟨c, hc⟩ : ∃ c : K, C = c • 1 := ⟨(q * X.det ^ 2 - X.det ^ 3) / (q ^ 2 - X.det ^ 2),
      smul_right_injective _ hq (by simp only [smul_smul, mul_div_cancel₀ _ hq]; exact hlin)⟩
    refine absurd ?_ hne
    have hXu : IsUnit X := by rw [isUnit_iff_isUnit_det]; exact hX.isUnit
    refine (hXu.mul_left_cancel (a := X) (b := Y * X) (c := X * Y) ?_).symm
    calc X * (Y * X) = C * X := by rw [hCdef, mul_assoc]
      _ = X * C := by rw [hc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- For braided matrices `X`, `Y` of size two that do not commute, `X adj(Y)` has the trace
`s² - p`, where `s` and `p` are the trace and the determinant of `X`. -/
theorem trace_mul_adjugate_of_braid (hX : X.det ≠ 0) (hY : Y.det ≠ 0) (hne : X * Y ≠ Y * X)
    (hbr : X * Y * X = Y * X * Y) :
    (X * Y.adjugate).trace = X.trace ^ 2 - X.det := by
  obtain ⟨-, htr, hq⟩ := braid_invariants hX hY hne hbr
  rw [adjugate_eq, mul_sub, mul_smul_comm, mul_one, trace_sub, trace_smul, hq, htr, smul_eq_mul]
  ring

/-- If `lam + lam⁻¹` is the value of a rational polynomial at a primitive `r`-th root of unity
and the value at another one is a real number above `2`, then `lam` is no root of unity. -/
theorem pow_ne_one_of_add_inv_eq_aeval {r : ℕ} (hr : 0 < r) {ζ ζ' lam : ℂ}
    (hζ : IsPrimitiveRoot ζ r) (hζ' : IsPrimitiveRoot ζ' r) {P : ℚ[X]}
    (h : lam + lam⁻¹ = aeval ζ P) (h2 : 2 < ‖aeval ζ' P‖) {k : ℕ} (hk : 0 < k) :
    lam ^ k ≠ 1 := by
  intro hlam
  have hN : 0 < k * r := Nat.mul_pos hk hr
  have : NeZero (k * r) := ⟨hN.ne'⟩
  have : NeZero r := ⟨hr.ne'⟩
  have hz := Complex.isPrimitiveRoot_exp (k * r) hN.ne'
  set z := Complex.exp (2 * Real.pi * Complex.I / (k * r : ℕ))
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one (ξ := lam) (by rw [pow_mul, hlam, one_pow])
  obtain ⟨l, -, hl⟩ := hz.eq_pow_of_pow_eq_one (ξ := ζ)
    (by rw [mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  obtain ⟨e, -, he, hζe⟩ := hζ.isPrimitiveRoot_iff.1 hζ'
  obtain ⟨c, hc⟩ := ZMod.unitsMap_surjective (Dvd.intro_left k rfl : r ∣ k * r)
    (ZMod.unitOfCoprime e he)
  set n := (c : ZMod (k * r)).val
  have hn : n.Coprime (k * r) := ZMod.val_coe_unit_coprime c
  have hne : (n : ZMod r) = e := by
    have := congrArg (fun u : (ZMod r)ˣ => (u : ZMod r)) hc
    simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_coe, ZMod.castHom_apply,
      ZMod.coe_unitOfCoprime] at this
    rwa [ZMod.cast_eq_val] at this
  have hzn : IsPrimitiveRoot (z ^ n) (k * r) := hz.pow_of_coprime n hn
  -- the relation as a polynomial in the root of order `k r`
  let Q : ℚ[X] := X ^ i + X ^ (i * (k * r - 1)) - P.comp (X ^ l)
  have hinv : ∀ w : ℂ, w ^ (k * r) = 1 → w ^ (k * r - 1) = w⁻¹ := fun w hw => by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel hN, hw]
  have hQ : ∀ w : ℂ, w ^ (k * r) = 1 →
      aeval w Q = w ^ i + (w ^ i)⁻¹ - aeval (w ^ l) P := fun w hw => by
    simp only [Q, map_sub, map_add, map_pow, aeval_X, aeval_comp, pow_mul]
    rw [hinv _ (by rw [← pow_mul, mul_comm, pow_mul, hw, one_pow])]
  have h0 : aeval z Q = 0 := by rw [hQ z hz.pow_eq_one, hi, hl, h, sub_self]
  have h1 : aeval (z ^ n) Q = 0 := by
    have hmp : minpoly ℚ z = minpoly ℚ (z ^ n) := by
      rw [← cyclotomic_eq_minpoly_rat hz hN, ← cyclotomic_eq_minpoly_rat hzn hN]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ _ h0) (by rw [hmp, minpoly.aeval])
  rw [hQ _ hzn.pow_eq_one] at h1
  have hζn : (z ^ n) ^ l = ζ' := by
    rw [← pow_mul, mul_comm, pow_mul, hl, ← hζe,
      (hζ.isOfFinOrder (NeZero.ne r)).pow_eq_pow_iff_modEq,
      ← hζ.eq_orderOf]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 hne
  rw [hζn, sub_eq_zero] at h1
  rw [← h1] at h2
  have hnorm : ‖(z ^ n) ^ i‖ = 1 := by
    rw [norm_pow, hzn.norm'_eq_one hN.ne', one_pow]
  have := norm_add_le ((z ^ n) ^ i) ((z ^ n) ^ i)⁻¹
  rw [norm_inv, hnorm] at this
  linarith

/-- For braided unitary twists of size two whose eigenvalue ratio is a primitive root of unity of
order `r ≥ 7`, the quotient of the eigenvalues of `X Y⁻¹` is no root of unity. -/
theorem pow_ne_one_of_braid {r : ℕ} (hr : 7 ≤ r) {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hne : X * Y ≠ Y * X) (hbr : X * Y * X = Y * X * Y) (hY : Y.det ≠ 0) {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hs : X.trace = a + b) (hp : X.det = a * b)
    (hω : IsPrimitiveRoot (a / b) r) {μ : ℂ}
    (hμ : μ * μ - ((X * Y.adjugate).trace / Y.det) * μ + 1 = 0) {k : ℕ} (hk : 0 < k) :
    μ ^ k ≠ 1 := by
  have hX : X.det ≠ 0 := hp ▸ mul_ne_zero ha hb
  have hdet := (braid_invariants hX hY hne hbr).1
  rw [trace_mul_adjugate_of_braid hX hY hne hbr, hdet, hp, hs] at hμ
  have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμ
  have hr0 : r ≠ 0 := by omega
  refine pow_ne_one_of_add_inv_eq_aeval (by omega) hω (Complex.isPrimitiveRoot_exp r hr0)
    (P := 1 + Polynomial.X + Polynomial.X ^ (r - 1)) ?_ ?_ hk
  · have hinv : (a / b) ^ (r - 1) = b / a := by
      rw [← inv_div a b]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r), hω.pow_eq_one]
    simp only [map_add, map_one, map_pow, aeval_X, hinv]
    field_simp at hμ ⊢
    linear_combination hμ
  · set ζ := Complex.exp (2 * Real.pi * Complex.I / r) with hζdef
    have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr0
    have hinv : ζ ^ (r - 1) = ζ⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r), hζ.pow_eq_one]
    have hsum : ζ + ζ⁻¹ = ((2 * Real.cos (2 * Real.pi / r) : ℝ) : ℂ) := by
      rw [hζdef, ← Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
      push_cast
      ring_nf
    have hcos : 1 / 2 < Real.cos (2 * Real.pi / r) := by
      rw [← Real.cos_pi_div_three]
      have hr' : (7 : ℝ) ≤ r := by exact_mod_cast hr
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ?_
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [Real.pi_pos]
    simp only [map_add, map_one, map_pow, aeval_X, hinv, add_assoc, hsum]
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith

end WRT.LarsenWang
