import Canon.Lemmas.NumberTheory.DedekindInverse
import Canon.NumberTheory.ModularForms.RademacherPsi
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.Modular
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Rademacher's functions on `SL(2, ℤ)`

For `A = (a b; c d)` the function `Matrix.SpecialLinearGroup.rademacherPhi` is `Φ A = b / d`
when `c = 0` and `Φ A = (a + d) / c - 12 sign c s(d, |c|)` otherwise; the function
`Matrix.SpecialLinearGroup.rademacherPsi` is `Ψ A = Φ A - 3 sign (c (a + d))`.  By Dedekind
reciprocity `Φ (T ^ n A) = Φ A + n` and `Φ (S A) = Φ A - 3 sign (a c)`; so both are integers,
both change sign under inversion, and `Ψ` is invariant under conjugation.
-/

open Matrix
open Matrix.SpecialLinearGroup (rademacherPhi rademacherPsi)
open scoped MatrixGroups

namespace TorusBundle

/-- `Ψ` is `Φ` less `3 sign (c (a + d))`. -/
theorem rademacherPsi_eq_rademacherPhi (A : SL(2, ℤ)) :
    rademacherPsi A = rademacherPhi A - 3 * ((A 1 0 * (A 0 0 + A 1 1)).sign : ℚ) :=
  rfl

/-- `Φ` in terms of the four entries when the lower left one is not zero, with `s(d, |c|)`
written as the sum of the first argument `sign c * a`. -/
theorem rademacherPhi_eq {A : SL(2, ℤ)} (hc : A 1 0 ≠ 0) :
    rademacherPhi A = ((A 0 0 : ℚ) + A 1 1) / A 1 0 -
      12 * dedekindSum ((A 1 0).sign * A 0 0) (A 1 0).natAbs := by
  have hd := A.det_coe
  rw [det_fin_two] at hd
  have h1 : dedekindSum (A 1 1) (A 1 0).natAbs = dedekindSum (A 0 0) (A 1 0).natAbs :=
    dedekindSum_eq_of_mul_modEq_one (Int.ModEq.symm (Int.modEq_iff_dvd.2 (by
      rw [Int.natAbs_dvd]
      exact ⟨A 0 1, by linear_combination hd⟩)))
  rw [rademacherPhi, if_neg hc, h1]
  rcases lt_or_gt_of_ne hc with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, neg_one_mul, dedekindSum_neg]
    simp
  · simp [Int.sign_eq_one_of_pos h]

/-- `Φ` of the identity. -/
theorem rademacherPhi_one : rademacherPhi 1 = 0 := by simp [rademacherPhi]

/-- The shear `T ^ n` on the left adds `n` to `Φ`. -/
theorem rademacherPhi_T_zpow_mul (n : ℤ) (A : SL(2, ℤ)) :
    rademacherPhi (ModularGroup.T ^ n * A) = rademacherPhi A + n := by
  have hd := A.det_coe
  rw [det_fin_two] at hd
  have e : ∀ i, (ModularGroup.T ^ n * A) 0 i = A 0 i + n * A 1 i ∧
      (ModularGroup.T ^ n * A) 1 i = A 1 i := fun i => by
    simp only [SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, mul_apply, Fin.sum_univ_two]
    simp
  simp only [rademacherPhi, (e 0).1, (e 0).2, (e 1).1, (e 1).2]
  split_ifs with hc
  · have h1 : A 1 1 ≠ 0 := fun h => by simp [h, hc] at hd
    push_cast
    field_simp
  · push_cast
    field_simp
    ring

/-- The rotation `S` on the left takes `3 sign (a c)` from `Φ`. -/
theorem rademacherPhi_S_mul (A : SL(2, ℤ)) :
    rademacherPhi (ModularGroup.S * A) = rademacherPhi A - 3 * ((A 0 0 * A 1 0).sign : ℚ) := by
  have hd := A.det_coe
  rw [det_fin_two] at hd
  have e : ∀ i, (ModularGroup.S * A) 0 i = -A 1 i ∧ (ModularGroup.S * A) 1 i = A 0 i := fun i => by
    simp [mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]
  by_cases hc : A 1 0 = 0
  · rw [hc, mul_zero] at hd ⊢
    have hu : A 0 0 = 1 ∧ A 1 1 = 1 ∨ A 0 0 = -1 ∧ A 1 1 = -1 := by
      rw [sub_zero] at hd
      exact Int.eq_one_or_neg_one_of_mul_eq_one' hd
    simp only [rademacherPhi, (e 0).1, (e 0).2, (e 1).1, (e 1).2, hc]
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, dedekindSum]
  by_cases ha : A 0 0 = 0
  · simp only [rademacherPhi, (e 0).1, (e 0).2, (e 1).1, (e 1).2, ha, if_neg hc]
    rw [ha, zero_mul, zero_sub] at hd
    have hu : A 0 1 = -1 ∧ A 1 0 = 1 ∨ A 0 1 = 1 ∧ A 1 0 = -1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' (show -A 0 1 * A 1 0 = 1 by linarith) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, h2⟩
      · exact Or.inr ⟨by omega, h2⟩
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, dedekindSum, div_neg]
  have h2 : dedekindSum (A 0 1) (A 0 0).natAbs = -dedekindSum (A 1 0) (A 0 0).natAbs := by
    refine dedekindSum_eq_neg_of_mul_modEq_neg_one (Int.modEq_iff_dvd.2 ?_)
    rw [Int.natAbs_dvd]
    exact ⟨-A 1 1, by linear_combination hd⟩
  have h3 := dedekindSum_sign_reciprocity ha hc
    ⟨A 1 1, -A 0 1, by linear_combination hd⟩
  rw [rademacherPhi_eq hc, rademacherPhi, (e 0).1, (e 1).2, (e 0).2, if_neg ha, h2]
  have h4 : dedekindSum ((A 0 0).sign * A 1 0) (A 0 0).natAbs =
      ((A 0 0).sign : ℚ) * dedekindSum (A 1 0) (A 0 0).natAbs := by
    rcases lt_or_gt_of_ne ha with h | h
    · rw [Int.sign_eq_neg_one_of_neg h, neg_one_mul, dedekindSum_neg]
      simp
    · simp [Int.sign_eq_one_of_pos h]
  rw [h4] at h3
  have ha' : (A 0 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have hc' : (A 1 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  have hd' : (A 0 0 : ℚ) * A 1 1 - A 0 1 * A 1 0 = 1 := by exact_mod_cast hd
  push_cast at h3 ⊢
  field_simp at h3 ⊢
  linear_combination h3 - hd'

/-- `Φ` changes sign under inversion. -/
theorem rademacherPhi_inv (A : SL(2, ℤ)) : rademacherPhi A⁻¹ = -rademacherPhi A := by
  have hd := A.det_coe
  rw [det_fin_two] at hd
  have e00 : A⁻¹ 0 0 = A 1 1 := by simp [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  have e01 : A⁻¹ 0 1 = -A 0 1 := by simp [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  have e10 : A⁻¹ 1 0 = -A 1 0 := by simp [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  have e11 : A⁻¹ 1 1 = A 0 0 := by simp [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  by_cases hc : A 1 0 = 0
  · rw [hc, mul_zero, sub_zero] at hd
    simp only [rademacherPhi, e00, e01, e10, e11, hc, neg_zero, if_true]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [h1, h2, div_neg]
  · have h1 : dedekindSum (A 1 1) (A 1 0).natAbs = dedekindSum (A 0 0) (A 1 0).natAbs :=
      dedekindSum_eq_of_mul_modEq_one (Int.ModEq.symm (Int.modEq_iff_dvd.2 (by
        rw [Int.natAbs_dvd]
        exact ⟨A 0 1, by linear_combination hd⟩)))
    simp only [rademacherPhi, e00, e10, e11, if_neg hc, if_neg (neg_ne_zero.2 hc), Int.natAbs_neg,
      h1, Int.sign_neg]
    push_cast
    ring

/-- `Ψ` changes sign under inversion. -/
theorem rademacherPsi_inv (A : SL(2, ℤ)) : rademacherPsi A⁻¹ = -rademacherPsi A := by
  have e00 : A⁻¹ 0 0 = A 1 1 := by simp [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  have e10 : A⁻¹ 1 0 = -A 1 0 := by simp [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  have e11 : A⁻¹ 1 1 = A 0 0 := by simp [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  rw [rademacherPsi_eq_rademacherPhi, rademacherPsi_eq_rademacherPhi, rademacherPhi_inv, e00, e10,
    e11, add_comm (A 1 1), neg_mul, Int.sign_neg]
  push_cast
  ring

/-- `Φ` takes integral values. -/
theorem exists_int_eq_rademacherPhi (A : SL(2, ℤ)) : ∃ n : ℤ, rademacherPhi A = n := by
  have hmem : A ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top A
  induction hmem using Subgroup.closure_induction_left with
  | one => exact ⟨0, by simp [rademacherPhi_one]⟩
  | mul_left x hx y _ ih =>
    obtain ⟨n, hn⟩ := ih
    rcases hx with rfl | rfl
    · exact ⟨n - 3 * (y 0 0 * y 1 0).sign, by rw [rademacherPhi_S_mul, hn]; push_cast; ring⟩
    · refine ⟨n + 1, ?_⟩
      have := rademacherPhi_T_zpow_mul 1 y
      rw [zpow_one] at this
      rw [this, hn]
      push_cast
      ring
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨n, hn⟩ := ih
    rcases hx with rfl | rfl
    · refine ⟨n + 3 * ((ModularGroup.S⁻¹ * y) 0 0 * (ModularGroup.S⁻¹ * y) 1 0).sign, ?_⟩
      have := rademacherPhi_S_mul (ModularGroup.S⁻¹ * y)
      rw [mul_inv_cancel_left, hn] at this
      push_cast
      linarith
    · refine ⟨n - 1, ?_⟩
      have := rademacherPhi_T_zpow_mul (-1) y
      rw [zpow_neg_one] at this
      rw [this, hn]
      push_cast
      ring

/-- `Ψ` takes integral values. -/
theorem exists_int_eq_rademacherPsi (A : SL(2, ℤ)) : ∃ n : ℤ, rademacherPsi A = n := by
  obtain ⟨n, hn⟩ := exists_int_eq_rademacherPhi A
  exact ⟨n - 3 * (A 1 0 * (A 0 0 + A 1 1)).sign, by
    rw [rademacherPsi_eq_rademacherPhi, hn]; push_cast; ring⟩

/-- The shear `T ^ n` on the right adds `n` to `Φ`. -/
theorem rademacherPhi_mul_T_zpow (n : ℤ) (A : SL(2, ℤ)) :
    rademacherPhi (A * ModularGroup.T ^ n) = rademacherPhi A + n := by
  have h := rademacherPhi_T_zpow_mul (-n) A⁻¹
  rw [← neg_inj, ← rademacherPhi_inv, _root_.mul_inv_rev, ← zpow_neg, h, rademacherPhi_inv]
  push_cast
  ring

/-- A hyperbolic matrix has no zero off the diagonal. -/
theorem offDiag_ne_zero {A : SL(2, ℤ)} (hA : 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)|) :
    A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 := by
  have hd := A.det_coe
  rw [det_fin_two] at hd
  rw [trace_fin_two] at hA
  constructor <;> intro h <;> rw [h] at hd <;> simp only [zero_mul, mul_zero, sub_zero] at hd <;>
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1, h2] at hA <;> norm_num at hA

/-- `Ψ` is invariant under conjugation by `T ^ n`. -/
theorem rademacherPsi_conj_T_zpow (n : ℤ) (A : SL(2, ℤ)) :
    rademacherPsi (ModularGroup.T ^ n * A * (ModularGroup.T ^ n)⁻¹) = rademacherPsi A := by
  have e : (ModularGroup.T ^ n * A * (ModularGroup.T ^ n)⁻¹) 1 0 = A 1 0 ∧
      (ModularGroup.T ^ n * A * (ModularGroup.T ^ n)⁻¹) 0 0 +
        (ModularGroup.T ^ n * A * (ModularGroup.T ^ n)⁻¹) 1 1 = A 0 0 + A 1 1 := by
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, ModularGroup.coe_T_zpow,
      adjugate_fin_two_of, mul_apply, Fin.sum_univ_two]
    simp
    ring
  rw [rademacherPsi_eq_rademacherPhi, rademacherPsi_eq_rademacherPhi,
    e.1, e.2, ← zpow_neg, rademacherPhi_mul_T_zpow, rademacherPhi_T_zpow_mul]
  push_cast
  ring

/-- With `a d - b c = 1`,
`sign (a c) + sign (a b) = sign (b (a + d)) + sign (c (a + d))`. -/
theorem sign_identity {a b c d : ℤ} (hd : a * d - b * c = 1) :
    (a * c).sign + (a * b).sign = (b * (a + d)).sign + (c * (a + d)).sign := by
  rcases le_or_gt (a * d) 0 with had | had
  · have hbc : b * c < 0 := by linarith
    have h : c.sign = -b.sign := by
      rcases mul_neg_iff.1 hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg, h1, h2]
    simp only [Int.sign_mul, h]
    ring
  · simp only [Int.sign_mul]
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos had with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Int.sign_eq_one_of_pos h1, Int.sign_eq_one_of_pos (show 0 < a + d by linarith)]
      ring
    · rw [Int.sign_eq_neg_one_of_neg h1,
        Int.sign_eq_neg_one_of_neg (show a + d < 0 by linarith)]
      ring

/-- `Ψ` is invariant under conjugation by `S`. -/
theorem rademacherPsi_conj_S (A : SL(2, ℤ)) :
    rademacherPsi (ModularGroup.S * A * ModularGroup.S⁻¹) = rademacherPsi A := by
  have hd := A.det_coe
  rw [det_fin_two] at hd
  have h1 := rademacherPhi_S_mul A
  have h2 := rademacherPhi_S_mul (ModularGroup.S * A)⁻¹
  have hflip : ModularGroup.S * (ModularGroup.S * A)⁻¹ =
      (ModularGroup.S * A * ModularGroup.S⁻¹)⁻¹ := by group
  rw [hflip, rademacherPhi_inv, rademacherPhi_inv] at h2
  have e : (ModularGroup.S * A)⁻¹ 0 0 = A 0 1 ∧ (ModularGroup.S * A)⁻¹ 1 0 = -A 0 0 := by
    simp [mul_apply, Fin.sum_univ_two, ModularGroup.coe_S, SpecialLinearGroup.coe_inv,
      adjugate_fin_two]
  rw [e.1, e.2] at h2
  have e' : (ModularGroup.S * A * ModularGroup.S⁻¹) 1 0 = -A 0 1 ∧
      (ModularGroup.S * A * ModularGroup.S⁻¹) 0 0 +
        (ModularGroup.S * A * ModularGroup.S⁻¹) 1 1 = A 0 0 + A 1 1 := by
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, ModularGroup.coe_S,
      adjugate_fin_two_of, mul_apply, Fin.sum_univ_two]
    simp
    ring
  rw [rademacherPsi_eq_rademacherPhi, rademacherPsi_eq_rademacherPhi, e'.1, e'.2]
  have key : ((A 0 0 * A 1 0).sign : ℚ) + ((A 0 0 * A 0 1).sign : ℚ) =
      ((A 0 1 * (A 0 0 + A 1 1)).sign : ℚ) + ((A 1 0 * (A 0 0 + A 1 1)).sign : ℚ) := by
    exact_mod_cast sign_identity hd
  rw [mul_neg, Int.sign_neg, mul_comm (A 0 1)] at h2
  rw [neg_mul, Int.sign_neg]
  push_cast at h2 ⊢
  linarith

/-- The trace of a conjugate is the trace. -/
theorem trace_conj_SL (g A : SL(2, ℤ)) :
    Matrix.trace ((g * A * g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [SpecialLinearGroup.coe_mul, trace_mul_comm, ← SpecialLinearGroup.coe_mul,
    inv_mul_cancel_left]

/-- **`Ψ` is invariant under conjugation.** -/
theorem rademacherPsi_conj (g A : SL(2, ℤ)) :
    rademacherPsi (g * A * g⁻¹) = rademacherPsi A := by
  have hmem : g ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top g
  induction hmem using Subgroup.closure_induction_left with
  | one => simp
  | mul_left x hx y _ ih =>
    rw [show x * y * A * (x * y)⁻¹ = x * (y * A * y⁻¹) * x⁻¹ by group]
    rcases hx with rfl | rfl
    · rw [rademacherPsi_conj_S, ih]
    · simpa [ih] using rademacherPsi_conj_T_zpow 1 (y * A * y⁻¹)
  | inv_mul_cancel x hx y _ ih =>
    rw [show x⁻¹ * y * A * (x⁻¹ * y)⁻¹ = x⁻¹ * (y * A * y⁻¹) * x by group]
    rcases hx with rfl | rfl
    · rw [← rademacherPsi_conj_S (ModularGroup.S⁻¹ * (y * A * y⁻¹) * ModularGroup.S),
        show ModularGroup.S * (ModularGroup.S⁻¹ * (y * A * y⁻¹) * ModularGroup.S) *
          ModularGroup.S⁻¹ = y * A * y⁻¹ by group]
      exact ih
    · simpa [ih] using rademacherPsi_conj_T_zpow (-1) (y * A * y⁻¹)

/-- Conjugate matrices have the same `Ψ`. -/
theorem rademacherPsi_eq_of_isConj {A B : SL(2, ℤ)} (h : IsConj A B) :
    rademacherPsi A = rademacherPsi B := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  exact (rademacherPsi_conj g A).symm

/-- A matrix conjugate to its inverse has `Ψ = 0`. -/
theorem rademacherPsi_eq_zero_of_isConj_inv {A : SL(2, ℤ)} (h : IsConj A A⁻¹) :
    rademacherPsi A = 0 := by
  have h' := rademacherPsi_eq_of_isConj h
  rw [rademacherPsi_inv] at h'
  linarith

end TorusBundle
