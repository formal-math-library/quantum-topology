/-
Positively oriented pairs of vectors of the plane.
-/
import Canon.Skein.Muller.QuantumBracelet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Positive pairs and determinants

Whether two vectors of the coordinate plane form a positively oriented pair, for a given
orientation, depends only on the sign of their determinant.

## Main results

* `Skein.MullerSkein.IsQuantumBracelet.IsPositivePair.of_mul_pos`: pairs with determinants of one
  sign are positive together.
* `Skein.MullerSkein.IsQuantumBracelet.IsPositivePair.planeCross_ne_zero`.
-/

open Module

noncomputable section

namespace Skein.MullerSkein.IsQuantumBracelet

/-- The determinant of two vectors of the coordinate plane. -/
def planeCross (a b : EuclideanSpace ℝ (Fin 2)) : ℝ := a 0 * b 1 - a 1 * b 0

theorem det_basisFun_eq_planeCross (a b : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![a, b] = planeCross a b := by
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, planeCross]
  ring

theorem linearIndependent_of_planeCross_ne_zero {a b : EuclideanSpace ℝ (Fin 2)}
    (h : planeCross a b ≠ 0) : LinearIndependent ℝ ![a, b] := by
  rw [← det_basisFun_eq_planeCross] at h
  exact ((Basis.is_basis_iff_det _).2 (isUnit_iff_ne_zero.2 h)).1

theorem IsPositivePair.planeCross_ne_zero {n : ℕ}
    {w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin n)}
    {a b : EuclideanSpace ℝ (Fin 2)} (h : IsPositivePair w a b) : planeCross a b ≠ 0 := by
  obtain ⟨e, β, -, rfl, rfl⟩ := h
  rw [← det_basisFun_eq_planeCross]
  obtain rfl : n = 2 := by simpa using (Fintype.card_congr e.toEquiv).symm
  obtain rfl : e = OrderIso.refl (Fin 2) := Subsingleton.elim _ _
  have : ![β ((OrderIso.refl (Fin 2)) 0), β ((OrderIso.refl (Fin 2)) 1)] = ⇑β := by
    ext i : 1
    fin_cases i <;> rfl
  rw [this]
  exact isUnit_iff_ne_zero.1 (Basis.isUnit_det _ β)

/-- Whether a pair is positive depends only on the sign of its determinant. -/
theorem IsPositivePair.of_mul_pos {n : ℕ}
    {w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin n)}
    {a b a' b' : EuclideanSpace ℝ (Fin 2)} (h : IsPositivePair w a b)
    (hd : 0 < planeCross a b * planeCross a' b') : IsPositivePair w a' b' := by
  obtain ⟨e, β, hw, rfl, rfl⟩ := h
  obtain rfl : n = 2 := by simpa using (Fintype.card_congr e.toEquiv).symm
  obtain rfl : e = OrderIso.refl (Fin 2) := Subsingleton.elim _ _
  set s := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hne : planeCross a' b' ≠ 0 := right_ne_zero_of_mul hd.ne'
  let β' : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    basisOfLinearIndependentOfCardEqFinrank (linearIndependent_of_planeCross_ne_zero hne)
      (by simp)
  have hβ' : ⇑β' = ![a', b'] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨OrderIso.refl _, β', ?_, by simp [hβ'], by simp [hβ']⟩
  rw [← hw, eq_comm, Basis.orientation_eq_iff_det_pos, hβ']
  have hβ : s.det β = planeCross (β 0) (β 1) := by
    rw [← det_basisFun_eq_planeCross]
    congr 1
    ext i : 1
    fin_cases i <;> rfl
  have key : planeCross a' b' = s.det β * β.det ![a', b'] := by
    have h1 := DFunLike.congr_fun (s.det.eq_smul_basis_det β) ![a', b']
    rw [AlternatingMap.smul_apply, smul_eq_mul] at h1
    rw [← det_basisFun_eq_planeCross]
    exact h1
  have h2 : 0 < planeCross (β 0) (β 1) * planeCross a' b' := hd
  rw [key, hβ] at h2
  by_contra hc
  nlinarith [not_lt.1 hc, mul_self_nonneg (planeCross (β 0) (β 1)), h2]

end Skein.MullerSkein.IsQuantumBracelet

end
