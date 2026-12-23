/-
Properties of the solid angle form of three-space.
-/
import Canon.Manifold.SolidAngle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The solid angle form

* `Manifold.SolidAngle.apply_eq_det`: the form as a determinant;
* `apply_smul`, `apply_add_radial`, `apply_neg`: positive scaling, radial vectors, the antipode;
* `extDeriv_eq_zero`: it is closed away from the origin.
-/

noncomputable section

namespace Manifold.SolidAngle

open Module
open scoped Real

variable (y u v : EuclideanSpace ℝ (Fin 3))

/-- The form is given by a determinant of coordinates. -/
theorem apply_eq_det : solidAngleForm y ![u, v] =
    (4 * π * ‖y‖ ^ 3)⁻¹ * Matrix.det (!![y 0, u 0, v 0; y 1, u 1, v 1; y 2, u 2, v 2] :
      Matrix (Fin 3) (Fin 3) ℝ) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) := ⟨finrank_euclideanSpace_fin⟩
  have h : spaceVolume ![y, u, v] = Matrix.det (!![y 0, u 0, v 0; y 1, u 1, v 1; y 2, u 2, v 2] :
      Matrix (Fin 3) (Fin 3) ℝ) := by
    show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm
      (![y, u, v] ∘ Fin.cast rfl) = _
    rw [Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 3) ℝ) rfl,
      Basis.det_apply]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← h]
  rfl

/-- the form is that of the sphere pulled back by the radial projection, so that it
does not change when the point and the vectors are scaled by a positive number. -/
theorem apply_smul {c : ℝ} (hc : 0 < c) :
    solidAngleForm (c • y) ![c • u, c • v] = solidAngleForm y ![u, v] := by
  simp only [apply_eq_det, Matrix.det_fin_three, norm_smul, Real.norm_of_nonneg hc.le]
  simp
  field_simp

/-- only the part of a vector transverse to the ray counts. -/
theorem apply_add_radial (a b : ℝ) :
    solidAngleForm y ![u + a • y, v + b • y] = solidAngleForm y ![u, v] := by
  simp only [apply_eq_det]
  congr 1
  simp [Matrix.det_fin_three]
  ring

/-- the antipodal map changes the sign. -/
theorem apply_neg : solidAngleForm (-y) ![-u, -v] = -solidAngleForm y ![u, v] := by
  simp [apply_eq_det, Matrix.det_fin_three]
  ring

/-- The derivative of the normalising factor. -/
theorem hasFDerivAt_factor (hy : y ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => (4 * π * ‖z‖ ^ 3)⁻¹)
      ((-3 / (4 * π * ‖y‖ ^ 5)) • innerSL ℝ y) y := by
  have h0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hn : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
    have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (pow_ne_zero 2 h0.ne')
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp
    field_simp
  refine ((hasDerivAt_inv (mul_ne_zero (by positivity) (pow_ne_zero 3 h0.ne'))).comp_hasFDerivAt y
    ((hn.pow 3).const_mul (4 * π))).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp
  field_simp

theorem differentiableAt_solidAngleForm (hy : y ≠ 0) : DifferentiableAt ℝ solidAngleForm y :=
  (hasFDerivAt_factor y hy).differentiableAt.smul spaceVolume.curryLeft.differentiableAt

/-- the form is closed away from the origin. -/
theorem extDeriv_eq_zero (hy : y ≠ 0) : _root_.extDeriv solidAngleForm y = 0 := by
  ext w
  rw [_root_.extDeriv_apply (differentiableAt_solidAngleForm y hy)]
  have hd : ∀ a b z : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun x => solidAngleForm x ![a, b]) y z =
        (4 * π * ‖y‖ ^ 3)⁻¹ * (spaceVolume.curryLeft z ![a, b]) +
          (spaceVolume.curryLeft y ![a, b]) * (-3 / (4 * π * ‖y‖ ^ 5) * inner ℝ y z) := by
    intro a b z
    have h := (hasFDerivAt_factor y hy).mul
      (((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ ![a, b]).comp
        spaceVolume.curryLeft).hasFDerivAt (x := y))
    have h' : (fun x => solidAngleForm x ![a, b]) =
        fun x => (4 * π * ‖x‖ ^ 3)⁻¹ * spaceVolume.curryLeft x ![a, b] := rfl
    rw [h', show fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) =>
      (4 * π * ‖x‖ ^ 3)⁻¹ * spaceVolume.curryLeft x ![a, b]) y = _ from h.fderiv]
    simp
  have hv : ∀ z a b : EuclideanSpace ℝ (Fin 3), spaceVolume.curryLeft z ![a, b] =
      Matrix.det (!![z 0, a 0, b 0; z 1, a 1, b 1; z 2, a 2, b 2] :
        Matrix (Fin 3) (Fin 3) ℝ) := by
    intro z a b
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) := ⟨finrank_euclideanSpace_fin⟩
    show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm
      (![z, a, b] ∘ Fin.cast rfl) = _
    rw [Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 3) ℝ) rfl, Basis.det_apply]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hr : ∀ i : Fin 3, i.removeNth w = ![w (i.succAbove 0), w (i.succAbove 1)] := fun i => by
    funext j
    fin_cases j <;> rfl
  simp only [hr, hd, hv]
  simp [Matrix.det_fin_three, PiLp.inner_apply, Fin.sum_univ_three, Fin.succAbove]
  have h0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  field_simp
  rw [hn]
  ring

end Manifold.SolidAngle

end
