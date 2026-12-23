/-
Tests for the solid angle form.
-/
import Canon.Lemmas.Manifold.SolidAngle
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.SolidAngle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests for `Canon.Manifold.SolidAngle`

* the values on standard frames, the sign of the orientation and the formula by a determinant;
* radial vectors are in the kernel, and the form is unchanged by positive rescalings and by
  rotations, and changes sign under the antipode;
* on the unit sphere it is the volume form of the sphere divided by the area `4π`;
* its integral over the unit sphere, in spherical coordinates, is one;
* it is closed away from the origin.
-/

noncomputable section

namespace Manifold.SolidAngleSanity

open Module
open scoped Real

variable (y u v : EuclideanSpace ℝ (Fin 3))

/-- Property: the form is given by a determinant of coordinates. -/
theorem apply_eq_det : solidAngleForm y ![u, v] =
    (4 * π * ‖y‖ ^ 3)⁻¹ * Matrix.det (!![y 0, u 0, v 0; y 1, u 1, v 1; y 2, u 2, v 2] :
      Matrix (Fin 3) (Fin 3) ℝ) :=
  SolidAngle.apply_eq_det y u v

/-- Value: at `e₀` on `(e₁, e₂)` it is `1/4π`. -/
theorem apply_standard : solidAngleForm (EuclideanSpace.single 0 1)
    ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] = (4 * π)⁻¹ := by
  simp [apply_eq_det, Matrix.det_fin_three]

/-- Value: at `e₁` on `(e₂, e₀)` it is `1/4π` too, and on `(e₀, e₂)` it is `-1/4π`. -/
theorem apply_cyclic : solidAngleForm (EuclideanSpace.single 1 1)
      ![EuclideanSpace.single 2 1, EuclideanSpace.single 0 1] = (4 * π)⁻¹ ∧
    solidAngleForm (EuclideanSpace.single 1 1)
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 2 1] = -(4 * π)⁻¹ := by
  simp [apply_eq_det, Matrix.det_fin_three]

/-- Value: at twice `e₀` the value on a frame is a quarter of that at `e₀`. -/
theorem apply_double : solidAngleForm ((2 : ℝ) • EuclideanSpace.single 0 1)
    ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] = (16 * π)⁻¹ := by
  simp [apply_eq_det, Matrix.det_fin_three, norm_smul]
  field_simp
  norm_num

/-- Property: a radial vector is in the kernel. -/
theorem apply_radial : solidAngleForm y ![y, v] = 0 := by
  simp [apply_eq_det, Matrix.det_fin_three]

/-- Property: the form is that of the sphere pulled back by the radial projection, so that it
does not change when the point and the vectors are scaled by a positive number. -/
theorem apply_smul {c : ℝ} (hc : 0 < c) :
    solidAngleForm (c • y) ![c • u, c • v] = solidAngleForm y ![u, v] :=
  SolidAngle.apply_smul y u v hc

/-- Property: only the part of a vector transverse to the ray counts. -/
theorem apply_add_radial (a b : ℝ) :
    solidAngleForm y ![u + a • y, v + b • y] = solidAngleForm y ![u, v] :=
  SolidAngle.apply_add_radial y u v a b

/-- Property: the antipodal map changes the sign. -/
theorem apply_neg : solidAngleForm (-y) ![-u, -v] = -solidAngleForm y ![u, v] :=
  SolidAngle.apply_neg y u v

/-- Property: rotations preserve the form. -/
theorem apply_rotation (φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hφ : 0 < LinearMap.det (φ.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)) :
    solidAngleForm (φ y) ![φ u, φ v] = solidAngleForm y ![u, v] := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) := ⟨finrank_euclideanSpace_fin⟩
  show (4 * π * ‖φ y‖ ^ 3)⁻¹ * spaceVolume ![φ y, φ u, φ v] =
    (4 * π * ‖y‖ ^ 3)⁻¹ * spaceVolume ![y, u, v]
  rw [φ.norm_map]
  congr 1
  have h : (![φ y, φ u, φ v] : Fin 3 → EuclideanSpace ℝ (Fin 3)) = φ ∘ ![y, u, v] := by
    ext i : 1
    fin_cases i <;> rfl
  show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm
      (![φ y, φ u, φ v] ∘ Fin.cast rfl) =
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm (![y, u, v] ∘ Fin.cast rfl)
  rw [h]
  exact Orientation.volumeForm_comp_linearIsometryEquiv _ φ hφ _

open scoped Manifold in
/-- Property: on the unit sphere the form is the volume form of the sphere over its area `4π`. -/
theorem apply_tangent (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : Fin 2 → TangentSpace (𝓡 2) x) :
    solidAngleForm x
        (fun i => mvfderiv (𝓡 2) (Subtype.val : _ → EuclideanSpace ℝ (Fin 3)) x (v i)) =
      sphereForm 2 x (v ∘ finCongr finrank_euclideanSpace_fin) / (4 * π) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) := ⟨finrank_euclideanSpace_fin⟩
  have h (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
      spaceVolume w = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det w := by
    show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm (w ∘ Fin.cast rfl) = _
    rw [Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 3) ℝ) rfl]
    rfl
  show (4 * π * ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 3)⁻¹ * spaceVolume (Matrix.vecCons _ _) = _
  rw [norm_eq_of_mem_sphere x, h, one_pow, mul_one, inv_mul_eq_div]
  rfl

/-- The spherical coordinates of the unit sphere. -/
def sphericalPoint (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- The derivative of the spherical coordinates in the polar angle. -/
def sphericalPolar (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]

/-- The derivative of the spherical coordinates in the azimuth. -/
def sphericalAzimuth (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(Real.sin θ * Real.sin φ), Real.sin θ * Real.cos φ, 0]

/-- Property: the total integral over the unit sphere is one: on the velocities of the spherical
coordinates, a positive frame of the boundary of the ball, the form is `sin θ / 4π`, and this
integrates to one over `[0, π] × [0, 2π]`. -/
theorem integral_sphere :
    (∀ θ φ : ℝ, solidAngleForm (sphericalPoint θ φ)
      ![sphericalPolar θ φ, sphericalAzimuth θ φ] = Real.sin θ / (4 * π)) ∧
    ∫ θ in (0 : ℝ)..π, ∫ _φ in (0 : ℝ)..2 * π, Real.sin θ / (4 * π) = 1 := by
  refine ⟨fun θ φ => ?_, ?_⟩
  · have hn : ‖sphericalPoint θ φ‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      simp [sphericalPoint, Fin.sum_univ_three]
      nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ]
    rw [apply_eq_det, hn, Matrix.det_fin_three]
    simp [sphericalPoint, sphericalPolar, sphericalAzimuth]
    field_simp
    linear_combination (Real.sin θ * (Real.cos φ ^ 2 + Real.sin φ ^ 2)) *
      Real.sin_sq_add_cos_sq θ + Real.sin θ * Real.sin_sq_add_cos_sq φ
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_sin]
    simp
    field_simp
    norm_num

/-- The derivative of the normalising factor. -/
theorem hasFDerivAt_factor (hy : y ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => (4 * π * ‖z‖ ^ 3)⁻¹)
      ((-3 / (4 * π * ‖y‖ ^ 5)) • innerSL ℝ y) y :=
  SolidAngle.hasFDerivAt_factor y hy

theorem differentiableAt_solidAngleForm (hy : y ≠ 0) : DifferentiableAt ℝ solidAngleForm y :=
  SolidAngle.differentiableAt_solidAngleForm y hy

/-- Property: the form is closed away from the origin. -/
theorem extDeriv_eq_zero (hy : y ≠ 0) : _root_.extDeriv solidAngleForm y = 0 :=
  SolidAngle.extDeriv_eq_zero y hy

/-- Value: at the origin, outside its domain, the form takes the value zero. -/
theorem apply_origin : solidAngleForm 0 ![u, v] = 0 := by
  simp [apply_eq_det]

end Manifold.SolidAngleSanity

end
