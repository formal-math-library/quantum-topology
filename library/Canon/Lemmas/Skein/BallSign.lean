/-
The Jacobian sign of oriented coordinate balls of `ℝ³`.
-/
import Canon.Lemmas.Skein.CubeChart
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Manifold.Orientation.Euclidean

/-!
# The Jacobian sign of oriented coordinate balls of `ℝ³`

An oriented coordinate ball `φ` of `ℝ³` with the standard orientation has positive Jacobian
determinant at every point.  The determinant is taken of the derivative of `φ` in the
coordinates of `ℝ × ℝ × ℝ` (`Skein.cubeMap φ`), as the triple product `GaussLinking.det3` of its
three partial derivatives: this is the form in which the sign enters the Gauss linking integrals
of the bands of a skein triple.

## Main results

* `Skein.IsOrientedBall.contDiff`, `Skein.IsOrientedBall.injective_fderiv`: an oriented coordinate
  ball of `ℝ³` is smooth with injective derivative.
* `Skein.IsOrientedBall.det3_pos`: the Jacobian determinant is positive for the standard
  orientation.
-/

open scoped Manifold ContDiff

open Module

noncomputable section

namespace Skein

open Knot (coords3 coords3_apply)

open GaussLinking

/-- The triple product of the images of the three coordinate vectors under a linear map of
Euclidean 3-space, taken in coordinates, is the determinant of the map. -/
theorem det3_coords3_eq_det
    (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    det3 (coords3 (D (ofCoords3 (1, 0, 0)))) (coords3 (D (ofCoords3 (0, 1, 0))))
        (coords3 (D (ofCoords3 (0, 0, 1)))) =
      LinearMap.det (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  have h0 : ofCoords3 (1, 0, 0) = EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
    rw [ofCoords3_apply]
    ext i
    fin_cases i <;> simp
  have h1 : ofCoords3 (0, 1, 0) = EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
    rw [ofCoords3_apply]
    ext i
    fin_cases i <;> simp
  have h2 : ofCoords3 (0, 0, 1) = EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
    rw [ofCoords3_apply]
    ext i
    fin_cases i <;> simp
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three,
    h0, h1, h2]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, coords3_apply, det3,
    ContinuousLinearMap.coe_coe]
  ring

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- An oriented coordinate ball of `ℝ³` is a smooth map. -/
theorem IsOrientedBall.contDiff {o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hφ : IsOrientedBall o φ) : ContDiff ℝ ∞ φ :=
  contMDiff_iff_contDiff.1 hφ.1

/-- The derivative of the coordinate form of a smooth map of `ℝ³`. -/
theorem fderiv_cubeMap (hφ : ContDiff ℝ ∞ φ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (cubeMap φ) p v = coords3 (fderiv ℝ φ (ofCoords3 p) (ofCoords3 v)) := by
  have hd : DifferentiableAt ℝ φ (ofCoords3 p) :=
    (hφ.differentiable (by simp)).differentiableAt
  have h : HasFDerivAt (cubeMap φ)
      (coords3.comp ((fderiv ℝ φ (ofCoords3 p)).comp ofCoords3)) p :=
    coords3.hasFDerivAt.comp p (hd.hasFDerivAt.comp p ofCoords3.hasFDerivAt)
  rw [h.fderiv]
  rfl

/-- The Jacobian determinant of a smooth map of `ℝ³`, as the triple product of the partial
derivatives of its coordinate form. -/
theorem det3_fderiv_cubeMap (hφ : ContDiff ℝ ∞ φ) (p : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ (cubeMap φ) p (1, 0, 0)) (fderiv ℝ (cubeMap φ) p (0, 1, 0))
        (fderiv ℝ (cubeMap φ) p (0, 0, 1)) =
      LinearMap.det (fderiv ℝ φ (ofCoords3 p) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  rw [fderiv_cubeMap hφ, fderiv_cubeMap hφ, fderiv_cubeMap hφ, det3_coords3_eq_det]

/-- The Jacobian determinant of an oriented coordinate ball of `ℝ³` is positive when the
orientation is the standard one at the image point and negative when it is the opposite one. -/
theorem IsOrientedBall.det_fderiv_cases
    {o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hφ : IsOrientedBall o φ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (0 < LinearMap.det (fderiv ℝ φ x :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∧
      o.toFun (φ x) = (Manifold.Orientation.euclidean 3).toFun (φ x)) ∨
    (LinearMap.det (fderiv ℝ φ x :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0 ∧
      o.toFun (φ x) = -(Manifold.Orientation.euclidean 3).toFun (φ x)) :=
  (Manifold.exists_linearEquiv_mfderiv_map_eq_iff φ x _ _).1 (hφ.2.1 x)

/-- An oriented coordinate ball of `ℝ³` with its standard orientation has positive Jacobian
determinant at every point. -/
theorem IsOrientedBall.det3_pos (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (cubeMap φ) p (1, 0, 0)) (fderiv ℝ (cubeMap φ) p (0, 1, 0))
      (fderiv ℝ (cubeMap φ) p (0, 0, 1)) := by
  rw [det3_fderiv_cubeMap hφ.contDiff]
  rcases hφ.det_fderiv_cases (ofCoords3 p) with h | h
  · exact h.1
  · exact absurd h.2 (Module.Ray.ne_neg_self _)

/-- The derivative of an oriented coordinate ball of `ℝ³` is injective at every point. -/
theorem IsOrientedBall.injective_fderiv
    {o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hφ : IsOrientedBall o φ)
    (x : EuclideanSpace ℝ (Fin 3)) : Function.Injective (fderiv ℝ φ x) := by
  have hdet : LinearMap.det (fderiv ℝ φ x :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    rcases hφ.det_fderiv_cases x with h | h
    · exact h.1.ne'
    · exact h.1.ne
  exact (LinearMap.equivOfDetNeZero _ hdet).injective

end Skein
