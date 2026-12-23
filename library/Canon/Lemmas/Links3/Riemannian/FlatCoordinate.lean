/-
Gradient and Hessian of a coordinate function of flat space.
-/
import Canon.Published3.Riemannian.Hessian
import Canon.Published3.Riemannian.HessianEndomorphism
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinate functions of flat space

* `Published3.Riemannian.gradient_coordinate`: the gradient of the `i`-th coordinate of `ℝⁿ`, for
  the flat metric, is the `i`-th vector of the standard basis.
* `Published3.Riemannian.hessian_coordinate` and
  `Published3.Riemannian.hessianEndomorphism_coordinate`: the Hessian of a coordinate vanishes.
* `Published3.Riemannian.flat_plane_apply`: the flat metric of the plane in its coordinates.
-/

namespace Published3.Riemannian

variable {n : ℕ}

/-- The differential of a coordinate of `ℝⁿ`. -/
theorem fderiv_coordinate (i : Fin n) :
    (fderiv ℝ fun z : EuclideanSpace ℝ (Fin n) => z i) = fun _ => EuclideanSpace.proj i :=
  funext fun _ => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).fderiv

/-- The gradient of a coordinate of flat space is a vector of the standard basis. -/
theorem gradient_coordinate (i : Fin n) :
    gradient (E := EuclideanSpace ℝ (Fin n)) (M := EuclideanSpace ℝ (Fin n))
      (fun _ => innerSL ℝ) (fun z => z i) = fun _ => EuclideanSpace.single i 1 := by
  have hinv : (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] _ →L[ℝ] ℝ).IsInvertible :=
    ⟨(InnerProductSpace.toDual ℝ _).toContinuousLinearEquiv, rfl⟩
  have h : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
      innerSL ℝ (EuclideanSpace.single i 1) := by
    ext w
    simp [EuclideanSpace.inner_single_left]
  funext y
  rw [gradient_eq_inverse, fderiv_coordinate, h, hinv.inverse_apply_self]

/-- The Christoffel symbols of a constant metric vanish. -/
theorem christoffel_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (y u v : E) : _root_.Riemannian.christoffel (fun _ => B) y u v = 0 := by
  simp [_root_.Riemannian.christoffel, _root_.Riemannian.christoffelLower]

/-- The Hessian of a coordinate of flat space vanishes. -/
theorem hessian_coordinate (i : Fin n) (y u v : EuclideanSpace ℝ (Fin n)) :
    hessian (fun _ => innerSL ℝ) (fun z => z i) y u v = 0 := by
  rw [hessian, fderiv_coordinate, christoffel_constant]
  simp

/-- The gradient of a coordinate of flat space is parallel. -/
theorem hessianEndomorphism_coordinate (i : Fin n) (y u : EuclideanSpace ℝ (Fin n)) :
    hessianEndomorphism (fun _ => innerSL ℝ) (fun z => z i) y u = 0 := by
  rw [hessianEndomorphism, gradient_coordinate, christoffel_constant]
  simp

/-- The flat metric of the plane in its two coordinates. -/
theorem flat_plane_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) u v =
      u 0 * v 0 + u 1 * v 1 := by
  rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

end Published3.Riemannian
