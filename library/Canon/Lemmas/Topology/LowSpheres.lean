import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Unit spheres of low-dimensional Euclidean spaces

* `EuclideanSpace.isEmpty_sphere_fin_zero`: the unit sphere of the zero-dimensional Euclidean
  space is empty.
* `Circle.homeomorphSphere : Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`: Mathlib's
  `Circle`, the unit circle of the complex plane, is the unit sphere of the Euclidean plane; the
  homeomorphism is given by real and imaginary part.
-/

namespace EuclideanSpace

/-- The unit sphere of the zero-dimensional Euclidean space is empty. -/
theorem isEmpty_sphere_fin_zero : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
  ⟨fun x => by
    have h : ‖(x : EuclideanSpace ℝ (Fin 0))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    rw [Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at h
    exact zero_ne_one h⟩

end EuclideanSpace

namespace Circle

/-- The unit circle of the complex plane is homeomorphic to the unit sphere of the Euclidean
plane: a complex number of norm one goes to the pair of its real and imaginary parts. -/
noncomputable def homeomorphSphere :
    Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (show Circle ≃ₜ Metric.sphere (0 : ℂ) 1 from Homeomorph.refl _).trans
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun x => by simp)

/-- The first coordinate of the image of `z` is the real part of `z`. -/
@[simp]
theorem homeomorphSphere_apply_zero (z : Circle) :
    (homeomorphSphere z : EuclideanSpace ℝ (Fin 2)) 0 = (z : ℂ).re := by
  change Complex.orthonormalBasisOneI.repr (z : ℂ) 0 = _
  simp [Complex.orthonormalBasisOneI]

/-- The second coordinate of the image of `z` is the imaginary part of `z`. -/
@[simp]
theorem homeomorphSphere_apply_one (z : Circle) :
    (homeomorphSphere z : EuclideanSpace ℝ (Fin 2)) 1 = (z : ℂ).im := by
  change Complex.orthonormalBasisOneI.repr (z : ℂ) 1 = _
  simp [Complex.orthonormalBasisOneI]

end Circle
