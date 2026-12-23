/-
The direction from a basepoint on the equatorial sphere of the 3-sphere.
-/
import Canon.Lemmas.Manifold3.HandleslideDegree
import Canon.Lemmas.Manifold3.SphereHandleslide

/-!
# The direction from the basepoint `0` on the equatorial sphere

Through the stereographic projection the equatorial sphere of the 3-sphere without its pole is
the complex plane.  The direction of a point seen from the origin is a continuous map from the
sphere without the three basepoints `0`, `1` and the pole to the circle, and along a circle
about the origin it is the parameter of the circle: such a circle goes once around the
basepoint `0`.

## Main definitions and results

* `Manifold3.SphereSlide.directionZero`: the direction from the basepoint `0`.
* `Manifold3.SphereSlide.continuousOn_directionZero`: it is continuous off the basepoints.
* `Manifold3.SphereSlide.directionZero_circ`: its value along a circle about `0`.
-/

open Set Metric Topology

namespace Manifold3

namespace SphereSlide

open UnknotDiagram

/-- The direction, seen from the origin of the plane, of the stereographic projection of a point
of the sphere; at the points that project to the origin the value is `1`. -/
noncomputable def directionZero (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Circle :=
  if h : stereoInv y = 0 then 1 else Circle.direction (stereoInv y) h

/-- Off the basepoints the stereographic projection of a point of the surface is not zero. -/
theorem stereoInv_ne_zero {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ (lower ∩ upper) \ range basepoints) : stereoInv y ≠ 0 := fun h0 => by
  have hp : y ≠ pole := fun h => hy.2 ⟨2, h.symm⟩
  have h1 := stereo_stereoInv hy.1 hp
  rw [h0] at h1
  exact hy.2 ⟨0, h1⟩

/-- The direction from the basepoint `0` is continuous on the surface without the basepoints. -/
theorem continuousOn_directionZero :
    ContinuousOn directionZero ((lower ∩ upper) \ range basepoints) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous fun p : ((lower ∩ upper) \ range basepoints : Set _) =>
      stereoInv (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    continuous_stereoInv_comp continuous_subtype_val (fun p => p.2.1)
      fun p h => p.2.2 ⟨2, h.symm⟩
  refine (Circle.continuous_direction h1 fun p => stereoInv_ne_zero p.2).congr fun p => ?_
  rw [domRestrict_apply, directionZero, dif_neg (stereoInv_ne_zero p.2)]

/-- Along the circle of radius `ρ` about `0` the direction from `0` is the parameter of the
circle. -/
theorem directionZero_circ {ρ : ℝ} (hρ : 0 < ρ) (u : Circle) :
    directionZero (circ 0 ρ u) = u := by
  have h1 : stereoInv (circ 0 ρ u) = (ρ : ℂ) * (u : ℂ) := by
    rw [circ, stereoInv_stereo]
    simp
  have h0 : stereoInv (circ 0 ρ u) ≠ 0 := by
    rw [h1]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Circle.coe_ne_zero u)
  rw [directionZero, dif_neg h0]
  exact Circle.direction_eq_of_eq_mul h0 hρ h1

end SphereSlide

end Manifold3
