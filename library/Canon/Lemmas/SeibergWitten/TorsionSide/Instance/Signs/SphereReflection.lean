/-
The reflection of the three-sphere which conjugates the first complex coordinate.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Topology.SphereDegree

/-!
# The reflection of the three-sphere

In `ℂ² = ℝ⁴` the map `(z₁, z₂) ↦ (conj z₁, z₂)` changes the sign of the coordinate `1` alone, so it
restricts to a diffeomorphism of the unit sphere which reverses the standard orientation.

## Main definitions

* `SeibergWitten.TorsionSide.sphereReflection`: the diffeomorphism.

## Main results

* `SeibergWitten.TorsionSide.preserves_neg_sphereReflection`: it carries the standard orientation
  to the opposite one.
* `SeibergWitten.TorsionSide.simplyConnectedSpace_sphereThree`: the sphere is simply connected.
-/

open scoped Manifold ContDiff
open Manifold Metric Module

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The reflection of the three-sphere in the hyperplane `x₁ = 0`. -/
def sphereReflection :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := sphereEquiv (SphereDegree.coordReflection (1 : Fin 4))
  contMDiff_toFun := (contMDiff_sphereEquiv (n := 3) _).of_le le_top
  contMDiff_invFun :=
    (contMDiff_sphereEquiv (n := 3) (SphereDegree.coordReflection (1 : Fin 4)).symm).of_le le_top

/-- The reflection changes the sign of the coordinate `1` alone. -/
theorem coe_sphereReflection (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (i : Fin 4) :
    (sphereReflection x : EuclideanSpace ℝ (Fin 4)) i =
      if i = 1 then -(x : EuclideanSpace ℝ (Fin 4)) i else (x : EuclideanSpace ℝ (Fin 4)) i :=
  SphereDegree.coordReflection_apply 1 i _

/-- The reflection carries the standard orientation of the sphere to the opposite one. -/
theorem preserves_neg_sphereReflection :
    (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) sphereReflection :=
  (reverses_sphereEquiv_iff 3 (SphereDegree.coordReflection (1 : Fin 4))).2 (by
    rw [SphereDegree.det_coordReflection]
    exact neg_one_lt_zero)

/-- The three-sphere is simply connected. -/
theorem simplyConnectedSpace_sphereThree :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)

end SeibergWitten.TorsionSide

end
