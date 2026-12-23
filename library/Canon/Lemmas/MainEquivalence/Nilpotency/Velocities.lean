import Canon.Lemmas.MainEquivalence.Nilpotency.Codirection
import Canon.Lemmas.MainEquivalence.Nilpotency.Residue

/-!
# Velocities of products and of arcs

## Main results

* `HopfAlgebra.velocity_mul`: the velocity of a product.
* `HopfAlgebra.velocity_toLoopGroup`: the velocity of an arc has no poles.
-/

noncomputable section

universe u

open AlgebraicGeometry TrivSqZeroExt
open scoped LaurentSeries PowerSeries

namespace HopfAlgebra

section

variable {k H R S : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S]

/-- **The velocity of a product.** -/
theorem velocity_mul (D : Derivation k R R) (a b : Points k H R) :
    velocity D (a * b) = velocity D a + tangentAdjoint a (velocity D b) := by
  refine tangentPoint_injective ?_
  rw [tangentPoint_add, tangentPoint_tangentAdjoint, tangentPoint_velocity, tangentPoint_velocity,
    tangentPoint_velocity, map_mul, map_mul]
  group

/-- Velocities are natural. -/
theorem velocity_pointsMap {φ : R →ₐ[k] S} {D : Derivation k R R} {D' : Derivation k S S}
    (h : ∀ f, D' (φ f) = φ (D f)) (g : Points k H R) :
    velocity D' (pointsMap k H φ g) = tangentBaseChange φ (velocity D g) := by
  have h₁ : (flowAlgHom D').comp φ = (dualNumberMap φ).comp (flowAlgHom D) := AlgHom.ext fun f =>
    TrivSqZeroExt.ext (by simp [dualNumberMap_apply]) (by simp [dualNumberMap_apply, h])
  have h₂ : (inlAlgHom k S).comp φ = (dualNumberMap φ).comp (inlAlgHom k R) :=
    AlgHom.ext fun f => TrivSqZeroExt.ext (by simp [dualNumberMap_apply])
      (by simp [dualNumberMap_apply])
  refine tangentPoint_injective ?_
  rw [tangentPoint_tangentBaseChange, tangentPoint_velocity, tangentPoint_velocity, map_mul, map_inv,
    pointsMap_pointsMap, pointsMap_pointsMap, pointsMap_pointsMap, pointsMap_pointsMap, h₁, h₂]

end

/-- **The velocity of an arc has no poles.** -/
theorem velocity_toLoopGroup {k H K : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Field K]
    [Algebra k K] (c : ArcGroup k H K) :
    velocity (LaurentSeries.derivationT k K) (ArcGroup.toLoopGroup k H K c) =
      integral (velocity (PowerSeries.derivationT k K) c) :=
  velocity_pointsMap (fun f => LaurentSeries.derivationT_coe f) c

end HopfAlgebra

end
