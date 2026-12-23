import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalOverBase
import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Ulift

/-!
# Finality over a base of small simplicial sets in a larger universe

A map over a small quasicategory which is final by its base changes factors as a right anodyne map
followed by a map with a right anodyne section, and both stay right anodyne in a larger universe.
So it is final there too.

## Main results

* `SSet.IsColimitCylinder.precomp_iff_over_ulift`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace SSet

variable {S K E : SSet.{0}}

/-- Over a small quasicategory `S`, restriction along `v : E ⟶ K` preserves and reflects colimit
cylinders in any universe if the base changes of `v` along the slices under vertices of `S` are
weak equivalences. -/
theorem IsColimitCylinder.precomp_iff_over_ulift [Quasicategory S] {p : K ⟶ S}
    (hp : IsRightFibration_o p) (v : E ⟶ K) (hv : ∀ s : (Δ[0] : SSet.{0}) ⟶ S,
      Canon.IsWeakEquivalence (baseChange.map (coconeSpace_o.apex s) (π := v ≫ p) v rfl))
    {X : SSet.{u}} [Quasicategory X] {k : uliftFunctor.{u, 0}.obj K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hk : ι₁ ≫ k = const z) :
    IsColimitCylinder (uliftFunctor.{u, 0}.map v ▷ Δ[1] ≫ k) z ↔ IsColimitCylinder k z := by
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := exists_finalFactorisation_over hp v hv
  let U := uliftFunctor.{u, 0}
  have hi' := rightAnodyne_uliftFunctor_map.{u} hi
  have ht' := rightAnodyne_uliftFunctor_map.{u} ht
  have : Mono (U.map i) := rightAnodyne_le_monomorphisms _ hi'
  have : Mono (U.map t) := rightAnodyne_le_monomorphisms _ ht'
  have hkq : ι₁ ≫ U.map q ▷ Δ[1] ≫ k = const z := by rw [ι₁_comp_assoc, hk, comp_const]
  rw [← hiq, U.map_comp, comp_whiskerRight_assoc,
    IsColimitCylinder.precomp_iff_rightAnodyne hkq (U.map i) hi',
    ← IsColimitCylinder.precomp_iff_rightAnodyne hkq (U.map t) ht', ← comp_whiskerRight_assoc,
    ← U.map_comp, htq, U.map_id, id_whiskerRight, Category.id_comp]

end SSet
