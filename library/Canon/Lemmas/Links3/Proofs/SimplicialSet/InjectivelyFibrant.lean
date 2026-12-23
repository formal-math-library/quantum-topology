import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace
import Canon.Published3.SimplicialSet.InjectivelyFibrant

/-!
# Injectively fibrant diagrams

The proofs test weak equivalences of simplicial sets on the components of the simplicial sets of
maps to Kan complexes, the official definition on the homotopy classes of these maps.  The
injectively fibrant diagrams are the same.

## Main results

* `Published3.Links.InjectivelyFibrant.isInjectivelyFibrant_iff`
-/

universe u

open CategoryTheory

namespace Published3.Links.InjectivelyFibrant

/-- **Injectively fibrant diagrams** of simplicial sets are the same in both versions. -/
theorem isInjectivelyFibrant_iff {J : Type} [SmallCategory J] (Z : J ⥤ SSet.{u}) :
    Canon.IsInjectivelyFibrant Z ↔ IsInjectivelyFibrant Z := by
  have h {A B : J ⥤ SSet.{u}} (i : A ⟶ B) : Canon.IsLevelwiseWeakEquivalence i ↔
      ∀ j, HigherCat.IsWeakEquivalence (i.app j) :=
    forall_congr' fun j => HigherCat.Bridge.isWeakEquivalence_iff (i.app j)
  exact ⟨fun hZ _ _ i hi hw => hZ i hi ((h i).2 hw), fun hZ _ _ i hi hw => hZ i ((h i).1 hw)⟩

end Published3.Links.InjectivelyFibrant
