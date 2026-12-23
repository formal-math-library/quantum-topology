import Canon.HigherCat.KTuplyMonoidal
import Canon.HigherFusion.Condensation.Completeness
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.EquivalenceCategories
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.TargetInvariance
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Rigid braided categories in which all idempotents split

Whether the idempotents of an (∞,1)-category split does not change under equivalence.

## Main definition

* `Supplements.splitIdempotents`: the rigid braided categories in which all idempotents split.

## Main results

* `HigherFusion.isCondensationComplete_one_iff`
* `Supplements.splitIdempotents_iff`
-/

universe u

open CategoryTheory HigherBord HigherCat HigherFusion

namespace HigherFusion

/-- In dimension one, condensation completeness is invariant under equivalence. -/
theorem isCondensationComplete_one_iff {C C' : NUpleSimplicialSpace.{u} 1} (f : C ⟶ C')
    (hf : ∀ k, IsWeakEquivalence (f.app k)) (hC : ∀ k, SSet.KanComplex (C.obj k))
    (hC' : ∀ k, SSet.KanComplex (C'.obj k)) :
    IsCondensationComplete C ↔ IsCondensationComplete C' := by
  have key (X : NUpleSimplicialSpace.{u} 1) : IsCondensationComplete X ↔
      Function.Surjective (SSet.mapπ₀ (coherentNat.precomp (walkingCondensationMonadι 1) X)) := by
    refine ⟨fun h c => ?_, fun h => ⟨fun _ _ => trivial, fun φ => ?_⟩⟩
    · obtain ⟨φ, rfl⟩ := SSet.π₀.mk_surjective c
      obtain ⟨ψ, hψ⟩ := h.2 φ
      exact ⟨SSet.π₀.mk ψ, (SSet.mapπ₀_mk _ _).trans hψ⟩
    · obtain ⟨c, hc⟩ := h (SSet.π₀.mk φ)
      obtain ⟨ψ, rfl⟩ := SSet.π₀.mk_surjective c
      exact ⟨ψ, (SSet.mapπ₀_mk _ _).symm.trans hc⟩
  have h (F : NUpleSimplicialSpace.{u} 1) :
      Function.Bijective (SSet.mapπ₀ (coherentNat.postcomp F f)) :=
    (FurtherTheorems.TangleHypothesis.isWeakEquivalence_postcomp F f hf hC hC').bijective_mapπ₀
  have e : SSet.mapπ₀ (coherentNat.precomp (walkingCondensationMonadι 1) C') ∘
      SSet.mapπ₀ (coherentNat.postcomp _ f) = SSet.mapπ₀ (coherentNat.postcomp _ f) ∘
        SSet.mapπ₀ (coherentNat.precomp (walkingCondensationMonadι 1) C) := by
    funext c
    obtain ⟨ψ, rfl⟩ := SSet.π₀.mk_surjective c
    rfl
  rw [key, key, ← (h _).surjective.of_comp_iff, e, Function.Surjective.of_comp_iff' (h _)]

end HigherFusion

namespace Supplements

/-- The rigid braided categories in which all idempotents split. -/
def splitIdempotents : ObjectProperty RigidBraided := fun C =>
  IsCondensationComplete (n := 1) ((shiftIndexFunctor 2 1).op ⋙ C.diagram)

/-- They are closed under equivalence. -/
theorem splitIdempotents_iff {C C' : RigidBraided} (f : C ⟶ C') :
    splitIdempotents C ↔ splitIdempotents C' :=
  isCondensationComplete_one_iff (Functor.whiskerLeft _ f.1) (fun _ => f.2 _)
    (fun _ => C.property.1.1.2.1 _) fun _ => C'.property.1.1.2.1 _

end Supplements
