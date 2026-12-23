import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.DiscardedObjects
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.LastCompletion
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.OneObject
import Canon.Lemmas.Supplements.MoritaObjects.StrictMonoid
import Canon.Lemmas.Links2.Proofs.HigherCat.IteratedMonoid

/-!
# The endomorphisms of the unit of a braided category

## Main definitions

* `Supplements.endomorphismMonoid`: the strict monoid of the endomorphisms of the unit of a
  braided category with one object.
* `Supplements.endomorphismMonoidι`: its map to the category.

## Main result

* `Supplements.isLastCompletion_endomorphismMonoidι`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Supplements

/-- The rows of a braided category in the last direction are complete Segal spaces. -/
theorem isCompleteSegalSpace_splitThird_comp {Y : NUpleSimplicialSpace.{u} 3}
    (hY : IsKMonoidal 2 0 Y) (κ : Fin 2 → SimplexCategory) :
    IsCompleteSegalSpace (splitThird.obj Y ⋙ (evaluation _ _).obj (op κ)) := by
  have h := hY.1.2.2.1 (Fin.last 2) le_rfl (appendEntry.obj (⦋0⦌, κ))
  rw [zeroAfter_last] at h
  have h' := (h.of_iso (Functor.isoWhiskerLeft (sliceFunctor (Fin.last 2) _).op
    (splitJoinThird.symm.app Y))).of_iso (sliceLastIso _ _)
  rwa [initFunctor_obj_appendEntry] at h'

/-- The strict monoid of the endomorphisms of the unit object. -/
noncomputable def endomorphismMonoid : hasOneObject.FullSubcategory ⥤ StrictMonoid 3 :=
  EquivalenceCategory.lift (hasOneObject.ι ⋙ EquivalenceCategory.forget _ ⋙ discardObjects)
    (fun C => Published2.Links.HigherCat.isHybrid_and_isJConnected_of_isIteratedMonoid
      (isIteratedMonoid_discardObjects C.obj.property.1))
    fun {C C'} f k => isWeakEquivalence_discardObjects_map _ (fun _ => C.obj.property.1.1.2.1 _)
      (fun _ => C'.obj.property.1.1.2.1 _) f.hom.2 k

/-- The strict monoid maps to the category. -/
noncomputable def endomorphismMonoidι :
    endomorphismMonoid ⋙ EquivalenceCategory.forget _ ⟶
      hasOneObject.ι ⋙ EquivalenceCategory.forget _ :=
  Functor.whiskerLeft (hasOneObject.ι ⋙ EquivalenceCategory.forget _) discardObjectsι

/-- **A braided category with one object is the completion of the endomorphisms of its unit.** -/
theorem isLastCompletion_endomorphismMonoidι (C : hasOneObject.FullSubcategory) :
    IsLastCompletion (endomorphismMonoidι.app C) := by
  have hY := C.obj.property.1
  have kY : ∀ k, SSet.KanComplex (C.obj.diagram.obj k) := fun k => hY.1.2.1 k.unop
  exact isLastCompletion_iff.2 fun κ => isCompletion_ofSimplicial_map
    (isSegalSpace_splitThird_comp (isNUpleSegal_discardObjects kY hY.1.1.1) κ)
    (isCompleteSegalSpace_splitThird_comp hY κ) (isFullyFaithful_discardObjectsι kY _)
    (surjective_mapπ₀_discardObjectsι C.property hY κ)

end Supplements
