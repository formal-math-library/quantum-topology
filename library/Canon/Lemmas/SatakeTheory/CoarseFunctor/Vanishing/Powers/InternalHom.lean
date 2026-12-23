import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Internal homomorphisms from tensor products

In a closed symmetric monoidal category the internal homomorphisms from two objects commute, and
those from a tensor product are their composite.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.ihomComm`, `SatakeTheory.CoarseFunctor.ihomTensor`.
* `SatakeTheory.CoarseFunctor.isZero_ihom_iff`: when there are no internal homomorphisms.
-/

universe v u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [MonoidalClosed D]

/-- Internal homomorphisms from a tensor product. -/
def ihomTensor (A B : D) : ihom (A ⊗ B) ≅ ihom A ⋙ ihom B :=
  conjugateIsoEquiv (ihom.adjunction (A ⊗ B)) ((ihom.adjunction B).comp (ihom.adjunction A))
    (tensorLeftTensor A B).symm

/-- Internal homomorphisms from two objects commute. -/
def ihomComm [BraidedCategory D] (A B : D) : ihom A ⋙ ihom B ≅ ihom B ⋙ ihom A :=
  (ihomTensor A B).symm ≪≫ conjugateIsoEquiv (ihom.adjunction _) (ihom.adjunction _)
    ((curriedTensor D).mapIso (β_ B A)) ≪≫ ihomTensor B A

/-- There are no internal homomorphisms from `A` to `Y` iff there are no maps with parameters. -/
theorem isZero_ihom_iff [HasZeroMorphisms D] {A Y : D} :
    IsZero ((ihom A).obj Y) ↔ ∀ (Z : D) (f g : A ⊗ Z ⟶ Y), f = g :=
  ⟨fun h _ _ _ => MonoidalClosed.curry_injective (h.eq_of_tgt _ _), fun h =>
    (IsZero.iff_id_eq_zero _).2 (MonoidalClosed.uncurry_injective (h _ _ _))⟩

/-- There are no internal homomorphisms from `A` to `Y` iff there are no maps from `A` to internal
homomorphisms to `Y`. -/
theorem isZero_ihom_iff_ihom [BraidedCategory D] [HasZeroMorphisms D] {A Y : D} :
    IsZero ((ihom A).obj Y) ↔ ∀ (Z : D) (f : A ⟶ (ihom Z).obj Y), f = 0 := by
  refine isZero_ihom_iff.trans (forall_congr' fun Z => ⟨fun h f => ?_, fun h f g => ?_⟩)
  · exact MonoidalClosed.uncurry_injective ((cancel_epi (β_ A Z).hom).1 (h _ _))
  · exact (cancel_epi (β_ Z A).hom).1 (MonoidalClosed.curry_injective ((h _).trans (h _).symm))

end SatakeTheory.CoarseFunctor

end
