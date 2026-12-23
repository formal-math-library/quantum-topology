import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Tensor products with one object and functors

## Main results

* `CategoryTheory.tensorLeftCompIso`: a monoidal functor that takes the object to the unit.
* `CategoryTheory.Functor.exists_iso_of_square`: isomorphisms with the values of a functor, read
  after a fully faithful one.
* `CategoryTheory.Functor.shiftSquareIso`: shifts of functors.
-/

namespace CategoryTheory

open MonoidalCategory

variable {C D : Type*} [Category* C] [Category* D]

/-- A monoidal functor that takes an object to the unit does not change under tensor products with
it. -/
def tensorLeftCompIso [MonoidalCategory C] [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {L : C}
    (i : 𝟙_ D ≅ F.obj L) : tensorLeft L ⋙ F ≅ F :=
  (Functor.Monoidal.commTensorLeft F L).symm ≪≫
    Functor.isoWhiskerLeft F ((tensoringLeft D).mapIso i.symm ≪≫ leftUnitorNatIso D)

/-- **An isomorphism with a value of a functor**, read after a fully faithful functor, and the
endomorphisms that it identifies. -/
theorem Functor.exists_iso_of_square {S : C ⥤ D} [S.Full] [S.Faithful] {T : C ⥤ C} {L : D ⥤ D}
    (t : T ⋙ S ≅ S ⋙ L) {X Y : C} (e : S.obj Y ≅ L.obj (S.obj X)) :
    ∃ i : Y ≅ T.obj X, ∀ (g : Y ⟶ Y) (f : X ⟶ X), S.map g ≫ e.hom = e.hom ≫ L.map (S.map f) →
      g ≫ i.hom = i.hom ≫ T.map f := by
  refine ⟨S.preimageIso (e ≪≫ (t.app X).symm), fun g f h => S.map_injective ?_⟩
  have := t.inv.naturality f
  dsimp at this
  simp [reassoc_of% h, this]

/-- **Squares for a shift of a functor** that commutes with shifts. -/
def Functor.shiftSquareIso {A : Type*} [AddMonoid A] [HasShift C A] {T L : C ⥤ C} [L.CommShift A]
    {i : A} (θ : T ≅ shiftFunctor C i ⋙ L) {M : C ⥤ D} {Q : D ⥤ D} (τ : L ⋙ M ≅ M ⋙ Q) (j : A) :
    T ⋙ shiftFunctor C j ⋙ M ≅ (shiftFunctor C (i + j) ⋙ M) ⋙ Q :=
  isoWhiskerRight θ _ ≪≫ isoWhiskerLeft (shiftFunctor C i)
      (isoWhiskerRight (L.commShiftIso j).symm M ≪≫ isoWhiskerLeft (shiftFunctor C j) τ) ≪≫
    isoWhiskerRight (shiftFunctorAdd C i j).symm (M ⋙ Q)

end CategoryTheory
