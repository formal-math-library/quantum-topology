import Canon.Lemmas.TensorCat.PivotalCyclic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The left trace of a double braiding in a braided pivotal category

In a braided pivotal category the left trace of the double braiding of two objects depends on
the two objects only up to isomorphism.  No sphericality is needed: the left trace is cyclic.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

namespace PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

/-- The left trace of the double braiding `c_{X,Y} ∘ c_{Y,X}` depends on `X` and `Y` only up to
isomorphism. -/
theorem leftTrace_doubleBraiding_congr {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y') :
    leftTrace ((β_ Y X).hom ≫ (β_ X Y).hom) = leftTrace ((β_ Y' X').hom ≫ (β_ X' Y').hom) := by
  have h : (e' ⊗ᵢ e).inv ≫ ((β_ Y X).hom ≫ (β_ X Y).hom) ≫ (e' ⊗ᵢ e).hom =
      (β_ Y' X').hom ≫ (β_ X' Y').hom := by
    simp
  calc leftTrace ((β_ Y X).hom ≫ (β_ X Y).hom)
      = leftTrace ((((β_ Y X).hom ≫ (β_ X Y).hom) ≫ (e' ⊗ᵢ e).hom) ≫ (e' ⊗ᵢ e).inv) := by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = leftTrace ((e' ⊗ᵢ e).inv ≫ ((β_ Y X).hom ≫ (β_ X Y).hom) ≫ (e' ⊗ᵢ e).hom) :=
        leftTrace_comp_comm _ _
    _ = leftTrace ((β_ Y' X').hom ≫ (β_ X' Y').hom) := by rw [h]

end PivotalCategoryB

end CategoryTheory
