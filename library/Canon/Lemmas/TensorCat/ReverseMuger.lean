/-
The Müger centre for the reversed braiding.
-/
import Canon.TensorCat.Centralizer

/-!
# The Müger centre for the reversed braiding

A braided category with trivial Müger centre has trivial Müger centre for the reversed braiding.
-/

universe w w' v u

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- A braided category with trivial Müger centre has trivial Müger centre for the reversed
braiding. -/
theorem hasTrivialMugerCenter_reverseBraiding {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [BraidedCategory D] [HasZeroMorphisms D] (h : HasTrivialMugerCenter D) :
    letI := reverseBraiding D
    HasTrivialMugerCenter D := fun X hX =>
  h X fun Y hY => by
    have e : ((β_ X Y) ≪≫ (β_ Y X)).inv = 𝟙 (X ⊗ Y) := hX Y hY
    calc ((β_ X Y) ≪≫ (β_ Y X)).hom = ((β_ X Y) ≪≫ (β_ Y X)).hom ≫ ((β_ X Y) ≪≫ (β_ Y X)).inv := by
          rw [e, Category.comp_id]
      _ = _ := Iso.hom_inv_id _

end TensorCat
