import Canon.Lemmas.TensorCat.Unitary
import Canon.Published3.TensorCat.MonoidalStarCategory

/-!
# Daggers of whiskered morphisms

In a monoidal ∗-category the dagger commutes with tensoring by an object on either side, and the
inverses of the associator and of the unitors have them as daggers.
-/

universe v u

namespace Published3.IsMonoidalStarCategory

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsMonoidalStarCategory C]

theorem dagger_whiskerLeft (X : C) {Y Z : C} (f : Y ⟶ Z) : dagger (X ◁ f) = X ◁ dagger f := by
  rw [← id_tensorHom, dagger_tensorHom, dagger_id, id_tensorHom]

theorem dagger_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) : dagger (f ▷ Z) = dagger f ▷ Z := by
  rw [← tensorHom_id, dagger_tensorHom, dagger_id, tensorHom_id]

theorem dagger_associator_inv (X Y Z : C) : dagger (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← dagger_associator, dagger_dagger]

theorem dagger_leftUnitor_inv (X : C) : dagger (λ_ X).inv = (λ_ X).hom := by
  rw [← dagger_leftUnitor, dagger_dagger]

theorem dagger_rightUnitor_inv (X : C) : dagger (ρ_ X).inv = (ρ_ X).hom := by
  rw [← dagger_rightUnitor, dagger_dagger]

end Published3.IsMonoidalStarCategory
