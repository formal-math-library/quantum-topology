/-
Moving a strand across two strands by two crossings, in a monoidal category.
-/
import Canon.Lemmas.TensorCat.Unitary

/-!
# Moving a strand across two strands

A strand `d` is moved from the right of two strands `x`, `y` to their left by crossing it
first with `y` and then with `x`, and from their left to their right by crossing it first with
`x` and then with `y`; the associator rebrackets the triple tensor products in between.

* `TensorCat.comp_eq_comp_of_inverses`: an equation `a ≫ f = g ≫ t` is carried to the
  inverses of `a` and `t`.
* `TensorCat.cross_right_comp_cross_left`, `TensorCat.cross_left_comp_cross_right`: a move
  followed by the opposite move with inverse crossings is the identity.
* `TensorCat.dagger_cross_right`, `TensorCat.dagger_cross_left`: in a unitary fusion category
  the adjoint of a move is the opposite move with the adjoint crossings.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

section Moves

variable {C : Type u} [Category.{v} C]

/-- If `a ≫ f = g ≫ t`, with `a'` a left inverse of `a` and `t'` a right inverse of `t`, then
`a' ≫ g = f ≫ t'`. -/
theorem comp_eq_comp_of_inverses {W X Y Z : C} {a : W ⟶ X} {a' : X ⟶ W} {f : X ⟶ Z}
    {g : W ⟶ Y} {t : Y ⟶ Z} {t' : Z ⟶ Y} (h : a ≫ f = g ≫ t) (ha : a' ≫ a = 𝟙 X)
    (ht : t ≫ t' = 𝟙 Y) : a' ≫ g = f ≫ t' := by
  calc a' ≫ g = a' ≫ (g ≫ t) ≫ t' := by rw [Category.assoc, ht, Category.comp_id]
    _ = (a' ≫ a) ≫ f ≫ t' := by rw [← h, Category.assoc, Category.assoc]
    _ = f ≫ t' := by rw [ha, Category.id_comp]

variable [MonoidalCategory C]

/-- Moving a strand `d` from the right to the left of two strands `x`, `y`, by crossings `P`
and `Q` with right inverses `P'` and `Q'`, and back again is the identity. -/
theorem cross_right_comp_cross_left (x y d : C) {P : x ⊗ d ⟶ d ⊗ x} {P' : d ⊗ x ⟶ x ⊗ d}
    {Q : y ⊗ d ⟶ d ⊗ y} {Q' : d ⊗ y ⟶ y ⊗ d} (hP : P ≫ P' = 𝟙 _) (hQ : Q ≫ Q' = 𝟙 _) :
    ((α_ x y d).hom ≫ x ◁ Q ≫ (α_ x d y).inv ≫ P ▷ y ≫ (α_ d x y).hom) ≫
      (α_ d x y).inv ≫ P' ▷ y ≫ (α_ x d y).hom ≫ x ◁ Q' ≫ (α_ x y d).inv = 𝟙 _ := by
  simp only [Category.assoc]
  rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, hP, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hQ,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

/-- Moving a strand `d` from the left to the right of two strands `x`, `y`, by crossings `P`
and `Q` with right inverses `P'` and `Q'`, and back again is the identity. -/
theorem cross_left_comp_cross_right (x y d : C) {P : d ⊗ x ⟶ x ⊗ d} {P' : x ⊗ d ⟶ d ⊗ x}
    {Q : d ⊗ y ⟶ y ⊗ d} {Q' : y ⊗ d ⟶ d ⊗ y} (hP : P ≫ P' = 𝟙 _) (hQ : Q ≫ Q' = 𝟙 _) :
    ((α_ d x y).inv ≫ P ▷ y ≫ (α_ x d y).hom ≫ x ◁ Q ≫ (α_ x y d).inv) ≫
      (α_ x y d).hom ≫ x ◁ Q' ≫ (α_ x d y).inv ≫ P' ▷ y ≫ (α_ d x y).hom = 𝟙 _ := by
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hQ,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, hP, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

end Moves

section Dagger

open DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]

/-- The adjoint of the move of a strand `d` from the right to the left of two strands is the
move from the left to the right by the adjoint crossings. -/
theorem dagger_cross_right (x y d : C) (P : x ⊗ d ⟶ d ⊗ x) (Q : y ⊗ d ⟶ d ⊗ y) :
    dagger ((α_ x y d).hom ≫ x ◁ Q ≫ (α_ x d y).inv ≫ P ▷ y ≫ (α_ d x y).hom) =
      (α_ d x y).inv ≫ dagger P ▷ y ≫ (α_ x d y).hom ≫ x ◁ dagger Q ≫ (α_ x y d).inv := by
  simp only [dagger_comp, IsUnitaryFusion.dagger_associator,
    IsUnitaryFusion.dagger_associator_inv, IsUnitaryFusion.dagger_whiskerLeft,
    IsUnitaryFusion.dagger_whiskerRight, Category.assoc]

/-- The adjoint of the move of a strand `d` from the left to the right of two strands is the
move from the right to the left by the adjoint crossings. -/
theorem dagger_cross_left (x y d : C) (P : d ⊗ x ⟶ x ⊗ d) (Q : d ⊗ y ⟶ y ⊗ d) :
    dagger ((α_ d x y).inv ≫ P ▷ y ≫ (α_ x d y).hom ≫ x ◁ Q ≫ (α_ x y d).inv) =
      (α_ x y d).hom ≫ x ◁ dagger Q ≫ (α_ x d y).inv ≫ dagger P ▷ y ≫ (α_ d x y).hom := by
  simp only [dagger_comp, IsUnitaryFusion.dagger_associator,
    IsUnitaryFusion.dagger_associator_inv, IsUnitaryFusion.dagger_whiskerLeft,
    IsUnitaryFusion.dagger_whiskerRight, Category.assoc]

end Dagger

end TensorCat
