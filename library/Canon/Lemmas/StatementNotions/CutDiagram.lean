/-
Gluing factors of tensor products.
-/
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# Gluing adjacent factors of tensor products

Identities in a monoidal category for maps that glue adjacent factors of a tensor product.
-/

open CategoryTheory MonoidalCategory

namespace PLBlob.CutDiagram

universe v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

variable {X Y Z W U XY YZ R R' : V}

/-- Gluing the first two of three factors next to a further one. -/
theorem glue_whiskerRight (c : X ⊗ Y ⟶ XY) (c' : XY ⊗ Z ⟶ W) (d : Y ⊗ Z ⟶ YZ) (d' : X ⊗ YZ ⟶ W)
    (h : c ▷ Z ≫ c' = (α_ X Y Z).hom ≫ X ◁ d ≫ d') :
    (α_ X Y (Z ⊗ R)).hom ≫ X ◁ ((α_ Y Z R).inv ≫ d ▷ R) ≫ (α_ X YZ R).inv ≫ d' ▷ R =
      c ▷ (Z ⊗ R) ≫ (α_ XY Z R).inv ≫ c' ▷ R := by
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, h]
  monoidal

/-- Gluing two factors commutes with maps of a further one. -/
theorem glue_naturality (c : X ⊗ Y ⟶ Z) (f : R ⟶ R') :
    ((α_ X Y R).inv ≫ c ▷ R) ≫ Z ◁ f = X ◁ Y ◁ f ≫ (α_ X Y R').inv ≫ c ▷ R' := by
  rw [associator_inv_naturality_right_assoc, Category.assoc, whisker_exchange]

/-- Gluing two factors, then the result to the next one. -/
theorem glue_glue (c : X ⊗ Y ⟶ Z) (f : R ⟶ R') (e : Z ⊗ R' ⟶ W) (d : Y ⊗ R' ⟶ U)
    (d' : X ⊗ U ⟶ W) (h : (α_ X Y R').hom ≫ X ◁ d ≫ d' = c ▷ R' ≫ e) :
    ((α_ X Y R).inv ≫ c ▷ R) ≫ Z ◁ f ≫ e = X ◁ (Y ◁ f ≫ d) ≫ d' := by
  rw [← Category.assoc, glue_naturality, Category.assoc, Category.assoc, ← h,
    Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp_assoc]

/-- Gluing the first piece to the second, and a map of the remaining ones. -/
theorem first_naturality (a : X ⊗ Y ⟶ Z) (f : U ⟶ Y ⊗ R) (g : R ⟶ R') :
    (X ◁ f ≫ (α_ X Y R).inv ≫ a ▷ R) ≫ Z ◁ g = X ◁ (f ≫ Y ◁ g) ≫ (α_ X Y R').inv ≫ a ▷ R' := by
  rw [Category.assoc, glue_naturality, MonoidalCategory.whiskerLeft_comp_assoc]

/-- Gluing the first piece to the second and the result to the third. -/
theorem first_first (a : X ⊗ Y ⟶ XY) (a' : XY ⊗ Z ⟶ W) (c : Y ⊗ Z ⟶ YZ) (a'' : X ⊗ YZ ⟶ W)
    (h : a ▷ Z ≫ a' = (α_ X Y Z).hom ≫ X ◁ c ≫ a'') (f : U ⟶ Y ⊗ R) (g : R ⟶ Z ⊗ R') :
    (X ◁ f ≫ (α_ X Y R).inv ≫ a ▷ R) ≫ XY ◁ g ≫ (α_ XY Z R').inv ≫ a' ▷ R' =
      X ◁ (f ≫ Y ◁ g ≫ (α_ Y Z R').inv ≫ c ▷ R') ≫ (α_ X YZ R').inv ≫ a'' ▷ R' := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc a g, associator_inv_naturality_left_assoc, ← comp_whiskerRight, h]
  monoidal

end PLBlob.CutDiagram
