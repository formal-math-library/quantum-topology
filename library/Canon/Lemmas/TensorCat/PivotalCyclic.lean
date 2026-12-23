/-
Cyclicity and linearity of the left trace of a pivotal category.
-/
import Canon.TensorCat.Pivotal
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The left trace of a pivotal category is cyclic and linear

For morphisms `f : X ⟶ Y` and `g : Y ⟶ X` of a pivotal category the left traces of `f ≫ g`
and of `g ≫ f` agree (`PivotalCategoryB.leftTrace_comp_comm`); no sphericality is needed.  In a
monoidal preadditive (linear) category the left trace is additive (linear).
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

namespace PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The left trace is cyclic: the traces of `f ≫ g` and of `g ≫ f` agree. -/
theorem leftTrace_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    leftTrace (f ≫ g) = leftTrace (g ≫ f) := by
  have h1 : (pivotalIso X).inv ≫ f =
      rightAdjointMate (rightAdjointMate f) ≫ (pivotalIso Y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact pivotalIso_naturality f
  have h2 := coevaluation_comp_rightAdjointMate (rightAdjointMate f)
  have h3 := rightAdjointMate_comp_evaluation f
  dsimp only [leftTrace]
  calc η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ((pivotalIso X).inv ≫ f ≫ g) ≫ ε_ X (Xᘁ : C)
      = (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ rightAdjointMate (rightAdjointMate f)) ≫
          (Xᘁ : C) ◁ ((pivotalIso Y).inv ≫ g) ≫ ε_ X (Xᘁ : C) := by
        rw [← Category.assoc (pivotalIso X).inv, h1]
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    _ = η_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ (rightAdjointMate f ▷ ((Yᘁ : C)ᘁ : C) ≫
          (Xᘁ : C) ◁ ((pivotalIso Y).inv ≫ g)) ≫ ε_ X (Xᘁ : C) := by
        rw [h2]
        simp only [Category.assoc]
    _ = η_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ (Yᘁ : C) ◁ ((pivotalIso Y).inv ≫ g) ≫
          rightAdjointMate f ▷ X ≫ ε_ X (Xᘁ : C) := by
        rw [← whisker_exchange]
        simp only [Category.assoc]
    _ = η_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ (Yᘁ : C) ◁ ((pivotalIso Y).inv ≫ g ≫ f) ≫
          ε_ Y (Yᘁ : C) := by
        rw [h3]
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- The left trace is additive. -/
theorem leftTrace_add {X : C} (f g : X ⟶ X) : leftTrace (f + g) = leftTrace f + leftTrace g := by
  simp [leftTrace]

/-- The left trace of the zero morphism is zero. -/
theorem leftTrace_zero (X : C) : leftTrace (0 : X ⟶ X) = 0 := by
  simp [leftTrace]

/-- The left trace is linear. -/
theorem leftTrace_smul {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C] {X : C}
    (a : k) (f : X ⟶ X) : leftTrace (a • f) = a • leftTrace f := by
  simp [leftTrace]

/-- The right trace is additive. -/
theorem rightTrace_add {X : C} (f g : X ⟶ X) :
    rightTrace (f + g) = rightTrace f + rightTrace g := by
  simp [rightTrace]

/-- The right trace of the zero morphism is zero. -/
theorem rightTrace_zero (X : C) : rightTrace (0 : X ⟶ X) = 0 := by
  simp [rightTrace]

/-- The right trace is linear. -/
theorem rightTrace_smul {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C] {X : C}
    (a : k) (f : X ⟶ X) : rightTrace (a • f) = a • rightTrace f := by
  simp [rightTrace]

end Preadditive

end PivotalCategoryB

end CategoryTheory
