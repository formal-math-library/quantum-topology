import Canon.Other.Proofs.Category.Pivotal
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Elementary properties of the traces of a pivotal category

The trace is cyclic and linear.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

open PivotalCategory (pivotalIso)

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C]

/-- The trace is cyclic. -/
lemma catTrace_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    catTrace (f ≫ g) = catTrace (g ≫ f) := by
  unfold catTrace leftQuantumTrace
  calc η_ X Xᘁ ≫ ((f ≫ g) ≫ (pivotalIso X).hom) ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ
      = η_ X Xᘁ ≫ (f ≫ (pivotalIso Y).hom) ▷ Xᘁ ≫ ((gᘁ)ᘁ ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ) := by
        rw [Category.assoc f g, PivotalCategory.pivotalIso_naturality g, ← Category.assoc f,
          comp_whiskerRight]
        simp only [Category.assoc]
    _ = η_ X Xᘁ ≫ ((f ≫ (pivotalIso Y).hom) ▷ Xᘁ ≫ (Yᘁ)ᘁ ◁ gᘁ) ≫ ε_ Yᘁ (Yᘁ)ᘁ := by
        rw [rightAdjointMate_comp_evaluation]
        simp only [Category.assoc]
    _ = (η_ X Xᘁ ≫ X ◁ gᘁ) ≫ (f ≫ (pivotalIso Y).hom) ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ := by
        rw [← whisker_exchange]
        simp only [Category.assoc]
    _ = η_ Y Yᘁ ≫ ((g ≫ f) ≫ (pivotalIso Y).hom) ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ := by
        rw [coevaluation_comp_rightAdjointMate]
        simp only [comp_whiskerRight, Category.assoc]

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

@[simp]
lemma catTrace_zero (X : C) : catTrace (0 : X ⟶ X) = 0 := by
  simp [catTrace, leftQuantumTrace]

@[simp]
lemma catTrace_add {X : C} (f g : X ⟶ X) : catTrace (f + g) = catTrace f + catTrace g := by
  simp [catTrace, leftQuantumTrace]

@[simp]
lemma catTrace_neg {X : C} (f : X ⟶ X) : catTrace (-f) = -catTrace f :=
  eq_neg_of_add_eq_zero_left (by rw [← catTrace_add, neg_add_cancel, catTrace_zero])

lemma catTrace_sub {X : C} (f g : X ⟶ X) : catTrace (f - g) = catTrace f - catTrace g := by
  rw [sub_eq_add_neg, catTrace_add, catTrace_neg, sub_eq_add_neg]

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

@[simp]
lemma catTrace_smul (c : k) {X : C} (f : X ⟶ X) : catTrace (c • f) = c • catTrace f := by
  simp [catTrace, leftQuantumTrace]

end Preadditive

end Canon
