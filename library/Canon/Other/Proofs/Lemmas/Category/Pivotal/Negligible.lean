import Canon.Other.Proofs.Lemmas.Category.Pivotal.Trace
import Canon.Other.Proofs.Lemmas.Category.PartialTrace

/-!
# The negligible morphisms form a tensor ideal

In a pivotal category they are stable under composition on both sides, sums and negatives, and
under tensoring on the right. In a spherical category they are also stable under tensoring on
the left.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u w

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategory C]

namespace IsNegligible

variable {W X Y Z : C}

lemma comp_left {f : X ⟶ Y} (h : IsNegligible f) (a : W ⟶ X) : IsNegligible (a ≫ f) := by
  intro g
  rw [← Category.assoc]
  exact h _

lemma comp_right {f : X ⟶ Y} (h : IsNegligible f) (b : Y ⟶ Z) : IsNegligible (f ≫ b) := by
  intro g
  rw [← Category.assoc, catTrace_comp_comm, ← Category.assoc]
  exact h _

lemma whiskerRight {f : X ⟶ Y} (h : IsNegligible f) (Z : C) : IsNegligible (f ▷ Z) := by
  intro g
  rw [catTrace_tensor_eq]
  have e : rightPartialTrace Z (g ≫ f ▷ Z) = rightPartialTrace Z g ≫ f := by
    simpa using rightPartialTrace_naturality (𝟙 Y) g f
  rw [e]
  exact h _

lemma whiskerLeft [IsSpherical C] {f : X ⟶ Y} (h : IsNegligible f) (Z : C) :
    IsNegligible (Z ◁ f) := by
  intro g
  rw [IsSpherical.trace_eq, rightCatTrace_tensor_eq, ← IsSpherical.trace_eq]
  have e : leftPartialTrace Z (g ≫ Z ◁ f) = leftPartialTrace Z g ≫ f := by
    simpa using leftPartialTrace_naturality (𝟙 Y) g f
  rw [e]
  exact h _

variable [MonoidalPreadditive C]

lemma zero : IsNegligible (0 : X ⟶ Y) := fun g => by simp

lemma add {f f' : X ⟶ Y} (h : IsNegligible f) (h' : IsNegligible f') : IsNegligible (f + f') :=
  fun g => by rw [Preadditive.comp_add, catTrace_add, h g, h' g, add_zero]

lemma neg {f : X ⟶ Y} (h : IsNegligible f) : IsNegligible (-f) :=
  fun g => by rw [Preadditive.comp_neg, catTrace_neg, h g, neg_zero]

lemma smul {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C] {f : X ⟶ Y}
    (h : IsNegligible f) (c : k) : IsNegligible (c • f) :=
  fun g => by rw [Linear.comp_smul, catTrace_smul, h g, smul_zero]

end IsNegligible

end Canon
