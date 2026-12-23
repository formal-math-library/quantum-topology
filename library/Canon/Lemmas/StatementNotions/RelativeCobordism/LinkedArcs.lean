/-
Arcs linked on either side, in a braided category.
-/
import Canon.Lemmas.FurtherTheory.CylinderValues.ClaspAlgebra

/-!
# Arcs linked on either side

An arc that is born on the right of another arc and linked with it by the double braiding is as well
born on its left.  A circle that encircles some strands from the left encircles them from the right.

## Main definitions and results

* `StatementNotions.linkedArcsRight`: the clasp of an arc with one that is born on its right.
* `StatementNotions.linkedArcsRight_monodromy`: it is a clasp with an arc born on its left.
* `StatementNotions.linkedArcsRight_comp`: a clasp above a clasp.
* `StatementNotions.ringLeft_eq_linkedCircle`: circles on the two sides.
-/

open CategoryTheory MonoidalCategory Pivotal FurtherTheory.CylinderValues

namespace StatementNotions

section Monoidal

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- An arc `η` is born on the right of an arc that ends in `e`, and their inner legs are linked by
`m`. -/
def linkedArcsRight {A A' P P' : C} (η : 𝟙_ C ⟶ A ⊗ A') (m : P' ⊗ A ⟶ P' ⊗ A)
    (e : P ⊗ P' ⟶ 𝟙_ C) : P ⊗ P' ⟶ A ⊗ A' :=
  𝟙 _ ⊗≫ (P ⊗ P') ◁ η ⊗≫ P ◁ m ▷ A' ⊗≫ e ▷ (A ⊗ A') ⊗≫ 𝟙 _

/-- **A clasp above a clasp** is a clasp whose inner legs are linked by a circle. -/
theorem linkedArcsRight_comp {A A' P P' R R' : C} (η : 𝟙_ C ⟶ R ⊗ R') (m₂ : P' ⊗ R ⟶ P' ⊗ R)
    (e : P ⊗ P' ⟶ 𝟙_ C) (η' : 𝟙_ C ⟶ A ⊗ A') (m₁ : R' ⊗ A ⟶ R' ⊗ A) (e' : R ⊗ R' ⟶ 𝟙_ C) :
    linkedArcsRight η m₂ e ≫ linkedArcsRight η' m₁ e' =
      linkedArcsRight η' (circleBetween η m₁ m₂ e') e := by
  unfold linkedArcsRight circleBetween
  calc
    _ = 𝟙 _ ⊗≫ ((𝟙 (P ⊗ P') ⊗≫ (P ⊗ P') ◁ η ⊗≫ P ◁ m₂ ▷ R' ⊗≫ e ▷ (R ⊗ R') ⊗≫
        𝟙 (R ⊗ R')) ▷ 𝟙_ C ≫ (R ⊗ R') ◁ η') ⊗≫ R ◁ m₁ ▷ A' ⊗≫ e' ▷ (A ⊗ A') ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (P ⊗ P') ◁ η' ⊗≫ (P ⊗ P') ◁ η ▷ (A ⊗ A') ⊗≫ P ◁ m₂ ▷ (R' ⊗ A ⊗ A') ⊗≫
        (e ▷ (R ⊗ (R' ⊗ A) ⊗ A') ≫ 𝟙_ C ◁ (R ◁ m₁ ▷ A' ⊗≫ e' ▷ (A ⊗ A') ⊗≫ 𝟙 (A ⊗ A'))) ⊗≫
        𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (P ⊗ P') ◁ η' ⊗≫ (P ⊗ P') ◁ η ▷ (A ⊗ A') ⊗≫
        P ◁ (m₂ ▷ (R' ⊗ A) ≫ (P' ⊗ R) ◁ m₁) ▷ A' ⊗≫ (P ⊗ P') ◁ e' ▷ (A ⊗ A') ⊗≫
        e ▷ (A ⊗ A') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end Monoidal

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- **The side on which an arc is born does not matter** when it is linked with the other arc by the
double braiding. -/
theorem linkedArcsRight_monodromy {A A' P P' : C} (η : 𝟙_ C ⟶ A ⊗ A') (e : P ⊗ P' ⟶ 𝟙_ C) :
    linkedArcsRight η (monodromy P' A) e = linkedArcs η (monodromy A' P) e := by
  have h1 : P' ◁ η ≫ (α_ P' A A').inv ≫ (β_ P' A).hom ▷ A' = (ρ_ P').hom ≫ (λ_ P').inv ≫
      η ▷ P' ≫ (α_ A A' P').hom ≫ A ◁ (β_ P' A').inv ≫ (α_ A P' A').inv := by
    rw [← cancel_mono ((α_ A P' A').hom ≫ A ◁ (β_ P' A').hom)]
    simp only [Category.assoc]
    rw [whiskerLeft_comp_braiding_tensor P' η]
    simp
  have h2 : P ◁ (β_ A P').hom ≫ (α_ P P' A).inv ≫ e ▷ A = (α_ P A P').inv ≫ (β_ A P).inv ▷ P' ≫
      (α_ A P P').hom ≫ A ◁ e ≫ (ρ_ A).hom ≫ (λ_ A).inv := by
    rw [← braiding_tensor_comp_whiskerRight A e]
    simp
  have h3 : η ▷ P ≫ (α_ A A' P).hom ≫ A ◁ (β_ A' P).hom = (λ_ P).hom ≫ (ρ_ P).inv ≫ P ◁ η ≫
      (α_ P A A').inv ≫ (β_ A P).inv ▷ A' ≫ (α_ A P A').hom := by
    rw [← cancel_mono ((α_ A P A').inv ≫ (β_ A P).hom ▷ A')]
    simp only [Category.assoc]
    rw [whiskerRight_comp_braiding_tensor P η]
    simp
  have h4 : (β_ P A').hom ▷ P' ≫ (α_ A' P P').hom ≫ A' ◁ e = (α_ P A' P').hom ≫
      P ◁ (β_ P' A').inv ≫ (α_ P P' A').inv ≫ e ▷ A' ≫ (λ_ A').hom ≫ (ρ_ A').inv := by
    rw [← braiding_tensor_comp_whiskerLeft A' e]
    simp
  unfold linkedArcsRight linkedArcs monodromy
  calc
    _ = 𝟙 _ ⊗≫ P ◁ (P' ◁ η ≫ (α_ P' A A').inv ≫ (β_ P' A).hom ▷ A') ⊗≫
        (P ◁ (β_ A P').hom ≫ (α_ P P' A).inv ≫ e ▷ A) ▷ A' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ η ▷ P' ⊗≫ ((P ⊗ A) ◁ (β_ P' A').inv ≫ (β_ A P).inv ▷ (P' ⊗ A')) ⊗≫
        A ◁ e ▷ A' ⊗≫ 𝟙 _ := by rw [h1, h2]; monoidal
    _ = 𝟙 _ ⊗≫ (η ▷ P ≫ (α_ A A' P).hom ≫ A ◁ (β_ A' P).hom) ▷ P' ⊗≫
        A ◁ ((β_ P A').hom ▷ P' ≫ (α_ A' P P').hom ≫ A' ◁ e) ⊗≫ 𝟙 _ := by
      rw [h3, h4, whisker_exchange]; monoidal
    _ = _ := by monoidal

/-- **The side on which an arc is born does not matter** when it is linked with the other arc by the
inverse double braiding. -/
theorem linkedArcsRight_monodromy_inv {A A' P P' : C} (η : 𝟙_ C ⟶ A ⊗ A') (e : P ⊗ P' ⟶ 𝟙_ C) :
    linkedArcsRight η ((β_ A P').inv ≫ (β_ P' A).inv) e =
      linkedArcs η ((β_ P A').inv ≫ (β_ A' P).inv) e :=
  @linkedArcsRight_monodromy C _ _ (reverseBraiding C) A A' P P' η e

/-- **A circle on the left** of some strands, whose right leg is braided round them, is one on their
right. -/
theorem ringLeft_eq_linkedCircle {W R R' : C} (η : 𝟙_ C ⟶ R ⊗ R') (e : R ⊗ R' ⟶ 𝟙_ C) :
    (λ_ W).inv ≫ η ▷ W ≫ (α_ R R' W).hom ≫ R ◁ monodromy R' W ≫ (α_ R R' W).inv ≫ e ▷ W ≫
      (λ_ W).hom = linkedCircle η ((β_ R W).inv ≫ (β_ W R).inv) e := by
  have h1 : η ▷ W ≫ (α_ R R' W).hom ≫ R ◁ (β_ R' W).hom = (λ_ W).hom ≫ (ρ_ W).inv ≫ W ◁ η ≫
      (α_ W R R').inv ≫ (β_ R W).inv ▷ R' ≫ (α_ R W R').hom := by
    rw [← cancel_mono ((α_ R W R').inv ≫ (β_ R W).hom ▷ R')]
    simp only [Category.assoc]
    rw [whiskerRight_comp_braiding_tensor W η]
    simp
  have h2 : R ◁ (β_ W R').hom ≫ (α_ R R' W).inv ≫ e ▷ W = (α_ R W R').inv ≫ (β_ W R).inv ▷ R' ≫
      (α_ W R R').hom ≫ W ◁ e ≫ (ρ_ W).hom ≫ (λ_ W).inv := by
    rw [← braiding_tensor_comp_whiskerRight W e]
    simp
  unfold monodromy linkedCircle
  calc
    _ = (λ_ W).inv ≫ (η ▷ W ≫ (α_ R R' W).hom ≫ R ◁ (β_ R' W).hom) ≫
        (R ◁ (β_ W R').hom ≫ (α_ R R' W).inv ≫ e ▷ W) ≫ (λ_ W).hom := by simp
    _ = _ := by rw [h1, h2]; simp

end StatementNotions
