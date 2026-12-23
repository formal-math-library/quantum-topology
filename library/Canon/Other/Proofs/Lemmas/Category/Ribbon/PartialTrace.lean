import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Lemmas.Category.PartialTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LeftDuality
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Partial traces in ribbon categories

The pivotal evaluation and coevaluation in terms of the twist and the braiding, the left partial
trace as a right one, and the partial trace of a braiding.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

open RibbonCategory (twist twist_naturality twist_tensor twist_rightDual twist_tensorUnit)

/-- The pivotal isomorphism of a ribbon category. -/
lemma pivotalIso_eq (W : C) :
    PivotalCategory.pivotalIso W = twist W ≪≫ asIso (drinfeldMorphism W) := rfl

/-- The pivotal evaluation of a ribbon category: twist, cross, evaluate. -/
lemma pivotalEvaluation_eq (W : C) :
    pivotalEvaluation W = (twist W).hom ▷ Wᘁ ≫ (β_ W Wᘁ).hom ≫ ε_ W Wᘁ := by
  rw [← drinfeldMorphism_whiskerRight_comp_evaluation]
  simp [pivotalEvaluation, pivotalIso_eq]

/-- The pivotal coevaluation of a ribbon category: create, uncross, untwist. -/
lemma pivotalCoevaluation_eq (W : C) :
    pivotalCoevaluation W = η_ W Wᘁ ≫ (β_ Wᘁ W).inv ≫ Wᘁ ◁ (twist W).inv := by
  let p := BraidedCategory.exactPairing_swap W Wᘁ
  have h := @coevaluation_comp_rightAdjointMate C _ _ Wᘁ Wᘁ ⟨W⟩ ⟨(Wᘁ)ᘁ⟩ (𝟙 Wᘁ)
  simp only [id_whiskerRight, Category.comp_id] at h
  have hsymm : η_ Wᘁ (Wᘁ)ᘁ ≫ Wᘁ ◁ inv (drinfeldMorphism W) = η_ W Wᘁ ≫ (β_ Wᘁ W).inv := by
    have hu : inv (drinfeldMorphism W) =
        (rightDualIso (BraidedCategory.exactPairing_swap W Wᘁ)
          (HasRightDual.exact : ExactPairing Wᘁ (Wᘁ)ᘁ)).inv := by
      apply IsIso.inv_eq_of_hom_inv_id
      rw [drinfeldMorphism_eq, Iso.hom_inv_id]
    rw [hu]
    exact h
  calc
    pivotalCoevaluation W
      = (η_ Wᘁ (Wᘁ)ᘁ ≫ Wᘁ ◁ inv (drinfeldMorphism W)) ≫ Wᘁ ◁ (twist W).inv := by
        simp [pivotalCoevaluation, pivotalIso_eq]
    _ = _ := by rw [hsymm, Category.assoc]

/-- The pivotal evaluation is the evaluation of the opposite orientation. -/
lemma pivotalEvaluation_eq_leftEvaluation (W : C) :
    pivotalEvaluation W = RibbonCategory.leftEvaluation W :=
  pivotalEvaluation_eq W

/-- The pivotal coevaluation is the coevaluation of the opposite orientation. -/
lemma pivotalCoevaluation_eq_leftCoevaluation (W : C) :
    pivotalCoevaluation W = RibbonCategory.leftCoevaluation W := by
  rw [pivotalCoevaluation_eq, RibbonCategory.leftCoevaluation_eq]

/-- The evaluation after an uncrossing differs from the pivotal evaluation by a twist. -/
lemma braiding_inv_comp_evaluation (W : C) :
    (β_ Wᘁ W).inv ≫ ε_ W Wᘁ = (twist W).hom ▷ Wᘁ ≫ pivotalEvaluation W := by
  rw [Iso.inv_comp_eq, pivotalEvaluation_eq]
  calc
    ε_ W Wᘁ = (twist (Wᘁ ⊗ W)).hom ≫ ε_ W Wᘁ := by
      rw [← twist_naturality, twist_tensorUnit]; simp
    _ = (β_ Wᘁ W).hom ≫ (β_ W Wᘁ).hom ≫
        (Wᘁ ◁ (twist W).hom ≫ (twist W).homᘁ ▷ W ≫ ε_ W Wᘁ) := by
      rw [twist_tensor, twist_rightDual, tensorHom_def']
      simp only [Category.assoc]
    _ = _ := by
      simp only [rightAdjointMate_comp_evaluation, BraidedCategory.braiding_naturality_left_assoc]

/-- Closing on the left is closing on the right after conjugating by the braiding. -/
lemma leftPartialTrace_eq_rightPartialTrace {A B : C} (V : C) (f : V ⊗ A ⟶ V ⊗ B) :
    leftPartialTrace V f = rightPartialTrace V ((β_ V A).inv ≫ f ≫ (β_ V B).hom) := by
  set h : V ⊗ A ⟶ V ⊗ B := (twist V).inv ▷ A ≫ f with hh
  have head : η_ V Vᘁ ▷ A ⊗≫ V ◁ (β_ Vᘁ A).hom ⊗≫ 𝟙 ((V ⊗ A) ⊗ Vᘁ) =
      𝟙 _ ⊗≫ A ◁ η_ V Vᘁ ⊗≫ (β_ V A).inv ▷ Vᘁ := by
    have n := BraidedCategory.braiding_naturality_left (η_ V Vᘁ) A
    rw [BraidedCategory.braiding_tensor_left_hom] at n
    calc
      _ = 𝟙 _ ⊗≫ η_ V Vᘁ ▷ A ⊗≫ V ◁ (β_ Vᘁ A).hom ⊗≫
            ((β_ V A).hom ≫ (β_ V A).inv) ▷ Vᘁ ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; monoidal
      _ = 𝟙 _ ⊗≫ ((β_ (𝟙_ C) A).hom ≫ A ◁ η_ V Vᘁ) ⊗≫ (β_ V A).inv ▷ Vᘁ ⊗≫ 𝟙 _ := by
        rw [← n]; monoidal
      _ = _ := by
        rw [braiding_tensorUnit_left]; monoidal
  have tail : V ◁ (β_ Vᘁ B).inv ⊗≫ ((β_ Vᘁ V).inv ≫ ε_ V Vᘁ) ▷ B =
      𝟙 _ ⊗≫ (β_ V B).hom ▷ Vᘁ ⊗≫ B ◁ ((β_ Vᘁ V).inv ≫ ε_ V Vᘁ) ⊗≫ 𝟙 _ := by
    have n := BraidedCategory.braiding_naturality_left ((β_ Vᘁ V).inv ≫ ε_ V Vᘁ) B
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at n
    calc
      _ = 𝟙 _ ⊗≫ V ◁ (β_ Vᘁ B).inv ⊗≫
            (((β_ Vᘁ V).inv ≫ ε_ V Vᘁ) ▷ B ≫ ((λ_ B).hom ≫ (ρ_ B).inv)) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (V ◁ ((β_ Vᘁ B).inv ≫ (β_ Vᘁ B).hom)) ⊗≫ (β_ V B).hom ▷ Vᘁ ⊗≫
            B ◁ ((β_ Vᘁ V).inv ≫ ε_ V Vᘁ) ⊗≫ 𝟙 _ := by
        rw [n]; monoidal
      _ = _ := by
        rw [Iso.inv_hom_id]; monoidal
  calc
    leftPartialTrace V f
      = 𝟙 _ ⊗≫ η_ V Vᘁ ▷ A ⊗≫ (β_ Vᘁ V).inv ▷ A ⊗≫ Vᘁ ◁ h ⊗≫ ε_ V Vᘁ ▷ B ⊗≫ 𝟙 _ := by
        rw [leftPartialTrace_eq, pivotalCoevaluation_eq, hh]; monoidal
    _ = 𝟙 _ ⊗≫ η_ V Vᘁ ▷ A ⊗≫ (β_ Vᘁ V).inv ▷ A ⊗≫
          ((β_ Vᘁ (V ⊗ A)).hom ≫ h ▷ Vᘁ ≫ (β_ Vᘁ (V ⊗ B)).inv) ⊗≫ ε_ V Vᘁ ▷ B ⊗≫ 𝟙 _ := by
        rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
    _ = 𝟙 _ ⊗≫ η_ V Vᘁ ▷ A ⊗≫ ((β_ Vᘁ V).inv ≫ (β_ Vᘁ V).hom) ▷ A ⊗≫ V ◁ (β_ Vᘁ A).hom ⊗≫
          h ▷ Vᘁ ⊗≫ (V ◁ (β_ Vᘁ B).inv ⊗≫ ((β_ Vᘁ V).inv ≫ ε_ V Vᘁ) ▷ B) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_inv]
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ V Vᘁ ▷ A ⊗≫ V ◁ (β_ Vᘁ A).hom ⊗≫ 𝟙 ((V ⊗ A) ⊗ Vᘁ)) ⊗≫
          h ▷ Vᘁ ⊗≫ (V ◁ (β_ Vᘁ B).inv ⊗≫ ((β_ Vᘁ V).inv ≫ ε_ V Vᘁ) ▷ B) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; monoidal
    _ = rightPartialTrace V (((β_ V A).inv ≫ h ≫ (β_ V B).hom) ≫ B ◁ (twist V).hom) := by
        rw [head, tail, braiding_inv_comp_evaluation, rightPartialTrace_eq]; monoidal
    _ = rightPartialTrace V ((β_ V A).inv ≫ f ≫ (β_ V B).hom) := by
        rw [rightPartialTrace_slide]
        congr 1
        rw [hh]
        simp only [Category.assoc]
        rw [BraidedCategory.braiding_inv_naturality_right_assoc, ← comp_whiskerRight_assoc,
          Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- Closing up a crossing gives the twist. -/
lemma rightPartialTrace_braiding (V : C) :
    rightPartialTrace V (β_ V V).hom = (twist V).hom := by
  have n := BraidedCategory.braiding_naturality_right V (η_ V Vᘁ)
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at n
  calc
    rightPartialTrace V (β_ V V).hom
      = 𝟙 _ ⊗≫ V ◁ η_ V Vᘁ ⊗≫ ((β_ V V).hom ≫ V ◁ (twist V).hom) ▷ Vᘁ ⊗≫
          V ◁ ((β_ V Vᘁ).hom ≫ ε_ V Vᘁ) ⊗≫ 𝟙 _ := by
        rw [rightPartialTrace_eq, pivotalEvaluation_eq]; monoidal
    _ = 𝟙 _ ⊗≫ (V ◁ η_ V Vᘁ ≫ (twist V).hom ▷ (V ⊗ Vᘁ)) ⊗≫ (β_ V V).hom ▷ Vᘁ ⊗≫
          V ◁ (β_ V Vᘁ).hom ⊗≫ V ◁ ε_ V Vᘁ ⊗≫ 𝟙 _ := by
        rw [← BraidedCategory.braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ (twist V).hom ▷ 𝟙_ C ⊗≫ (V ◁ η_ V Vᘁ ⊗≫ (β_ V V).hom ▷ Vᘁ ⊗≫
          V ◁ (β_ V Vᘁ).hom) ⊗≫ V ◁ ε_ V Vᘁ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (twist V).hom ▷ 𝟙_ C ⊗≫ (η_ V Vᘁ ▷ V ⊗≫ V ◁ ε_ V Vᘁ) ⊗≫ 𝟙 _ := by
        have n' : V ◁ η_ V Vᘁ ⊗≫ (β_ V V).hom ▷ Vᘁ ⊗≫ V ◁ (β_ V Vᘁ).hom =
            𝟙 _ ⊗≫ η_ V Vᘁ ▷ V ⊗≫ 𝟙 _ := by
          calc
            _ = 𝟙 _ ⊗≫ (V ◁ η_ V Vᘁ ≫ (α_ V V Vᘁ).inv ≫ (β_ V V).hom ▷ Vᘁ ≫
                  (α_ V V Vᘁ).hom ≫ V ◁ (β_ V Vᘁ).hom ≫ (α_ V Vᘁ V).inv) ⊗≫ 𝟙 _ := by
              monoidal
            _ = _ := by rw [n]; monoidal
        rw [n']; monoidal
    _ = (twist V).hom := by
        rw [evaluation_coevaluation'']; monoidal

end Canon
