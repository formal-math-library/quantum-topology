import Canon.Other.Proofs.Lemmas.Category.FSIndicator
import Canon.Other.Proofs.Lemmas.Category.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.QuantumTrace.Tensor
import Canon.Other.Proofs.Lemmas.Category.DoubleDual.Tensor

/-!
# Rotation of states in a pivotal category

Rotation `rotateHom` bends the first factor of a state `𝟙_ C ⟶ V ⊗ W` around to the last place.
It is natural in both factors, it is an involution, and rotating a product `A ⊗ B` at once is
rotating `A` and then `B`.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

open PivotalCategory (pivotalIso)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Every state of `V ⊗ W` is the coevaluation of `V` followed by a morphism out of the dual. -/
theorem exists_eq_coevaluation_comp {V W : C} (f : 𝟙_ C ⟶ V ⊗ W) :
    ∃ g : Vᘁ ⟶ W, f = η_ V Vᘁ ≫ V ◁ g := by
  refine ⟨(ρ_ Vᘁ).inv ≫ Vᘁ ◁ f ≫ (α_ Vᘁ V W).inv ≫ ε_ V Vᘁ ▷ W ≫ (λ_ W).hom, ?_⟩
  symm
  calc
    _ = 𝟙 _ ⊗≫ (η_ V Vᘁ ▷ 𝟙_ C ≫ (V ⊗ Vᘁ : C) ◁ f) ⊗≫ V ◁ (ε_ V Vᘁ ▷ W) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ f ⊗≫ (η_ V Vᘁ ▷ V ⊗≫ V ◁ ε_ V Vᘁ) ▷ W ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

variable [PivotalCategory C]

/-- The rotation of a coevaluation is the pivotal coevaluation. -/
theorem rotateHom_coevaluation (V : C) :
    rotateHom (η_ V Vᘁ) = pivotalCoevaluation V := by
  calc
    _ = 𝟙 _ ⊗≫ η_ Vᘁ (Vᘁ)ᘁ ⊗≫ ((Vᘁ : C) ◁ η_ V Vᘁ ⊗≫ ε_ V Vᘁ ▷ (Vᘁ : C)) ▷ (Vᘁ)ᘁ ⊗≫
        Vᘁ ◁ (pivotalIso V).inv := by
      simp only [rotateHom]; monoidal
    _ = _ := by
      rw [coevaluation_evaluation'']; simp only [pivotalCoevaluation]; monoidal

/-- Rotation is natural in the factor that moves. -/
theorem rotateHom_comp_whiskerRight {V V' W : C} (f : 𝟙_ C ⟶ V ⊗ W) (g : V ⟶ V') :
    rotateHom (f ≫ g ▷ W) = rotateHom f ≫ W ◁ g := by
  have hn : (gᘁ)ᘁ ≫ (pivotalIso V').inv = (pivotalIso V).inv ≫ g := by
    rw [Iso.comp_inv_eq, Category.assoc, PivotalCategory.pivotalIso_naturality,
      Iso.inv_hom_id_assoc]
  calc
    _ = 𝟙 _ ⊗≫ η_ V'ᘁ (V'ᘁ)ᘁ ⊗≫ (V'ᘁ : C) ◁ f ▷ (V'ᘁ)ᘁ ⊗≫
        ((V'ᘁ : C) ◁ g ≫ ε_ V' V'ᘁ) ▷ (W ⊗ (V'ᘁ)ᘁ) ⊗≫ W ◁ (pivotalIso V').inv := by
      simp only [rotateHom]; monoidal
    _ = 𝟙 _ ⊗≫ η_ V'ᘁ (V'ᘁ)ᘁ ⊗≫ ((V'ᘁ : C) ◁ f ≫ (gᘁ) ▷ (V ⊗ W)) ▷ (V'ᘁ)ᘁ ⊗≫
        ε_ V Vᘁ ▷ (W ⊗ (V'ᘁ)ᘁ) ⊗≫ W ◁ (pivotalIso V').inv := by
      rw [← rightAdjointMate_comp_evaluation g]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ V'ᘁ (V'ᘁ)ᘁ ≫ gᘁ ▷ (V'ᘁ)ᘁ) ⊗≫ (Vᘁ : C) ◁ f ▷ (V'ᘁ)ᘁ ⊗≫
        ε_ V Vᘁ ▷ (W ⊗ (V'ᘁ)ᘁ) ⊗≫ W ◁ (pivotalIso V').inv := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ Vᘁ (Vᘁ)ᘁ ⊗≫ ((Vᘁ : C) ◁ ((𝟙_ C) ◁ (gᘁ)ᘁ ≫ f ▷ (V'ᘁ)ᘁ)) ⊗≫
        ε_ V Vᘁ ▷ (W ⊗ (V'ᘁ)ᘁ) ⊗≫ W ◁ (pivotalIso V').inv := by
      rw [← coevaluation_comp_rightAdjointMate (gᘁ)]; monoidal
    _ = 𝟙 _ ⊗≫ η_ Vᘁ (Vᘁ)ᘁ ⊗≫ (Vᘁ : C) ◁ f ▷ (Vᘁ)ᘁ ⊗≫
        ((Vᘁ ⊗ V : C) ◁ (W ◁ (gᘁ)ᘁ) ≫ ε_ V Vᘁ ▷ (W ⊗ (V'ᘁ)ᘁ)) ⊗≫
          W ◁ (pivotalIso V').inv := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ Vᘁ (Vᘁ)ᘁ ⊗≫ (Vᘁ : C) ◁ f ▷ (Vᘁ)ᘁ ⊗≫
        ε_ V Vᘁ ▷ (W ⊗ (Vᘁ)ᘁ) ⊗≫ W ◁ ((gᘁ)ᘁ ≫ (pivotalIso V').inv) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [hn]; simp only [rotateHom]; monoidal

/-- The rotation of a pivotal coevaluation is the coevaluation. -/
theorem rotateHom_pivotalCoevaluation (V : C) :
    rotateHom (pivotalCoevaluation V) = η_ V Vᘁ := by
  have hp : (pivotalIso Vᘁ).inv = (pivotalIso V).homᘁ := by
    rw [← Category.comp_id (pivotalIso Vᘁ).inv, Iso.inv_comp_eq, pivotalIso_rightDual,
      ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
  rw [pivotalCoevaluation, rotateHom_comp_whiskerLeft, rotateHom_coevaluation,
    pivotalCoevaluation, hp, coevaluation_comp_rightAdjointMate (pivotalIso V).hom,
    Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]

/-- Rotating both factors of a state gives the state back. -/
theorem rotateHom_rotateHom {V W : C} (f : 𝟙_ C ⟶ V ⊗ W) : rotateHom (rotateHom f) = f := by
  obtain ⟨g, rfl⟩ := exists_eq_coevaluation_comp f
  rw [rotateHom_comp_whiskerLeft, rotateHom_coevaluation, rotateHom_comp_whiskerRight,
    rotateHom_pivotalCoevaluation]

/-- Rotating a product of two factors at once is rotating the first and then the second. -/
theorem rotateHom_tensor {A B W : C} (f : 𝟙_ C ⟶ (A ⊗ B) ⊗ W) :
    rotateHom f =
      rotateHom (rotateHom (f ≫ (α_ A B W).hom) ≫ (α_ B W A).hom) ≫ (α_ W A B).hom := by
  obtain ⟨g', rfl⟩ := exists_eq_coevaluation_comp f
  obtain ⟨g, rfl⟩ : ∃ g, g' = (rightDualTensorIso A B).hom ≫ g :=
    ⟨(rightDualTensorIso A B).inv ≫ g', by simp⟩
  have hL : rotateHom (η_ (A ⊗ B) (A ⊗ B)ᘁ ≫ (A ⊗ B) ◁ (rightDualTensorIso A B).hom) =
      pivotalCoevaluation B ⊗≫ ((Bᘁ : C) ◁ pivotalCoevaluation A) ▷ B ⊗≫ 𝟙 _ := by
    rw [rotateHom_comp_whiskerLeft, rotateHom_coevaluation, pivotalCoevaluation_tensor]
    monoidal
  have hA : @ExactPairing.coevaluation C _ _ (A ⊗ B) (Bᘁ ⊗ Aᘁ) ExactPairing.tensor ≫
      (α_ A B ((Bᘁ : C) ⊗ (Aᘁ : C))).hom =
      η_ A Aᘁ ≫ A ◁ (𝟙 _ ⊗≫ η_ B Bᘁ ▷ (Aᘁ : C) ⊗≫ 𝟙 _) := by
    change (η_ A Aᘁ ⊗≫ (A ◁ η_ B Bᘁ) ▷ (Aᘁ : C) ⊗≫ 𝟙 _) ≫ _ = _
    monoidal
  have hB : (pivotalCoevaluation A ≫ (𝟙 _ ⊗≫ η_ B Bᘁ ▷ (Aᘁ : C) ⊗≫ 𝟙 _) ▷ A) ≫
      (α_ B ((Bᘁ : C) ⊗ (Aᘁ : C)) A).hom =
      η_ B Bᘁ ≫ B ◁ (𝟙 _ ⊗≫ (Bᘁ : C) ◁ pivotalCoevaluation A ⊗≫ 𝟙 _) := by
    calc
      _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ pivotalCoevaluation A ≫ η_ B Bᘁ ▷ ((Aᘁ : C) ⊗ A)) ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, rotateHom_comp_whiskerLeft, hL]
  simp only [Category.assoc, associator_naturality_right]
  rw [← Category.assoc, ← Category.assoc, coevaluation_comp_rightDualTensorIso,
    rotateHom_comp_whiskerLeft, hA, rotateHom_comp_whiskerLeft, rotateHom_coevaluation,
    Category.assoc, associator_naturality_middle, ← Category.assoc, rotateHom_comp_whiskerLeft,
    hB, rotateHom_comp_whiskerLeft, rotateHom_coevaluation]
  monoidal

/-- Rotation is bending around with a pivotal coevaluation and an evaluation. -/
theorem rotateHom_eq_bend {V W : C} (f : 𝟙_ C ⟶ V ⊗ W) :
    rotateHom f = pivotalCoevaluation V ≫
      (Vᘁ : C) ◁ ((λ_ V).inv ≫ f ▷ V ≫ (α_ V W V).hom) ≫
        (α_ (Vᘁ : C) V (W ⊗ V)).inv ≫ ε_ V Vᘁ ▷ (W ⊗ V) ≫ (λ_ (W ⊗ V)).hom := by
  calc
    _ = 𝟙 _ ⊗≫ η_ Vᘁ (Vᘁ)ᘁ ⊗≫ (Vᘁ : C) ◁ f ▷ (Vᘁ)ᘁ ⊗≫
        (ε_ V Vᘁ ▷ (W ⊗ (Vᘁ)ᘁ) ≫ (𝟙_ C) ◁ (W ◁ (pivotalIso V).inv)) ⊗≫ 𝟙 _ := by
      simp only [rotateHom]; monoidal
    _ = 𝟙 _ ⊗≫ η_ Vᘁ (Vᘁ)ᘁ ⊗≫ (Vᘁ : C) ◁ (f ▷ (Vᘁ)ᘁ ≫
        (V ⊗ W) ◁ (pivotalIso V).inv) ⊗≫ ε_ V Vᘁ ▷ (W ⊗ V) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; simp only [pivotalCoevaluation]; monoidal

/-- A dual is also rotated by bending around with a coevaluation and a pivotal evaluation. -/
theorem rotateHom_eq_bend_dual {X W : C} (f : 𝟙_ C ⟶ Xᘁ ⊗ W) :
    rotateHom f = η_ X Xᘁ ≫
      X ◁ ((λ_ (Xᘁ : C)).inv ≫ f ▷ (Xᘁ : C) ≫ (α_ (Xᘁ : C) W (Xᘁ : C)).hom) ≫
        (α_ X (Xᘁ : C) (W ⊗ (Xᘁ : C))).inv ≫ pivotalEvaluation X ▷ (W ⊗ (Xᘁ : C)) ≫
          (λ_ (W ⊗ (Xᘁ : C))).hom := by
  have hp : (pivotalIso Xᘁ).inv = (pivotalIso X).homᘁ := by
    rw [← Category.comp_id (pivotalIso Xᘁ).inv, Iso.inv_comp_eq, pivotalIso_rightDual,
      ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
  rw [rotateHom_eq_bend]
  calc
    _ = (η_ (Xᘁ)ᘁ ((Xᘁ)ᘁ)ᘁ ≫ ((Xᘁ)ᘁ : C) ◁ (pivotalIso X).homᘁ) ⊗≫
        ((Xᘁ)ᘁ : C) ◁ f ▷ (Xᘁ : C) ⊗≫ ε_ Xᘁ (Xᘁ)ᘁ ▷ (W ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      simp only [pivotalCoevaluation, hp]; monoidal
    _ = (η_ X Xᘁ ≫ (pivotalIso X).hom ▷ (Xᘁ : C)) ⊗≫
        ((Xᘁ)ᘁ : C) ◁ f ▷ (Xᘁ : C) ⊗≫ ε_ Xᘁ (Xᘁ)ᘁ ▷ (W ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [coevaluation_comp_rightAdjointMate]
    _ = 𝟙 _ ⊗≫ η_ X Xᘁ ⊗≫ ((pivotalIso X).hom ▷ 𝟙_ C ≫ ((Xᘁ)ᘁ : C) ◁ f) ▷ (Xᘁ : C) ⊗≫
        ε_ Xᘁ (Xᘁ)ᘁ ▷ (W ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [← whisker_exchange]; simp only [pivotalEvaluation]; monoidal

end Canon
