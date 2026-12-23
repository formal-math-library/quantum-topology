/-
Matched pairings.
-/
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.TensorCat.PivotalRotation
import Canon.StringNet.Loop

/-!
# Matched pairings

An evaluation `B ⊗ A ⟶ 𝟙` and one `A ⊗ B ⟶ 𝟙` are matched when they are the two evaluations of `A`
with its dual, for one identification of `B` with the dual.  Nested caps keep pairs matched.
-/

universe v u

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two caps nested one inside the other. -/
def nestCap {A₁ A₂ B₁ B₂ : C} (e₁ : B₁ ⊗ A₁ ⟶ 𝟙_ C) (e₂ : B₂ ⊗ A₂ ⟶ 𝟙_ C) :
    (B₂ ⊗ B₁) ⊗ (A₁ ⊗ A₂) ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ B₂ ◁ (e₁ ▷ A₂) ⊗≫ e₂

/-- Morphisms before two nested caps may be moved into them. -/
theorem tensorHom_nestCap {A₁ A₂ B₁ B₂ A₁' A₂' B₁' B₂' : C} (a₁ : A₁' ⟶ A₁) (a₂ : A₂' ⟶ A₂)
    (b₁ : B₁' ⟶ B₁) (b₂ : B₂' ⟶ B₂) (e₁ : B₁ ⊗ A₁ ⟶ 𝟙_ C) (e₂ : B₂ ⊗ A₂ ⟶ 𝟙_ C) :
    ((b₂ ⊗ₘ b₁) ⊗ₘ (a₁ ⊗ₘ a₂)) ≫ nestCap e₁ e₂ =
      nestCap ((b₁ ⊗ₘ a₁) ≫ e₁) ((b₂ ⊗ₘ a₂) ≫ e₂) := by
  simp only [nestCap, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ b₂ ▷ ((B₁' ⊗ A₁') ⊗ A₂') ⊗≫ B₂ ◁ ((b₁ ▷ A₁' ≫ B₁ ◁ a₁) ▷ A₂') ⊗≫
        B₂ ◁ ((B₁ ⊗ A₁) ◁ a₂ ≫ e₁ ▷ A₂) ⊗≫ e₂ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (b₂ ▷ ((B₁' ⊗ A₁') ⊗ A₂') ≫
          B₂ ◁ (((b₁ ▷ A₁' ≫ B₁ ◁ a₁) ≫ e₁) ▷ A₂')) ⊗≫ B₂ ◁ a₂ ⊗≫ e₂ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- Evaluations `e : B ⊗ A ⟶ 𝟙` and `e' : A ⊗ B ⟶ 𝟙` are matched when one identification of `B`
with the dual of `A` turns them into the evaluation of `A` and its pivotal evaluation. -/
def IsMatchedPair {A B : C} (e : B ⊗ A ⟶ 𝟙_ C) (e' : A ⊗ B ⟶ 𝟙_ C) : Prop :=
  ∃ θ : B ≅ (Aᘁ : C),
    e = θ.hom ▷ A ≫ ε_ A (Aᘁ : C) ∧ e' = A ◁ θ.hom ≫ pivotalEvaluation A

/-- An object with a sign and the object with the other sign have matched evaluations. -/
theorem isMatchedPair_signed (Z : C) :
    IsMatchedPair (A := Z) (B := (Zᘁ : C)) (ε_ Z (Zᘁ : C)) (pivotalEvaluation Z) ∧
      IsMatchedPair (A := (Zᘁ : C)) (B := Z) (pivotalEvaluation Z) (ε_ Z (Zᘁ : C)) := by
  refine ⟨⟨Iso.refl _, by simp, by simp⟩, pivotalIso Z, rfl, ?_⟩
  rw [pivotalEvaluation, pivotalIso_rightDual_hom_eq, rightAdjointMate_comp_evaluation,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A morphism before the pivotal evaluation passes to the other side as its dual. -/
theorem whiskerRight_comp_pivotalEvaluation' {A A' : C} (u : A' ⟶ A) :
    u ▷ (Aᘁ : C) ≫ pivotalEvaluation A = A' ◁ rightAdjointMate u ≫ pivotalEvaluation A' := by
  rw [pivotalEvaluation, pivotalEvaluation, ← comp_whiskerRight_assoc, pivotalIso_naturality,
    comp_whiskerRight_assoc, rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc]

/-- Matched evaluations stay matched along isomorphisms of the two objects. -/
theorem IsMatchedPair.congr {A B A' B' : C} {e : B ⊗ A ⟶ 𝟙_ C} {e' : A ⊗ B ⟶ 𝟙_ C}
    (h : IsMatchedPair e e') (u : A' ≅ A) (v : B' ≅ B) :
    IsMatchedPair ((v.hom ⊗ₘ u.hom) ≫ e) ((u.hom ⊗ₘ v.hom) ≫ e') := by
  obtain ⟨θ, rfl, rfl⟩ := h
  have hu : IsIso (rightAdjointMate u.hom) := ⟨rightAdjointMate u.inv,
    by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id],
    by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]⟩
  refine ⟨v ≪≫ θ ≪≫ asIso (rightAdjointMate u.hom), ?_, ?_⟩
  · simp only [Iso.trans_hom, asIso_hom, comp_whiskerRight, Category.assoc,
      rightAdjointMate_comp_evaluation, tensorHom_def]
    rw [whisker_exchange_assoc]
  · simp only [Iso.trans_hom, asIso_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← whiskerRight_comp_pivotalEvaluation', tensorHom_def']
    simp only [whisker_exchange_assoc]

/-- Nesting keeps evaluations matched. -/
theorem IsMatchedPair.nest {A₁ A₂ B₁ B₂ : C} {e₁ : B₁ ⊗ A₁ ⟶ 𝟙_ C} {e₁' : A₁ ⊗ B₁ ⟶ 𝟙_ C}
    {e₂ : B₂ ⊗ A₂ ⟶ 𝟙_ C} {e₂' : A₂ ⊗ B₂ ⟶ 𝟙_ C} (h₁ : IsMatchedPair e₁ e₁')
    (h₂ : IsMatchedPair e₂ e₂') :
    IsMatchedPair (A := A₁ ⊗ A₂) (B := B₂ ⊗ B₁) (nestCap e₁ e₂) (nestCap e₂' e₁') := by
  obtain ⟨θ₁, rfl, rfl⟩ := h₁
  obtain ⟨θ₂, rfl, rfl⟩ := h₂
  have hε : (rightDualTensorIso A₁ A₂).inv ▷ (A₁ ⊗ A₂) ≫ ε_ (A₁ ⊗ A₂) ((A₁ ⊗ A₂)ᘁ : C) =
      nestCap (ε_ A₁ (A₁ᘁ : C)) (ε_ A₂ (A₂ᘁ : C)) :=
    Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation
      (ExactPairing.tensor (X₁ := A₁) (Y₁ := (A₁ᘁ : C)) (X₂ := A₂) (Y₂ := (A₂ᘁ : C))) _
  have hL : (A₁ ⊗ A₂) ◁ (rightDualTensorIso A₁ A₂).inv ≫ pivotalEvaluation (A₁ ⊗ A₂) =
      nestCap (pivotalEvaluation A₂) (pivotalEvaluation A₁) :=
    leftDualPairing_tensor_evaluation A₁ A₂
  refine ⟨(θ₂ ⊗ᵢ θ₁) ≪≫ (rightDualTensorIso A₁ A₂).symm, ?_, ?_⟩
  · have h := tensorHom_nestCap (𝟙 A₁) (𝟙 A₂) θ₁.hom θ₂.hom
      (ε_ A₁ (A₁ᘁ : C)) (ε_ A₂ (A₂ᘁ : C))
    simp only [tensorHom_id, id_whiskerRight] at h
    rw [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, comp_whiskerRight_assoc, hε]
    exact h.symm
  · have h := tensorHom_nestCap θ₂.hom θ₁.hom (𝟙 A₂) (𝟙 A₁)
      (pivotalEvaluation A₂) (pivotalEvaluation A₁)
    simp only [id_tensorHom, MonoidalCategory.whiskerLeft_id] at h
    rw [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, hL]
    exact h.symm

end StringNet
