/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.TensorCat.Bimodule

/-!
# The two pentagons of a bimodule category

The unit laws of a bimodule category follow from naturality and the two pentagons.

* `TensorCat.BimoduleCategory.exists_middleAssocIso_eq_iff`: the middle associators are the natural
  families of isomorphisms with the two pentagons.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

namespace TensorCat

universe v u

variable {C D M : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]

/-- **The middle associators of bimodule categories** are the natural families of isomorphisms that
satisfy the pentagon of the left and that of the right action. -/
theorem BimoduleCategory.exists_middleAssocIso_eq_iff
    {b : ∀ (c : C) (m : M) (d : D), (c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)} :
    (∃ B : BimoduleCategory C D M, B.middleAssocIso = b) ↔
      (∀ {c c' : C} {m m' : M} {d d' : D} (f : c ⟶ c') (g : m ⟶ m') (h : d ⟶ d'),
        ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ (b c' m' d').hom = (b c m d).hom ≫ (f ⊙ₗₘ (g ⊙ᵣₘ h))) ∧
      (∀ (c c' : C) (m : M) (d : D),
        ((αₗ c c' m).hom ⊵ᵣ d) ≫ (b c (c' ⊙ₗ m) d).hom ≫ (c ⊴ₗ (b c' m d).hom) =
          (b (c ⊗ c') m d).hom ≫ (αₗ c c' (m ⊙ᵣ d)).hom) ∧
      ∀ (c : C) (m : M) (d d' : D),
        (b c m (d ⊗ d')).hom ≫ (c ⊴ₗ (αᵣ m d d').hom) =
          (αᵣ (c ⊙ₗ m) d d').hom ≫ ((b c m d).hom ⊵ᵣ d') ≫ (b c (m ⊙ᵣ d) d').hom := by
  constructor
  · rintro ⟨B, rfl⟩
    exact ⟨B.middleAssocIso_hom_naturality, B.pentagon_left, B.pentagon_right⟩
  rintro ⟨hn, hl, hr⟩
  refine ⟨⟨b, hn, hl, hr, fun m d => ?_, fun c m => ?_⟩, rfl⟩
  · have h₁ := hn (ρ_ (𝟙_ C)).hom (𝟙 m) (𝟙 d)
    have h₂ := hn (𝟙 (𝟙_ C)) (λₗ[C] m).hom (𝟙 d)
    simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.actionHom_id,
      MonoidalLeftAction.id_actionHom, MonoidalRightAction.id_actionHomLeft] at h₁ h₂
    -- both sides are the same after the unit acts
    rw [← cancel_epi (λₗ[C] _).hom, MonoidalLeftAction.actionUnitIso_hom_naturality,
      MonoidalLeftAction.actionUnitIso_hom_naturality]
    congr 1
    rw [← cancel_epi (b (𝟙_ C) (𝟙_ C ⊙ₗ m) d).hom, ← h₂,
      ← cancel_epi ((αₗ (𝟙_ C) (𝟙_ C) m).hom ⊵ᵣ d), MonoidalLeftAction.actionHomRight_comp,
      reassoc_of% hl, ← MonoidalLeftAction.rightUnitor_actionHom,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, ← MonoidalLeftAction.rightUnitor_actionHom,
      h₁]
  · have h₁ := hn (𝟙 c) (𝟙 m) (λ_ (𝟙_ D)).hom
    have h₂ := hn (𝟙 c) (ρᵣ[D] m).hom (𝟙 (𝟙_ D))
    simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.actionHom_id,
      MonoidalLeftAction.id_actionHom, MonoidalRightAction.id_actionHom,
      MonoidalLeftAction.id_actionHomLeft] at h₁ h₂
    rw [← cancel_epi (ρᵣ[D] _).hom, MonoidalRightAction.actionUnitIso_hom_naturality,
      MonoidalRightAction.actionUnitIso_hom_naturality]
    congr 1
    rw [← cancel_mono (b c m (𝟙_ D)).hom, ← cancel_epi (αᵣ (c ⊙ₗ m) (𝟙_ D) (𝟙_ D)).hom,
      MonoidalRightAction.comp_actionHomLeft, Category.assoc, h₂, ← reassoc_of% hr,
      ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalRightAction.actionHom_leftUnitor, ← h₁,
      MonoidalRightAction.actionHom_leftUnitor, Category.assoc]

end TensorCat
