/-
Six squares of which every second one only changes the end.
-/
import Canon.Lemmas.Bicategory.OverCell
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.ComparisonSquares

/-!
# Six squares of which every second one changes the end

A pasting of three squares with changed ends is the pasting of six squares in which every second
one only changes the end, with units inserted between the legs.

* `FarTopology.Fusion.legsComm_interleave`: the comparison.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory

noncomputable section

namespace FarTopology.Fusion

variable {D : Type u} [Bicategory.{w, v} D] {a a' b b' c c' d d' : D}

/-- An end change read backwards. -/
theorem legsComm_endSquare_cancel {y : a ⟶ a'} {z : b ⟶ b'} {u : a ⟶ b} {u' : a' ⟶ b'}
    {x : a ⟶ a'} (σ : u ≫ z ≅ y ≫ u') (ε : y ≅ x) {j : a ⟶ a} (i : j ≅ 𝟙 a)
    {s : j ≫ y ≅ x ≫ 𝟙 a'} (h : LegsComm s (endSquare ε) i.hom (𝟙 (𝟙 a'))) :
    LegsComm (conjSquare σ ε (Iso.refl z)) (sqVPaste s σ) ((λ_ u).inv ≫ i.inv ▷ u)
      (λ_ u').inv := by
  refine LegsComm.inv (whiskerRightIso i u ≪≫ λ_ u) (λ_ u')
    (LegsComm.of_eq ((h.sqVPaste (LegsComm.refl σ)).comp (legsComm_endSquare_sqVPaste σ ε))
      ?_ ?_) <;> simp

/-- **Interleaved end changes.** -/
theorem legsComm_interleave {x₀ x₁ : a ⟶ a'} {x₂ x₃ : b ⟶ b'} {x₄ x₅ : c ⟶ c'} {x₆ : d ⟶ d'}
    {u₂ : a ⟶ b} {v₂ : a' ⟶ b'} {u₄ : b ⟶ c} {v₄ : b' ⟶ c'} {u₆ : c ⟶ d} {v₆ : c' ⟶ d'}
    (s₂ : u₂ ≫ x₂ ≅ x₁ ≫ v₂) (s₄ : u₄ ≫ x₄ ≅ x₃ ≫ v₄) (s₆ : u₆ ≫ x₆ ≅ x₅ ≫ v₆)
    (ε₁ : x₁ ≅ x₀) (ε₃ : x₂ ≅ x₃) (ε₅ : x₅ ≅ x₄) {j₁ : a ⟶ a} {j₃ : b ⟶ b} {j₅ : c ⟶ c}
    (i₁ : j₁ ≅ 𝟙 a) (i₃ : j₃ ≅ 𝟙 b) (i₅ : j₅ ≅ 𝟙 c) {s₁ : j₁ ≫ x₁ ≅ x₀ ≫ 𝟙 a'}
    {s₃ : j₃ ≫ x₃ ≅ x₂ ≫ 𝟙 b'} {s₅ : j₅ ≫ x₅ ≅ x₄ ≫ 𝟙 c'}
    (h₁ : LegsComm s₁ (endSquare ε₁) i₁.hom (𝟙 _))
    (h₃ : LegsComm s₃ (endSquare ε₃.symm) i₃.hom (𝟙 _))
    (h₅ : LegsComm s₅ (endSquare ε₅) i₅.hom (𝟙 _)) :
    LegsComm
      (sqVPaste (conjSquare s₂ ε₁ ε₃) (sqVPaste s₄ (conjSquare s₆ ε₅ (Iso.refl x₆))))
      (sqVPaste s₁ (sqVPaste s₂ (sqVPaste s₃ (sqVPaste s₄ (sqVPaste s₅ s₆)))))
      ((λ_ _).inv ≫ i₁.inv ▷ _ ≫ j₁ ◁ u₂ ◁ ((λ_ _).inv ≫ i₃.inv ▷ _ ≫
        j₃ ◁ u₄ ◁ ((λ_ _).inv ≫ i₅.inv ▷ _)))
      ((λ_ _).inv ≫ 𝟙 a' ◁ v₂ ◁ ((λ_ _).inv ≫ 𝟙 b' ◁ v₄ ◁ (λ_ _).inv)) := by
  have H₅ := LegsComm.sqVPaste (LegsComm.refl s₄) (legsComm_endSquare_cancel s₆ ε₅ i₅ h₅)
  have H₃ := (legsComm_endSquare_cancel (sqVPaste s₄ (conjSquare s₆ ε₅ (Iso.refl x₆))) ε₃.symm i₃
    h₃).comp (LegsComm.sqVPaste (LegsComm.refl s₃) H₅)
  have H₂ := LegsComm.sqVPaste (LegsComm.refl s₂) H₃
  have H₁ := (legsComm_endSquare_cancel _ ε₁ i₁ h₁).comp
    (LegsComm.sqVPaste (LegsComm.refl s₁) H₂)
  have e : conjSquare (sqVPaste s₂
      (conjSquare (sqVPaste s₄ (conjSquare s₆ ε₅ (Iso.refl x₆))) ε₃.symm (Iso.refl x₆))) ε₁
        (Iso.refl x₆) =
      sqVPaste (conjSquare s₂ ε₁ ε₃) (sqVPaste s₄ (conjSquare s₆ ε₅ (Iso.refl x₆))) := by
    ext
    simp [sqVPaste, conjSquare]
  refine LegsComm.of_eq (e ▸ H₁) ?_ ?_
  · simp only [id_whiskerRight, Category.id_comp, Category.assoc]
  · simp only [id_whiskerRight, Category.id_comp]

end FarTopology.Fusion

end
