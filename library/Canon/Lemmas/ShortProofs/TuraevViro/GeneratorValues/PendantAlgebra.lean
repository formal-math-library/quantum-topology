/-
Two parallel sides contracted one after the other.
-/
import Canon.Lemmas.StringNet.RebaseTrans
import Canon.Lemmas.StringNet.ThreadCompose

/-!
# Two parallel sides

Two vertices share two parallel sides.  Contracting them along one side leaves the other side
twice in the merged word, once at either end; pairing these two ends contracts the two vertices
along the two sides bundled.

## Main results

* `turnEquiv_contractLeg_close`: the identity.
-/

universe v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- **Contracting along a side and pairing the ends of the parallel one is contracting along the
two sides bundled.** -/
theorem turnEquiv_contractLeg_close {A A' B B' W₁ W₂ : C} (eA : A' ⊗ A ⟶ 𝟙_ C)
    (eB : B' ⊗ B ⟶ 𝟙_ C) (φ₁ : 𝟙_ C ⟶ A ⊗ (B ⊗ W₁)) (φ₂ : 𝟙_ C ⟶ A' ⊗ (W₂ ⊗ B')) :
    turnEquiv ((B ⊗ W₁) ⊗ W₂) B'
          (φ₂ ≫ contractLeg eA φ₁ ▷ (W₂ ⊗ B') ≫ (α_ (B ⊗ W₁) W₂ B').inv) ≫
        (α_ B' (B ⊗ W₁) W₂).inv ≫
          ((α_ B' B W₁).inv ≫ eB ▷ W₁ ≫ (λ_ W₁).hom) ▷ W₂ =
      turnEquiv (A' ⊗ W₂) B' (φ₂ ≫ (α_ A' W₂ B').inv) ≫ (α_ B' A' W₂).inv ≫
        contractLeg (nestEval eB eA) (φ₁ ≫ (α_ A B W₁).inv) ▷ W₂ := by
  have h : φ₂ ≫ contractLeg eA φ₁ ▷ (W₂ ⊗ B') ≫ (α_ (B ⊗ W₁) W₂ B').inv =
      (φ₂ ≫ (α_ A' W₂ B').inv) ≫ (contractLeg eA φ₁ ▷ W₂ ⊗ₘ 𝟙 B') := by
    simp
  rw [h, turnEquiv_comp_tensorHom, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  dsimp only [contractLeg, nestEval]
  monoidal

end ShortProofs.TuraevViroExtended
