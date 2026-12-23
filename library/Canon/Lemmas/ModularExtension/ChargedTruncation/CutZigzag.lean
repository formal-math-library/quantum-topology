import Canon.Lemmas.ModularExtension.ChargedTruncation.CutBraidHom
import Canon.Lemmas.ModularExtension.ChargedTruncation.CutDual

/-!
# The zigzags between cut products

* `HigherFusion.Truncation.cut_zigzag`, `HigherFusion.Truncation.cut_zigzag'`: the zigzags of the
  rescaled coevaluation and the evaluation, with the twisted associator between cut products.
-/

universe v u

namespace HigherFusion

open CategoryTheory MonoidalCategory

namespace Truncation

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [MonoidalPreadditive Z] [MonoidalLinear ℂ Z] [BraidedCategory Z] [RightRigidCategory Z]
  [IsIdempotentComplete Z] (T : Truncation Z) {c c' : ℂ} (h : c * c' = 1) {a : Z}
  (ha' : T.inCut (aᘁ : Z))
include h ha'

/-- The first zigzag between cut products. -/
theorem cut_zigzag :
    (T.cutι _ ≫ (T.cutCoevaluation c' a ≫ T.cutρ _) ▷ a ≫ T.cutρ _) ≫
        T.cutAssocHom c a (aᘁ : Z) a ≫
          (T.cutι _ ≫ a ◁ (T.cutι _ ≫ ε_ a (aᘁ : Z)) ≫ T.cutρ _) =
      (T.cutι _ ≫ (λ_ a).hom) ≫ (ρ_ a).inv ≫ T.cutρ _ := by
  simp only [cutAssocHom, comp_whiskerRight, whiskerLeft_comp, Category.assoc, cutρ_ι_assoc]
  rw [reassoc_of% T.cut_comp (T.cutι (a ⊗ (aᘁ : Z)) ▷ a),
    reassoc_of% T.cut_comp (a ◁ T.cutι ((aᘁ : Z) ⊗ a))]
  simp only [← comp_whiskerRight_assoc, cutρ_ι, coevaluation_cut, ← whiskerLeft_comp_assoc]
  rw [← reassoc_of% T.cut_comp (T.cutCoevaluation c' a ▷ a), cutι_cut_assoc,
    reassoc_of% T.cut_comp (a ◁ ε_ a (aᘁ : Z)), T.cut_cutρ, ← whiskerLeft_comp_assoc,
    cut_evaluation]
  exact congrArg (T.cutι _ ≫ ·) ((reassoc_of% T.zigzag h ha') (T.cutρ _))

variable (ha : T.inCut a)
include ha

/-- The second zigzag between cut products. -/
theorem cut_zigzag' :
    (T.cutι _ ≫ (aᘁ : Z) ◁ (T.cutCoevaluation c' a ≫ T.cutρ _) ≫ T.cutρ _) ≫
        T.cutAssocInvHom c (aᘁ : Z) a (aᘁ : Z) ≫
          (T.cutι _ ≫ (T.cutι _ ≫ ε_ a (aᘁ : Z)) ▷ (aᘁ : Z) ≫ T.cutρ _) =
      (T.cutι _ ≫ (ρ_ (aᘁ : Z)).hom) ≫ (λ_ (aᘁ : Z)).inv ≫ T.cutρ _ := by
  simp only [cutAssocInvHom, comp_whiskerRight, whiskerLeft_comp, Category.assoc, cutρ_ι_assoc]
  rw [reassoc_of% T.cut_comp ((aᘁ : Z) ◁ T.cutι (a ⊗ (aᘁ : Z))),
    reassoc_of% T.cut_comp (T.cutι ((aᘁ : Z) ⊗ a) ▷ (aᘁ : Z))]
  simp only [← whiskerLeft_comp_assoc, cutρ_ι, coevaluation_cut, ← comp_whiskerRight_assoc]
  rw [← reassoc_of% T.cut_comp ((aᘁ : Z) ◁ T.cutCoevaluation c' a), cutι_cut_assoc,
    reassoc_of% T.cut_comp (ε_ a (aᘁ : Z) ▷ (aᘁ : Z)), T.cut_cutρ, ← comp_whiskerRight_assoc,
    cut_evaluation]
  exact congrArg (T.cutι _ ≫ ·) ((reassoc_of% T.zigzag' h ha ha') (T.cutρ _))

end Truncation

end HigherFusion
