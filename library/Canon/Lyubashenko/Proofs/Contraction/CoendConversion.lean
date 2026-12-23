import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.TensorCat.DoubleDualLoop
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.Lyubashenko.CTangle
import Canon.Lyubashenko.Proofs.Contraction.Legs
import Canon.TensorCat.DualCoendAntipode

/-!
# The two forms of the coend in a ribbon category

The contraction uses the coend of `Xᘁ ⊗ X`, with the legs `TensorCat.toRightCoendLeg i`, in the
ribbon category `TensorCat.toOtherRibbonCategory θ hθ`; the link number uses the coend of
`X ⊗ ᘁX` on the same object, with the legs `i`.  A pair whose left strand points down has the
leg `i`; turning it round composes the leg with the antipode, which fixes the element put in.

## Main results

* `Lyubashenko.Contraction.cutLeg_eq`: the leg at a cut.
* `Lyubashenko.Contraction.exists_turnedLeg_eq`: a turned pair, through the antipode.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle TensorCat

namespace Lyubashenko.Contraction

universe v u

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

/-- The leg of `Yᘁ ⊗ Y` at `Y = ᘁX`, read on a cut of colour `X`, is the leg `i_X`. -/
theorem cutLeg_eq (hi : IsDinaturalDual (𝟭 C) i) (X : C) :
    (rightDualIso (X := (ᘁX : C)) (Y₁ := X) inferInstance
        (RightRigidCategory.rightDual (ᘁX : C)).exact).hom ▷ (ᘁX : C) ≫
      toRightCoendLeg i (ᘁX : C) = i X :=
  congrFun (toLeftCoendLeg_toRightCoendLeg hi) X

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A pair `X ⊗ Xᘁ`, turned by the twisted braiding into `Xᘁ ⊗ X`, has the leg `i_X` composed
with the antipode, through an identification `Xᘁ ≅ ᘁX`. -/
theorem exists_turnedLeg_eq (hθ : IsRibbon θ) (hi : IsDinaturalDual (𝟭 C) i) {γ : F ⟶ F}
    (hγ : IsDualCoendAntipode (𝟭 C) F i γ) (X : C) :
    ∃ d : (Xᘁ : C) ≅ (ᘁX : C),
      θ.hom.app X ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ toRightCoendLeg i X =
        X ◁ d.hom ≫ i X ≫ γ := by
  obtain ⟨t, ht⟩ : ∃ t : X ≅ X, t = θ.app X := ⟨_, rfl⟩
  obtain ⟨d, -, hd⟩ := hθ.exists_dualIso X
  refine ⟨d, ?_⟩
  have hu : θ.hom.app X ≫ leftDualLoop X (β_ (ᘁX : C) X).hom =
      t.inv ≫ leftDualLoop X (β_ X (ᘁX : C)).inv := by
    rw [ht]; exact hθ.app_comp_leftDualLoop X
  rw [hu] at hd
  have key : leftDualLoop X (β_ X (ᘁX : C)).inv ≫ (ᘁd.hom) =
      t.hom ≫ (leftDualOfRightDualIso X).inv := by
    rw [← cancel_mono (leftDualOfRightDualIso X).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    apply eq_of_whiskerLeft_evaluation_rightDual
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation,
      leftAdjointMate_comp_evaluation, whisker_exchange_assoc, ← cancel_epi (d.inv ▷ X)]
    rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
      ← whisker_exchange_assoc, hd, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Iso.hom_inv_id_assoc]
  have hn : d.hom ▷ (ᘁ(ᘁX : C) : C) ≫ i (ᘁX : C) = (Xᘁ : C) ◁ (ᘁd.hom) ≫ i (Xᘁ : C) := hi d.hom
  have hl : i X ≫ γ = ((β_ X (ᘁX : C)).hom ≫
      (ᘁX : C) ◁ leftDualLoop X (β_ X (ᘁX : C)).inv) ≫ i (ᘁX : C) := hγ.2 X
  change θ.hom.app X ▷ (Xᘁ : C) ≫ _ = _
  have ht' : θ.hom.app X ▷ (Xᘁ : C) = t.hom ▷ (Xᘁ : C) := by rw [ht]; rfl
  rw [ht', hl, Category.assoc, BraidedCategory.braiding_naturality_right_assoc,
    ← whisker_exchange_assoc, hn, toRightCoendLeg, BraidedCategory.braiding_naturality_left_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, key]

end Lyubashenko.Contraction
