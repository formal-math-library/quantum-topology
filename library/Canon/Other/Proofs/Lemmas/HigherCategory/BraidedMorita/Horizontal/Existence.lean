import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.Assembly
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.BalancedProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.CompositeBimodule
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.CompositeCentering
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.FiniteSemisimple
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.SourceAction
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.TargetAction

/-!
# Existence of horizontal composites

Two centred bimodules over consecutive pairs of braided tensor categories have a horizontal
composite over any composites of their sources and of their targets: composites act on a balanced
product over the middle braided category by translating pairs componentwise. Over braided fusion
categories in characteristic zero it is finite semisimple when both bimodules are.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2
and Proposition 5.17.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

namespace CenteredBimodule

attribute [local instance] outerRightAction outerLeftAction fstLeftAction sndLeftAction
  fstRightAction sndRightAction MonoidalLeftAction.monoidalOppositeLeftAction

section

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  (γ : CentralAlgebraComposition C₁ C₂ X) (γ' : CentralAlgebraComposition D₁ D₂ Y)
  {M : CenteredBimodule C₁ D₁} {N : CenteredBimodule C₂ D₂}

/-- A balanced product over the middle braided category underlies a horizontal composite. -/
theorem exists_horizontalComposition_of_isBalancedDeligneKellyProduct
    {P : PresentableLinearCategory.{w, v, u} k}
    {B : BalancedFunctor k A₂.carrier M.carrier N.carrier P.carrier}
    (hB : B.IsBalancedDeligneKellyProduct) :
    ∃ Z : CenteredBimodule X Y, Nonempty (HorizontalComposition γ γ' M N Z) := by
  have := P.isLocallyPresentable
  have := fun b ↦ (M.isCocontinuousLinear_outerRight b).additive
  have := fun b ↦ (M.isCocontinuousLinear_outerRight b).linear
  have := fun b ↦ (N.isCocontinuousLinear_outerLeft b).additive
  have := fun b ↦ (N.isCocontinuousLinear_outerLeft b).linear
  have : ∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive :=
    fun p ↦ (M.isCocontinuousLinear_left p.1).additive
  have : ∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k :=
    fun p ↦ (M.isCocontinuousLinear_left p.1).linear
  have : ∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive :=
    fun p ↦ (N.isCocontinuousLinear_left p.2).additive
  have : ∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k :=
    fun p ↦ (N.isCocontinuousLinear_left p.2).linear
  have : ∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ,
      (MonoidalLeftAction.actionLeft M.carrier q).Additive :=
    fun q ↦ (M.isCocontinuousLinear_right q.unmop.1).additive
  have : ∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ,
      (MonoidalLeftAction.actionLeft M.carrier q).Linear k :=
    fun q ↦ (M.isCocontinuousLinear_right q.unmop.1).linear
  have : ∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ,
      (MonoidalLeftAction.actionLeft N.carrier q).Additive :=
    fun q ↦ (N.isCocontinuousLinear_right q.unmop.2).additive
  have : ∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ,
      (MonoidalLeftAction.actionLeft N.carrier q).Linear k :=
    fun q ↦ (N.isCocontinuousLinear_right q.unmop.2).linear
  obtain ⟨_, ⟨s⟩⟩ := exists_sourceTranslations hB γ
  obtain ⟨_, ⟨t⟩⟩ := exists_targetTranslations hB γ'
  obtain ⟨_, hmid⟩ := exists_bimoduleCategory_of_translations s t hB
  obtain ⟨cl, hl⟩ := exists_centeredLeft_of_translations hB s t hmid γ.descendsAlong
    γ'.descendsAlong s.cocontinuous' t.cocontinuous' s.cocontinuous t.cocontinuous
  obtain ⟨cr, hr⟩ := exists_centeredRight_of_translations hB s t hmid γ.descendsAlong
    γ'.descendsAlong s.cocontinuous' t.cocontinuous' s.cocontinuous t.cocontinuous
  let Z : CenteredBimodule X Y :=
    { toPresentableLinearCategory := P
      preservesColimits_left := fun x ↦ (s.cocontinuous x).preservesColimits
      preservesColimits_left' := fun z ↦ (s.cocontinuous' z).preservesColimits
      preservesColimits_right := fun y ↦ (t.cocontinuous y).preservesColimits
      preservesColimits_right' := fun z ↦ (t.cocontinuous' z).preservesColimits
      centeredLeft := cl
      centeredRight := cr }
  exact ⟨Z, ⟨horizontalCompositionOfTranslations (Z := Z) s t hB hmid hl hr⟩⟩

end

/-- Centred bimodules have a horizontal composite over any composites of their algebras. -/
theorem exists_horizontalComposition {k : Type w} [CommRing k]
    {A₁ A₂ A₃ : BraidedTensorCat.{w, w, w + 1} k} {C₁ D₁ : CentralAlgebra A₁ A₂}
    {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
    (γ : CentralAlgebraComposition C₁ C₂ X) (γ' : CentralAlgebraComposition D₁ D₂ Y)
    (M : CenteredBimodule C₁ D₁) (N : CenteredBimodule C₂ D₂) :
    ∃ Z : CenteredBimodule X Y, Nonempty (HorizontalComposition γ γ' M N Z) := by
  obtain ⟨P, B, hB⟩ := exists_isBalancedDeligneKellyProduct M N
  exact exists_horizontalComposition_of_isBalancedDeligneKellyProduct γ γ' hB

/-- In characteristic zero finite semisimple centred bimodules over a braided fusion category have
a finite semisimple horizontal composite, and each of their horizontal composites is one. -/
theorem exists_isFiniteSemisimple_horizontalComposition {k : Type w} [Field k] [CharZero k]
    {A₁ A₂ A₃ : BraidedTensorCat.{w, w, w + 1} k} {C₁ D₁ : CentralAlgebra A₁ A₂}
    {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
    (γ : CentralAlgebraComposition C₁ C₂ X) (γ' : CentralAlgebraComposition D₁ D₂ Y)
    {M : CenteredBimodule C₁ D₁} {N : CenteredBimodule C₂ D₂} (hA : A₂.IsBraidedFusion)
    (hM : M.IsFiniteSemisimple) (hN : N.IsFiniteSemisimple) :
    (∃ Z, Nonempty (HorizontalComposition γ γ' M N Z) ∧ Z.IsFiniteSemisimple) ∧
      ∀ Z, Nonempty (HorizontalComposition γ γ' M N Z) → Z.IsFiniteSemisimple := by
  have h : ∀ Z, Nonempty (HorizontalComposition γ γ' M N Z) → Z.IsFiniteSemisimple :=
    fun _ ⟨H⟩ ↦ IsFiniteSemisimple.of_horizontalComposition H hA hM hN
  obtain ⟨Z, hZ⟩ := exists_horizontalComposition γ γ' M N
  exact ⟨⟨Z, hZ, h Z hZ⟩, h⟩

end CenteredBimodule

end Canon
