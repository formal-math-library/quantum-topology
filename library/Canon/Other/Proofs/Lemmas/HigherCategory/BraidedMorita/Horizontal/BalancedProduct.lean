import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.FiniteSemisimple

/-!
# Balanced products of centred bimodules over the middle braided category

Two centred bimodules whose algebras share a braided tensor category have a balanced Deligne–Kelly
product over it, which underlies their horizontal composite.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, w, w + 1} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃}

/-- Centred bimodules sharing a braided tensor category have a balanced product over it. -/
theorem CenteredBimodule.exists_isBalancedDeligneKellyProduct (M : CenteredBimodule C₁ D₁)
    (N : CenteredBimodule C₂ D₂) :
    ∃ (P : PresentableLinearCategory.{w, w, w + 1} k)
      (T : BalancedFunctor k A₂.carrier M.carrier N.carrier P.carrier),
      T.IsBalancedDeligneKellyProduct := by
  have := A₂.isLocallyPresentable
  have := M.isLocallyPresentable
  have := N.isLocallyPresentable
  have := A₂.preservesColimits_tensorLeft
  have := A₂.preservesColimits_tensorRight
  have := fun b ↦ (M.isCocontinuousLinear_outerRight b).preservesColimits
  have := fun m ↦ (M.isCocontinuousLinear_outerRight' m).preservesColimits
  have := fun a ↦ (N.isCocontinuousLinear_outerLeft a).preservesColimits
  have := fun n ↦ (N.isCocontinuousLinear_outerLeft' n).preservesColimits
  obtain ⟨P, _, _, _, _, T, hT, -⟩ :=
    Canon.exists_isBalancedDeligneKellyProduct k A₂.carrier M.carrier N.carrier
  exact ⟨{ carrier := P }, T, hT⟩

end Canon
