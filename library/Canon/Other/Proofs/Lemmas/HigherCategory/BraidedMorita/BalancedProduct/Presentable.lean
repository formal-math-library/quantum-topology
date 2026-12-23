import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Existence
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Monoidal

/-!
# The balanced product of two composable central algebras

For an `A`-`B`-central algebra and a `B`-`E`-central algebra the restricted actions of `B` are
cocontinuous, so the two have a balanced Deligne–Kelly product over `B`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, w, w + 1} k}

/-- Two composable central algebras have a balanced Deligne–Kelly product over the middle braided
tensor category. -/
theorem CentralAlgebra.exists_isBalancedDeligneKellyProduct (C : CentralAlgebra A B)
    (D : CentralAlgebra B E) :
    letI := restrictRightAction C.rightFunctor C.carrier
    letI := restrictLeftAction D.leftFunctor D.carrier
    ∃ (P : PresentableLinearCategory.{w, w, w + 1} k)
      (T : BalancedFunctor k B.carrier C.carrier D.carrier P.carrier),
      T.IsBalancedDeligneKellyProduct := by
  let := restrictRightAction C.rightFunctor C.carrier
  let := restrictLeftAction D.leftFunctor D.carrier
  have := B.isLocallyPresentable
  have := C.isLocallyPresentable
  have := D.isLocallyPresentable
  have := B.preservesColimits_tensorLeft
  have := B.preservesColimits_tensorRight
  have hR : IsCocontinuousLinear k C.rightFunctor :=
    ⟨C.central.right_additive, C.central.right_linear, C.central.right_preservesColimits⟩
  have hL : IsCocontinuousLinear k D.leftFunctor :=
    ⟨D.central.left_additive, D.central.left_linear, D.central.left_preservesColimits⟩
  have : ∀ b : B.carrier,
      PreservesColimitsOfSize.{w, w} (MonoidalRightAction.actionRight C.carrier b) := fun b ↦
    (C.isCocontinuousLinear_tensorRight (C.rightFunctor.obj b)).preservesColimits
  have : ∀ c : C.carrier,
      PreservesColimitsOfSize.{w, w} (MonoidalRightAction.actionLeft B.carrier c) := fun c ↦
    (hR.comp (C.isCocontinuousLinear_tensorLeft c)).preservesColimits
  have : ∀ b : B.carrier,
      PreservesColimitsOfSize.{w, w} (MonoidalLeftAction.actionLeft D.carrier b) := fun b ↦
    (D.isCocontinuousLinear_tensorLeft (D.leftFunctor.obj b)).preservesColimits
  have : ∀ d : D.carrier,
      PreservesColimitsOfSize.{w, w} (MonoidalLeftAction.actionRight B.carrier d) := fun d ↦
    (hL.comp (D.isCocontinuousLinear_tensorRight d)).preservesColimits
  obtain ⟨P, _, _, _, _, T, hT, -⟩ :=
    Canon.exists_isBalancedDeligneKellyProduct k B.carrier C.carrier D.carrier
  exact ⟨{ carrier := P }, T, hT⟩

end Canon
