import Canon.Other.Proofs.HigherCategory.BraidedMorita.HomCategory
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Compact
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Evaluation
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Compact
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.DualBimodule.FiniteSemisimple
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Induced.Vertical

/-!
# The counit of the dual bimodule

Evaluation of module functors extends along a composite of a centred bimodule `M` with its dual to
a functor of centred bimodules into the identity bimodule of the source of `M`. For finite
semisimple `M` over multifusion algebras in characteristic zero it preserves compact objects.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Proposition 5.19.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular TensorCatBimodule.isBilinearAction
  PresentableLinearCategory.hasColimitsOfSize TensorCatBimodule.preservesColimits_left
  TensorCatBimodule.preservesColimits_right TensorCatBimodule.preservesColimits_right'
  TensorCat.isBilinearAction TensorCat.preservesColimits_actionLeft
  TensorCat.preservesColimits_actionRight TensorCat.preservesColimits_actionRight'

variable {k : Type w} [Field k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C D : CentralAlgebra A B} {M : CenteredBimodule C D}
  [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)]
  [IsLocallyPresentable.{w}
    (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier))]
  {Q : CenteredBimodule C C}

/-- Evaluation extends along a composite of a bimodule with its dual to a functor of centred
bimodules into the identity bimodule. -/
theorem VerticalComposition.exists_dualCounit (V : VerticalComposition M M.dual Q) :
    ∃ (ε : CenteredBimodule.Hom Q C.identityBimodule)
      (X : BimoduleExtension V.toBimoduleBalancedFunctor
        (CocontinuousModuleFunctor.evalBimoduleBalanced k C.carrier D.carrier C.carrier M.carrier
          C.carrier)), X.G = ε.functor := by
  let F := CocontinuousModuleFunctor.evalBimoduleBalanced k C.carrier D.carrier C.carrier
    M.carrier C.carrier
  have hF : IsCocontinuousBilinear k F.toFunctor :=
    CocontinuousModuleFunctor.isCocontinuousBilinear_evalShrink
  have hS := BimoduleBalancedFunctor.determines_of_isBalancedDeligneKellyProduct
    (P' := C.identityBimodule) V.universal
  have := C.isLocallyPresentable
  obtain ⟨H, hH, i, h₁, h₂, h₃⟩ := V.universal.exists_extension (L := C.carrier)
    F.toBalancedFunctor hF
  obtain ⟨X, rfl⟩ := exists_bimoduleExtension_of_determines V.toBimoduleBalancedFunctor F
    (S := fun H ↦ IsCocontinuousLinear k H) hH i h₁ h₂ h₃ hS
  exact ⟨⟨X.G, hH.preservesColimits,
    X.isCentered hS hH V.centeredLeft
      (CocontinuousModuleFunctor.evalBimoduleBalanced_carriesCentering M.centeredLeft
        (CenteredStructure.regular k C.central.left)),
    X.isCentered hS hH V.centeredRight
      (CocontinuousModuleFunctor.evalBimoduleBalanced_carriesCentering M.centeredRight
        (CenteredStructure.regular k C.central.right))⟩, X, rfl⟩

/-- In characteristic zero such an extension of evaluation preserves compact objects. -/
theorem BimoduleExtension.isCompactPreserving_dualCounit [CharZero k]
    {V : VerticalComposition M M.dual Q}
    (X : BimoduleExtension V.toBimoduleBalancedFunctor
      (CocontinuousModuleFunctor.evalBimoduleBalanced k C.carrier D.carrier C.carrier M.carrier
        C.carrier))
    (hX : PreservesColimitsOfSize.{w, w} X.G.toFunctor) (hC : C.IsMultifusion)
    (hD : D.IsMultifusion) (hM : M.IsFiniteSemisimple) :
    IsCompactPreserving X.G.toFunctor := by
  have hN : M.dual.IsFiniteSemisimple := hM.exists_dual hC
  have hN' := hM.exists_dual hC
  have hCr : ∀ x : C.carrier,
      IsCocontinuousLinear k (MonoidalLeftAction.actionRight C.carrier x : C.carrier ⥤ C.carrier) :=
    C.toTensorCat.regularBimodule.isCocontinuousLinear_left'
  have hCl : ∀ c : C.carrier,
      IsCocontinuousLinear k (MonoidalLeftAction.actionLeft C.carrier c) :=
    C.toTensorCat.regularBimodule.isCocontinuousLinear_left
  obtain ⟨iQ, hQ⟩ := CenteredBimodule.IsFiniteSemisimple.of_isComposite hD hM hN
    (P := Q) ⟨_, V.universal, V.centeredLeft, V.centeredRight⟩
  obtain ⟨iC, hC⟩ := hC
  obtain ⟨iD, hD⟩ := hD
  obtain ⟨iM, hM⟩ := hM
  obtain ⟨iN, hN⟩ := hN
  let _ := iC.abelian
  let _ := iD.abelian
  let _ := iM.abelian
  let _ := iQ.abelian
  have := hX
  let _ : Abelian M.dual.carrier := iN.abelian
  refine V.universal.isCompactPreserving M.dual.isCocontinuousLinear_left'
    M.dual.isCocontinuousLinear_left M.isCocontinuousLinear_right M.isCocontinuousLinear_right' _
    fun m n hm hn ↦ ?_
  have : Fact (Cardinal.aleph0.{w}).IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsFinitelyPresentable.{w} m := hm
  have : IsFinitelyPresentable.{w} (C := ShrinkHoms
      (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)) n := hn
  have : IsCardinalPresentable (((CocontinuousModuleFunctor.evalBimoduleBalanced k C.carrier
      D.carrier C.carrier M.carrier C.carrier).toFunctor.obj m).obj n) Cardinal.aleph0.{w} :=
    CocontinuousModuleFunctor.isFinitelyPresentable_obj M.isCocontinuousLinear_left'
      M.isCocontinuousLinear_left hCr hCl hN' n m
  exact isCardinalPresentable_of_iso (X.iso m n).symm _

end Canon
