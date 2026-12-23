import Canon.Other.Proofs.HigherCategory.BraidedMorita.Fusion
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Product
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Semisimple
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.FiniteSemisimple
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.DualBimodule.Basic

/-!
# Module functors between finite semisimple bimodules

Over a multifusion algebra `C` the cocontinuous module functors out of a finite semisimple centred
bimodule have small spaces of morphisms. Those into `C` form a finite semisimple category, the
dual. In characteristic zero so do those into any finite semisimple bimodule, which are then the
balanced Deligne–Kelly product of the dual with that bimodule.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Propositions 5.17 and 5.19; Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Section 7.11.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular InternalEnd.algebraLinear TensorCatBimodule.isBilinearAction
  PresentableLinearCategory.hasColimitsOfSize TensorCatBimodule.preservesColimits_left
  TensorCatBimodule.preservesColimits_right TensorCatBimodule.preservesColimits_right'
  TensorCat.isBilinearAction TensorCat.preservesColimits_actionLeft
  TensorCat.preservesColimits_actionRight TensorCat.preservesColimits_actionRight'

variable {k : Type w} [Field k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C D E : CentralAlgebra A B} {M : CenteredBimodule C D} {L : CenteredBimodule C E}

namespace CenteredBimodule

/-- Over a multifusion algebra, module functors out of a finite semisimple bimodule have small
spaces of morphisms. -/
theorem IsFiniteSemisimple.locallySmall (hM : M.IsFiniteSemisimple) (hC : C.IsMultifusion)
    (T : Type (w + 1)) [Category.{w} T] [Preadditive T] [Linear k T]
    [MonoidalLeftAction C.carrier T] :
    LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier T) := by
  obtain ⟨iC, hC⟩ := hC
  obtain ⟨iM, hM⟩ := hM
  let _ := iC.abelian
  let _ := iM.abelian
  obtain ⟨g, U, adj, -, -, -, hsplit⟩ :=
    exists_splitGenerator (k := k) M.isCocontinuousLinear_left' M.isCocontinuousLinear_left
  exact CocontinuousModuleFunctor.locallySmall adj hsplit

/-- Over a multifusion algebra, the module functors from a finite semisimple bimodule to the
algebra form a finite semisimple category. -/
theorem IsFiniteSemisimple.exists_dual (hM : M.IsFiniteSemisimple) (hC : C.IsMultifusion)
    [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)] :
    ∃ h : IsAbelianCategory
        (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)),
      letI := h.abelian
      IsIndFiniteSemisimple k
        (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)) := by
  obtain ⟨iC, hC⟩ := hC
  obtain ⟨iM, hM⟩ := hM
  let _ := iC.abelian
  let _ := iM.abelian
  exact CocontinuousModuleFunctor.exists_isIndFiniteSemisimple M.isCocontinuousLinear_left'
    M.isCocontinuousLinear_left

/-- The category of module functors into the algebra is locally presentable. -/
theorem IsFiniteSemisimple.isLocallyPresentable_dual (hM : M.IsFiniteSemisimple)
    (hC : C.IsMultifusion)
    [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)] :
    IsLocallyPresentable.{w}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)) := by
  obtain ⟨iN, hN⟩ := hM.exists_dual hC
  let _ := iN.abelian
  exact IsIndFiniteSemisimple.isLocallyPresentable k

/-- In characteristic zero the module functors between finite semisimple bimodules over a
multifusion algebra form a finite semisimple category. -/
theorem IsFiniteSemisimple.exists_moduleFunctors [CharZero k] (hM : M.IsFiniteSemisimple)
    (hL : L.IsFiniteSemisimple) (hC : C.IsMultifusion)
    [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier L.carrier)] :
    ∃ h : IsAbelianCategory
        (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier L.carrier)),
      letI := h.abelian
      IsIndFiniteSemisimple k
        (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier L.carrier)) := by
  have := hM.locallySmall hC C.carrier
  have := hM.isLocallyPresentable_dual hC
  obtain ⟨iN, hN⟩ := hM.exists_dual hC
  let N : CenteredBimodule D C := M.dual
  have hr : ∀ c : C.carrier, IsCocontinuousLinear k (MonoidalRightAction.actionRight
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)) c) :=
    N.isCocontinuousLinear_right
  have hl : ∀ X : ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier),
      IsCocontinuousLinear k (MonoidalRightAction.actionLeft C.carrier X) :=
    N.isCocontinuousLinear_right'
  obtain ⟨iC, hC⟩ := hC
  obtain ⟨iL, hL⟩ := hL
  let _ := iC.abelian
  let _ := iL.abelian
  let _ := iN.abelian
  have : HasColimitsOfSize.{w, w}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)) :=
    IsIndFiniteSemisimple.hasColimits k
  obtain ⟨g, U, adj, -, hU, htau, hsplit⟩ :=
    exists_splitGenerator (k := k) L.isCocontinuousLinear_left' L.isCocontinuousLinear_left
  have hT := InternalEnd.monad_isCocontinuousLinear adj
    (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier))
    hr
  have := hT.additive
  have := hT.linear
  obtain ⟨iP, hP⟩ := (InternalEnd.isBalancedDeligneKellyProduct adj hr hl hU
    hsplit).exists_isIndFiniteSemisimple L.isCocontinuousLinear_left' L.isCocontinuousLinear_left
      hr hl
  let _ := iP.abelian
  have := CocontinuousModuleFunctor.isEquivalence_toAlgebra (M := M.carrier) adj hU
    L.isCocontinuousLinear_left L.isCocontinuousLinear_left' hr hl hsplit
  obtain ⟨hK, -⟩ := CocontinuousModuleFunctor.exists_comparisonIso (M := M.carrier) adj hU
    L.isCocontinuousLinear_left' L.isCocontinuousLinear_left hr hl
  have := hK.additive
  have := hK.linear
  let e₀ := (CocontinuousModuleFunctor.toAlgebra (M := M.carrier) adj hU).asEquivalence
  have : e₀.functor.Additive := hK.additive
  have : e₀.functor.Linear k := hK.linear
  let e := e₀.symm
  have : e.functor.Additive := e₀.inverse_additive
  have : e.functor.Linear k := e₀.inverseLinear k
  refine ⟨.of_equivalence e, ?_⟩
  let _ := (IsAbelianCategory.of_equivalence e).abelian
  exact .of_equivalence e

/-- In characteristic zero the category of module functors between finite semisimple bimodules
over a multifusion algebra is locally presentable. -/
theorem IsFiniteSemisimple.isLocallyPresentable_moduleFunctors [CharZero k]
    (hM : M.IsFiniteSemisimple) (hL : L.IsFiniteSemisimple) (hC : C.IsMultifusion)
    [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier L.carrier)] :
    IsLocallyPresentable.{w}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier L.carrier)) := by
  obtain ⟨iP, hP⟩ := hM.exists_moduleFunctors hL hC
  let _ := iP.abelian
  exact IsIndFiniteSemisimple.isLocallyPresentable k

end CenteredBimodule

end Canon
