import Canon.Other.Proofs.HigherCategory.BraidedMorita.FullyDualizable
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.CompactUnit
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.DualBimodule.FiniteSemisimple
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.DualBimodule.Unit

/-!
# Finite semisimple data for the dual bimodule

Over multifusion algebras the unit into the endofunctors of a finite semisimple centred bimodule
preserves compact objects, and an adjunction of finite semisimple bimodules has finite semisimple
composites.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Proposition 5.19.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular InternalEnd.algebraLinear TensorCatBimodule.isBilinearAction
  PresentableLinearCategory.hasColimitsOfSize TensorCatBimodule.preservesColimits_left
  TensorCatBimodule.preservesColimits_right TensorCatBimodule.preservesColimits_right'
  TensorCat.isBilinearAction TensorCat.preservesColimits_actionLeft
  TensorCat.preservesColimits_actionRight TensorCat.preservesColimits_actionRight'

variable {k : Type w} [Field k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C D : CentralAlgebra A B} {M : CenteredBimodule C D}

namespace CenteredBimodule

/-- In characteristic zero the unit into the endofunctors of a finite semisimple bimodule between
multifusion algebras preserves compact objects. -/
theorem IsFiniteSemisimple.isCompactPreserving_toEndomorphisms [CharZero k]
    (hM : M.IsFiniteSemisimple) (hC : C.IsMultifusion) (hD : D.IsMultifusion)
    [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier M.carrier)]
    [IsLocallyPresentable.{w}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier M.carrier))] :
    IsCompactPreserving M.toEndomorphisms.functor.toFunctor := by
  have hF := hM.exists_moduleFunctors hM hC
  obtain ⟨iC, hC⟩ := hC
  obtain ⟨iD, hD⟩ := hD
  obtain ⟨iM, hM⟩ := hM
  let _ := iC.abelian
  let _ := iD.abelian
  let _ := iM.abelian
  exact CocontinuousModuleFunctor.isCompactPreserving_unitFunctor M.isCocontinuousLinear_left'
    M.isCocontinuousLinear_left M.isCocontinuousLinear_right hF

/-- The dual of a finite semisimple bimodule over a multifusion algebra is finite semisimple. -/
theorem IsFiniteSemisimple.dual (hM : M.IsFiniteSemisimple) (hC : C.IsMultifusion)
    [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)]
    [IsLocallyPresentable.{w}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier))] :
    M.dual.IsFiniteSemisimple :=
  hM.exists_dual hC

end CenteredBimodule

/-- In characteristic zero an adjunction of finite semisimple bimodules over multifusion algebras
consists of finite semisimple data as soon as its unit and counit preserve compact objects. -/
theorem CenteredBimoduleAdjunction.containsBimoduleAdjunction_braidedFusion [CharZero k]
    {N : CenteredBimodule D C} (h : CenteredBimoduleAdjunction N M) (hC : C.IsMultifusion)
    (hD : D.IsMultifusion) (hM : M.IsFiniteSemisimple) (hN : N.IsFiniteSemisimple)
    (hη : IsCompactPreserving h.unit.functor.toFunctor)
    (hε : IsCompactPreserving h.counit.functor.toFunctor) :
    (BraidedMoritaCells.braidedFusion k).ContainsBimoduleAdjunction h :=
  ⟨CenteredBimodule.IsFiniteSemisimple.of_isComposite hC hN hM ⟨h.unitBalanced,
      h.unitBalanced_universal, h.unitBalanced_left, h.unitBalanced_right⟩,
    CenteredBimodule.IsFiniteSemisimple.of_isComposite hD hM hN ⟨h.counitBalanced,
      h.counitBalanced_universal, h.counitBalanced_left, h.counitBalanced_right⟩, hη, hε⟩

end Canon
