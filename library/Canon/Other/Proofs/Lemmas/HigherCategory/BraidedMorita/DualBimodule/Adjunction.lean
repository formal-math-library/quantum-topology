import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.CompositionZigzag
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.EvaluationZigzag
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.DualBimodule.Compact
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.DualBimodule.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.DualBimodule.Counit

/-!
# The dual is a left adjoint

In characteristic zero, the dual of a finite semisimple centred bimodule between multifusion
algebras is a left adjoint of it, by finite semisimple data.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Proposition 5.19; Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*,
Proposition 3.2.1.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular TensorCatBimodule.isBilinearAction
  PresentableLinearCategory.hasColimitsOfSize TensorCatBimodule.preservesColimits_left
  TensorCatBimodule.preservesColimits_right TensorCatBimodule.preservesColimits_right'
  TensorCat.isBilinearAction TensorCat.preservesColimits_actionLeft
  TensorCat.preservesColimits_actionRight TensorCat.preservesColimits_actionRight'

variable {k : Type w} [Field k] [CharZero k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C D : CentralAlgebra A B}

omit [CharZero k] in
/-- A counit extending evaluation makes the zigzag at the bimodule trivial. -/
theorem VerticalComposition.exists_rightZigzag {M : CenteredBimodule C D} {Q : CenteredBimodule C C}
    [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)]
    [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier M.carrier)]
    [IsLocallyPresentable.{w}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier))]
    [IsLocallyPresentable.{w}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier M.carrier))]
    (V : VerticalComposition M M.dual Q) (U : VerticalComposition M.dual M M.endomorphisms)
    (hU : U.toBimoduleBalancedFunctor = CocontinuousModuleFunctor.tensorBimoduleBalanced
      M.isCocontinuousLinear_left' M.isCocontinuousLinear_left)
    (X : BimoduleExtension V.toBimoduleBalancedFunctor
      (CocontinuousModuleFunctor.evalBimoduleBalanced k C.carrier D.carrier C.carrier M.carrier
        C.carrier)) :
    ∃ z : BimoduleZigzagRightData U.toBimoduleBalancedFunctor V.toBimoduleBalancedFunctor
        M.toEndomorphisms.functor X.G, IsCocontinuousBilinear k z.ext.toFunctor := by
  rw [hU]
  exact ⟨CocontinuousModuleFunctor.evalZigzag.{w, w, w + 1} (C := C.carrier) (D := D.carrier)
    (M := M.carrier) (Q := Q.carrier) M.isCocontinuousLinear_left' M.isCocontinuousLinear_left X,
    CocontinuousModuleFunctor.isCocontinuousBilinear_evalShrink⟩

omit [CharZero k] in
/-- A counit extending evaluation makes the zigzag at the dual trivial. -/
theorem VerticalComposition.exists_leftZigzag {M : CenteredBimodule C D} {Q : CenteredBimodule C C}
    [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)]
    [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier M.carrier)]
    [IsLocallyPresentable.{w}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier))]
    [IsLocallyPresentable.{w}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier M.carrier))]
    (V : VerticalComposition M M.dual Q) (U : VerticalComposition M.dual M M.endomorphisms)
    (hU : U.toBimoduleBalancedFunctor = CocontinuousModuleFunctor.tensorBimoduleBalanced
      M.isCocontinuousLinear_left' M.isCocontinuousLinear_left)
    (X : BimoduleExtension V.toBimoduleBalancedFunctor
      (CocontinuousModuleFunctor.evalBimoduleBalanced k C.carrier D.carrier C.carrier M.carrier
        C.carrier)) :
    ∃ z : BimoduleZigzagLeftData U.toBimoduleBalancedFunctor V.toBimoduleBalancedFunctor
        M.toEndomorphisms.functor X.G, IsCocontinuousBilinear k z.ext.toFunctor := by
  rw [hU]
  exact ⟨CocontinuousModuleFunctor.compZigzag.{w, w, w + 1} (C := C.carrier) (D := D.carrier)
    (M := M.carrier) (Q := Q.carrier) M.isCocontinuousLinear_left' M.isCocontinuousLinear_left X,
    CocontinuousModuleFunctor.isCocontinuousBilinear_compShrink⟩

/-- In characteristic zero the dual of a finite semisimple bimodule between multifusion algebras
is a left adjoint of it, by finite semisimple data. -/
theorem CenteredBimodule.IsFiniteSemisimple.exists_adjunction_dual {M : CenteredBimodule C D}
    [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)]
    [IsLocallyPresentable.{w}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier))]
    (hM : M.IsFiniteSemisimple) (hC : C.IsMultifusion) (hD : D.IsMultifusion) :
    ∃ h : CenteredBimoduleAdjunction M.dual M,
      (BraidedMoritaCells.braidedFusion k).ContainsBimoduleAdjunction h := by
  have := hM.locallySmall hC M.carrier
  have := hM.isLocallyPresentable_moduleFunctors hM hC
  obtain ⟨Q, V, hV, hl, hr⟩ := CenteredBimodule.exists_isComposite M M.dual
  let W : VerticalComposition M M.dual Q := ⟨V, hV, hl, hr⟩
  obtain ⟨ε, X, hX⟩ := W.exists_dualCounit
  let U := M.dualComposition M hC hM
  let h : CenteredBimoduleAdjunction M.dual M :=
    { unitTarget := M.endomorphisms
      counitSource := Q
      unitBalanced := U.toBimoduleBalancedFunctor
      unitBalanced_universal := U.universal
      unitBalanced_left := U.centeredLeft
      unitBalanced_right := U.centeredRight
      counitBalanced := V
      counitBalanced_universal := hV
      counitBalanced_left := hl
      counitBalanced_right := hr
      unit := M.toEndomorphisms
      counit := ε
      left_triangle := hX ▸ W.exists_leftZigzag U rfl X
      right_triangle := hX ▸ W.exists_rightZigzag U rfl X }
  refine ⟨h, h.containsBimoduleAdjunction_braidedFusion hC hD hM (hM.dual hC)
    (hM.isCompactPreserving_toEndomorphisms hC hD) ?_⟩
  have hε : PreservesColimitsOfSize.{w, w} X.G.toFunctor := hX ▸ ε.preservesColimits
  exact hX ▸ X.isCompactPreserving_dualCounit hε hC hD hM

/-- In characteristic zero a finite semisimple bimodule between multifusion algebras has a left
adjoint by finite semisimple data. -/
theorem CenteredBimodule.IsFiniteSemisimple.exists_left_adjoint {M : CenteredBimodule C D}
    (hM : M.IsFiniteSemisimple) (hC : C.IsMultifusion) (hD : D.IsMultifusion) :
    ∃ (N : CenteredBimodule D C) (h : CenteredBimoduleAdjunction N M),
      (BraidedMoritaCells.braidedFusion k).bimodule N ∧
        (BraidedMoritaCells.braidedFusion k).ContainsBimoduleAdjunction h := by
  have := hM.locallySmall hC C.carrier
  have := hM.isLocallyPresentable_dual hC
  obtain ⟨h, hh⟩ := hM.exists_adjunction_dual hC hD
  exact ⟨M.dual, h, hM.dual hC, hh⟩

end Canon
