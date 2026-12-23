import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.TensorBimodule
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.DualBimodule.FiniteSemisimple

/-!
# Composites with the dual bimodule

The dual of a centred bimodule `M` from `C` to `D`, composed over `C` with a finite semisimple
centred bimodule `L` from `C` to `E`, is the centred bimodule of module functors from `M` to `L`.
In particular the dual composed with `M` is the bimodule of endofunctors of `M`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Proposition 5.19; Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Proposition 7.11.1.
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
  {C D E : CentralAlgebra A B}

/-- The dual of `M` composed with `L` is the bimodule of module functors from `M` to `L`, by
`φ, l ↦ φ · ⊙ₗ l`. -/
noncomputable def CenteredBimodule.dualComposition (M : CenteredBimodule C D)
    (L : CenteredBimodule C E)
    [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)]
    [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier L.carrier)]
    [IsLocallyPresentable.{w}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier))]
    [IsLocallyPresentable.{w}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier L.carrier))]
    (hC : C.IsMultifusion) (hL : L.IsFiniteSemisimple) :
    VerticalComposition M.dual L (M.moduleFunctors L) where
  toBimoduleBalancedFunctor := CocontinuousModuleFunctor.tensorBimoduleBalanced
    L.isCocontinuousLinear_left' L.isCocontinuousLinear_left
  universal := by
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
    obtain ⟨g, U, adj, -, hU, _, hsplit⟩ :=
      exists_splitGenerator (k := k) L.isCocontinuousLinear_left' L.isCocontinuousLinear_left
    exact CocontinuousModuleFunctor.isBalancedDeligneKellyProduct_tensor adj hU
      L.isCocontinuousLinear_left' L.isCocontinuousLinear_left hr hl hsplit
  centeredLeft := CocontinuousModuleFunctor.tensorBimoduleBalanced_carriesCentering
    L.isCocontinuousLinear_left' L.isCocontinuousLinear_left M.centeredLeft L.centeredLeft
  centeredRight := CocontinuousModuleFunctor.tensorBimoduleBalanced_carriesCentering
    L.isCocontinuousLinear_left' L.isCocontinuousLinear_left M.centeredRight L.centeredRight

end Canon
