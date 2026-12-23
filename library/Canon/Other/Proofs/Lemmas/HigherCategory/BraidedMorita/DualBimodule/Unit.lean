import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Unit
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.DualBimodule.Basic

/-!
# The unit of the dual bimodule

The right actions of the target algebra on a centred bimodule form a functor of centred bimodules
from the identity bimodule into the endofunctors of the bimodule.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Proposition 3.2.1.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular TensorCatBimodule.isBilinearAction
  TensorCat.preservesColimits_actionLeft TensorCat.preservesColimits_actionRight
  TensorCat.preservesColimits_actionRight'
  PresentableLinearCategory.hasColimitsOfSize TensorCatBimodule.preservesColimits_left
  TensorCatBimodule.preservesColimits_right TensorCatBimodule.preservesColimits_right'

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, v + 1} k}
  {C D : CentralAlgebra A B}

/-- The right actions of the objects of the target, as a functor of centred bimodules from the
identity bimodule into the endofunctors. -/
noncomputable def CenteredBimodule.toEndomorphisms (M : CenteredBimodule C D)
    [LocallySmall.{v} (CocontinuousModuleFunctor k C.carrier M.carrier M.carrier)]
    [IsLocallyPresentable.{v}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier M.carrier))] :
    CenteredBimodule.Hom D.identityBimodule M.endomorphisms where
  functor := CocontinuousModuleFunctor.unitBimoduleFunctor k C.carrier D.carrier M.carrier
  preservesColimits :=
    CocontinuousModuleFunctor.preservesColimits_unitFunctor k C.carrier D.carrier M.carrier
  centered_left := CocontinuousModuleFunctor.unitBimoduleFunctor_isCentered M.centeredLeft
  centered_right := CocontinuousModuleFunctor.unitBimoduleFunctor_isCentered M.centeredRight

end Canon
