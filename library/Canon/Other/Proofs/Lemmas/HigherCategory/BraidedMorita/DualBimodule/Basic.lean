import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Centering
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleActions

/-!
# The centred bimodule of module functors

For centred bimodules `M` from `C` to `D` and `L` from `C` to `E`, the cocontinuous `C`-module
functors from `M` to `L`, with small spaces of morphisms, form a centred bimodule from `D` to `E`
as soon as they form a locally presentable category. For `L` the identity bimodule of `C` this is
the dual of `M`, and for `L` equal to `M` its endofunctors.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Proposition 5.19; Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*,
Proposition 3.2.1.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

variable {k : Type w} [CommRing k]

/-- The left action on a bimodule over tensor categories is bilinear. -/
theorem TensorCatBimodule.isBilinearAction {C D : TensorCat.{w, v, u} k}
    (M : TensorCatBimodule C D) : IsBilinearAction k C.carrier M.carrier where
  add_actionHomLeft _ _ m :=
    have := (M.isCocontinuousLinear_left' m).additive
    (MonoidalLeftAction.actionRight C.carrier m).map_add
  smul_actionHomLeft r _ _ f m :=
    have := (M.isCocontinuousLinear_left' m).linear
    (MonoidalLeftAction.actionRight C.carrier m).map_smul r f
  actionHomRight_add c _ _ _ _ :=
    have := (M.isCocontinuousLinear_left c).additive
    (MonoidalLeftAction.actionLeft M.carrier c).map_add
  actionHomRight_smul r c _ _ f :=
    have := (M.isCocontinuousLinear_left c).linear
    (MonoidalLeftAction.actionLeft M.carrier c).map_smul r f

/-- A presentable linear category has all small colimits. -/
theorem PresentableLinearCategory.hasColimitsOfSize (P : PresentableLinearCategory.{w, v, u} k) :
    HasColimitsOfSize.{v, v} P.carrier :=
  have := P.isLocallyPresentable
  let ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} P.carrier
  IsCardinalLocallyPresentable.toHasColimitsOfSize κ

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular

namespace TensorCat

variable (C : TensorCat.{w, v, u} k)

/-- The tensor product of a tensor category is a bilinear action on itself. -/
theorem isBilinearAction : IsBilinearAction k C.carrier C.carrier :=
  C.regularBimodule.isBilinearAction

/-- Acting from the left on itself by an object preserves colimits. -/
theorem preservesColimits_actionLeft (c : C.carrier) :
    PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft C.carrier c) :=
  C.regularBimodule.preservesColimits_left c

/-- Acting from the right on itself by an object preserves colimits. -/
theorem preservesColimits_actionRight (c : C.carrier) :
    PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight C.carrier c) :=
  C.regularBimodule.preservesColimits_right c

/-- Acting from the right on a fixed object of itself preserves colimits. -/
theorem preservesColimits_actionRight' (c : C.carrier) :
    PreservesColimitsOfSize.{v, v}
      (MonoidalRightAction.actionLeft C.carrier c : C.carrier ⥤ C.carrier) :=
  C.regularBimodule.preservesColimits_right' c

end TensorCat

attribute [local instance] TensorCatBimodule.isBilinearAction TensorCat.isBilinearAction
  TensorCat.preservesColimits_actionLeft TensorCat.preservesColimits_actionRight
  TensorCat.preservesColimits_actionRight'
  PresentableLinearCategory.hasColimitsOfSize TensorCatBimodule.preservesColimits_left
  TensorCatBimodule.preservesColimits_right TensorCatBimodule.preservesColimits_right'

variable {A B : BraidedTensorCat.{w, v, v + 1} k} {C D E : CentralAlgebra A B}

/-- The centred bimodule of module functors between two centred bimodules with the same source. -/
noncomputable def CenteredBimodule.moduleFunctors (M : CenteredBimodule C D)
    (L : CenteredBimodule C E)
    [LocallySmall.{v} (CocontinuousModuleFunctor k C.carrier M.carrier L.carrier)]
    [IsLocallyPresentable.{v}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier L.carrier))] :
    CenteredBimodule D E where
  carrier := ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier L.carrier)
  preservesColimits_left d := CocontinuousModuleFunctor.preservesColimits_precomp_left d
  preservesColimits_left' X := CocontinuousModuleFunctor.preservesColimits_precomp_right X
  preservesColimits_right e := CocontinuousModuleFunctor.preservesColimits_postcomp_right e
  preservesColimits_right' X := CocontinuousModuleFunctor.preservesColimits_postcomp_left X
  centeredLeft := CocontinuousModuleFunctor.centredStructure M.centeredLeft L.centeredLeft
  centeredRight := CocontinuousModuleFunctor.centredStructure M.centeredRight L.centeredRight

/-- The dual of a centred bimodule: the module functors into the identity bimodule of its
source. -/
noncomputable def CenteredBimodule.dual (M : CenteredBimodule C D)
    [hs : LocallySmall.{v} (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)]
    [hp : IsLocallyPresentable.{v}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier))] :
    CenteredBimodule D C :=
  @CenteredBimodule.moduleFunctors _ _ _ _ _ _ _ M C.identityBimodule hs hp

/-- The endofunctors of a centred bimodule, as a centred bimodule from its target to itself. -/
noncomputable def CenteredBimodule.endomorphisms (M : CenteredBimodule C D)
    [LocallySmall.{v} (CocontinuousModuleFunctor k C.carrier M.carrier M.carrier)]
    [IsLocallyPresentable.{v}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier M.carrier))] :
    CenteredBimodule D D :=
  M.moduleFunctors M

end Canon
