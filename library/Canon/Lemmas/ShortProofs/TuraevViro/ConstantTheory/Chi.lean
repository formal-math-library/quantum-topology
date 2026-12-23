/-
The comparison of the constant homomorphism at the unit category of the Deligne product.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.Cells

/-!
# The comparison of the constant homomorphism

The left unitor `1 ⊠ 1 ↦ 1` as a transformation from the product of two constant pseudofunctors
to the constant pseudofunctor, and its inverse.

* `ShortProofs.TuraevViroConstant.constChiHom`: this transformation.
* `ShortProofs.TuraevViroConstant.constChiInv`: its inverse.
-/

universe w₁ v₁ u₁ v u

open CategoryTheory Bicategory Limits TensorCat TensorComparison
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans
open CategoryTheory.FinSemisimpleLinCat
open CategoryTheory.FinSemisimpleLinCat.Deligne hiding unitCat one Line isLinearDense_one denseLeft
  pureLeft
open BordismPresentation.DeligneUnit

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ShortProofs.TuraevViroConstant

variable (k : Type) [Field k] [IsAlgClosed k] (M : SymMonBicat.{w₁, v₁, u₁})

/-- The comparison `1 ⊠ 1 ↦ 1`. -/
def constChiHom :
    constSource.{w₁, v₁, u₁, v, u} k M ⟶ constTarget.{w₁, v₁, u₁, v, u} k M where
  app _ := leftHom (unitCat.{v, u} k)
  naturality _ := constChiCell k
  naturality_naturality _ := by
    delta constSource constTarget
    delta constPseudofunctor Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp
      PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp
      Prefunctor.comp Function.comp assocData tensor
    dsimp only
    refine EqAlong.ext (denseOnePoint₂ k) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_constChiCell k
      | with_reducible apply EqAlong.tensorHom₂
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
  naturality_id _ := by
    delta constSource constTarget
    delta constPseudofunctor Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp
      PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp
      Prefunctor.comp Function.comp assocData tensor
    dsimp only [Iso.prod_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom]
    refine EqAlong.ext (denseOnePoint₂ k) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_constChiCell k
      | with_reducible exact eqAlong_tensorId _ _
      | with_reducible apply EqAlong.tensorHom₂
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
  naturality_comp _ _ := by
    delta constSource constTarget
    delta constPseudofunctor Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp
      PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp
      Prefunctor.comp Function.comp assocData tensor
    dsimp only [Iso.prod_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom]
    refine EqAlong.ext (denseOnePoint₂ k) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_constChiCell k
      | with_reducible exact eqAlong_tensorComp _ _ _ _ _ _
      | with_reducible apply EqAlong.tensorHom₂
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight

/-- The inverse comparison `1 ↦ 1 ⊠ 1`. -/
def constChiInv :
    constTarget.{w₁, v₁, u₁, v, u} k M ⟶ constSource.{w₁, v₁, u₁, v, u} k M where
  app _ := leftInvHom (unitCat.{v, u} k)
  naturality _ := constChiInvCell k
  naturality_naturality _ := by
    delta constSource constTarget
    delta constPseudofunctor Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp
      PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp
      Prefunctor.comp Function.comp assocData tensor
    dsimp only
    refine EqAlong.ext (denseOnePoint k) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_constChiInvCell k
      | with_reducible apply EqAlong.tensorHom₂
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
  naturality_id _ := by
    delta constSource constTarget
    delta constPseudofunctor Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp
      PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp
      Prefunctor.comp Function.comp assocData tensor
    dsimp only [Iso.prod_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom]
    refine EqAlong.ext (denseOnePoint k) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_constChiInvCell k
      | with_reducible exact eqAlong_tensorId _ _
      | with_reducible apply EqAlong.tensorHom₂
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
  naturality_comp _ _ := by
    delta constSource constTarget
    delta constPseudofunctor Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp
      PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp
      Prefunctor.comp Function.comp assocData tensor
    dsimp only [Iso.prod_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom]
    refine EqAlong.ext (denseOnePoint k) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_constChiInvCell k
      | with_reducible exact eqAlong_tensorComp _ _ _ _ _ _
      | with_reducible apply EqAlong.tensorHom₂
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight

end ShortProofs.TuraevViroConstant
