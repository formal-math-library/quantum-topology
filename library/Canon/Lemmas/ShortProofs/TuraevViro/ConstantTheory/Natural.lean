/-
The cells of the constant homomorphism are natural.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.Chi

/-!
# Naturality of the cells of the constant homomorphism

* `ShortProofs.TuraevViroConstant.constOmega_natural`: the associativity cell is natural.
* `ShortProofs.TuraevViroConstant.constGamma_natural`, `constDelta_natural`: the unit cells are
  natural.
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

variable (k : Type) [Field k] [IsAlgClosed k] {M : SymMonBicat.{w₁, v₁, u₁}}

/-- The associativity cell is natural. -/
theorem constOmega_natural :
    AssocCellNatural (S' := assocData.{0, v, u} k) (constChiHom.{w₁, v₁, u₁, v, u} k M)
      (fun _ _ _ => constOmegaCell k) :=
  fun _ _ _ => by
    delta constChiHom constSource constTarget constPseudofunctor tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only [assocData_tensorHom, assocData_assocApp, assocData_assocNat, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    refine EqAlong.ext (denseOnePoint₃ k) ?_ ?_ <;>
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
      | with_reducible exact eqAlong_constOmegaCell k
      | with_reducible exact eqAlong_idNat _ _
      | with_reducible exact eqAlong_tensorIdIso _ _
      | with_reducible exact eqAlong_tensorComp _ _ _ _ _ _
      | with_reducible exact eqAlong_tensorator _ _ _ _ _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible apply eqAlong_pasteNat
      | with_reducible apply eqAlong_tensorNat
      | with_reducible apply eqAlong_tensorHomIso
      | with_reducible apply EqAlong.trans
      | with_reducible apply EqAlong.whiskerLeftIso
      | with_reducible apply EqAlong.whiskerRightIso
      | with_reducible apply EqAlong.tensorHom₂
      | with_reducible apply EqAlong.symm
      | with_reducible apply EqAlong.inv
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight

/-- The left unit cell is natural. -/
theorem constGamma_natural :
    LeftUnitCellNatural (S' := assocData.{0, v, u} k) (U := M.monoidal.tensorUnit)
      (U' := tensorUnit.{v, u} k) (constChiHom.{w₁, v₁, u₁, v, u} k M) (𝟙 (unitCat.{v, u} k))
      (fun _ => constGammaCell k) :=
  fun _ => by
    delta constChiHom constSource constTarget constPseudofunctor tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only [assocData_tensorHom, tensorUnit_unit, tensorUnit_lNat, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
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
      | with_reducible exact eqAlong_constGammaCell k
      | with_reducible exact eqAlong_idNat _ _
      | with_reducible exact eqAlong_tensorIdIso _ _
      | with_reducible exact eqAlong_tensorComp _ _ _ _ _ _
      | with_reducible exact eqAlong_tensorator _ _ _ _ _ _
      | with_reducible exact eqAlong_leftNatIso _ _
      | with_reducible apply eqAlong_pasteNat
      | with_reducible apply eqAlong_tensorNat
      | with_reducible apply eqAlong_tensorHomIso
      | with_reducible apply EqAlong.trans
      | with_reducible apply EqAlong.whiskerLeftIso
      | with_reducible apply EqAlong.whiskerRightIso
      | with_reducible apply EqAlong.tensorHom₂
      | with_reducible apply EqAlong.symm
      | with_reducible apply EqAlong.inv
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight

/-- The right unit cell is natural. -/
theorem constDelta_natural :
    RightUnitCellNatural (S' := assocData.{0, v, u} k) (U := M.monoidal.tensorUnit)
      (U' := tensorUnit.{v, u} k) (constChiHom.{w₁, v₁, u₁, v, u} k M) (𝟙 (unitCat.{v, u} k))
      (fun _ => constDeltaCell k) :=
  fun _ => by
    delta constChiHom constSource constTarget constPseudofunctor tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only [assocData_tensorHom, tensorUnit_unit, tensorUnit_rNat, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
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
      | with_reducible exact eqAlong_constDeltaCell k
      | with_reducible exact eqAlong_idNat _ _
      | with_reducible exact eqAlong_tensorIdIso _ _
      | with_reducible exact eqAlong_tensorComp _ _ _ _ _ _
      | with_reducible exact eqAlong_tensorator _ _ _ _ _ _
      | with_reducible exact eqAlong_rightNatIso _ _
      | with_reducible apply eqAlong_pasteNat
      | with_reducible apply eqAlong_tensorNat
      | with_reducible apply eqAlong_tensorHomIso
      | with_reducible apply EqAlong.trans
      | with_reducible apply EqAlong.whiskerLeftIso
      | with_reducible apply EqAlong.whiskerRightIso
      | with_reducible apply EqAlong.tensorHom₂
      | with_reducible apply EqAlong.symm
      | with_reducible apply EqAlong.inv
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight

end ShortProofs.TuraevViroConstant
