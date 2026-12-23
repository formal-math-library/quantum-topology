/-
The coherence axioms of the constant homomorphism at the unit category.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.Chi

/-!
# The coherence axioms of the constant homomorphism

* `ShortProofs.TuraevViroConstant.eqAlong_μFig`: the closed middle 2-unitor is the identity at
  `1 ⊠ 1`.
* `ShortProofs.TuraevViroConstant.const_hta1`, `const_hta2`: the axioms of associativity and unit
  cells.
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

theorem tensorUnit_rInvApp (A : FinSemisimpleLinCat.{0, v, u} k) :
    (tensorUnit.{v, u} k).rInvApp A = rightInvHom A := rfl

variable {k} in
/-- The counit of the right unitor is the identity along every family. -/
theorem eqAlong_rCounitIso {A : FinSemisimpleLinCat.{0, v, u} k} (P : Single.{v, u} ⥤ A.carrier) :
    EqAlong P ((tensorUnit.{v, u} k).rCounitIso A).hom :=
  eqAlong_rightCounit P

/-- The closed middle 2-unitor of the unit category is the identity at `1 ⊠ 1`. -/
theorem eqAlong_μFig :
    EqAlong (onePoint₂.{v, u} k)
      ((twoUnitors.{v, u} k).μFig (unitCat.{v, u} k) (unitCat.{v, u} k)).hom := by
  delta TwoUnitors.μFig
  dsimp only [twoUnitors, TwoUnitors.ofInverse_middleApp, assocData_tensorHom, tensorUnit_rInvApp,
    Iso.trans_hom, whiskerLeftIso_hom]
  repeat' first
    | with_reducible exact eqAlong_id _ _
    | with_reducible exact eqAlong_refl _ _
    | with_reducible exact eqAlong_associator _ _ _ _
    | with_reducible exact eqAlong_associator_inv _ _ _ _
    | with_reducible exact eqAlong_leftUnitor _ _
    | with_reducible exact eqAlong_leftUnitor_inv _ _
    | with_reducible exact eqAlong_rightUnitor _ _
    | with_reducible exact eqAlong_rightUnitor_inv _ _
    | with_reducible exact eqAlong_rCounitIso _
    | with_reducible exact eqAlong_middleTriangle _ _
    | with_reducible exact eqAlong_tensorIdIso _ _
    | with_reducible exact eqAlong_tensorator _ _ _ _ _ _
    | with_reducible apply eqAlong_tensorHomIso
    | with_reducible apply EqAlong.comp
    | with_reducible apply EqAlong.whiskerLeft

set_option maxHeartbeats 600000 in
/-- The axiom (HTA1) of the constant homomorphism. -/
theorem const_hta1 :
    HTA1 (S' := assocData.{0, v, u} k) (constChiHom.{w₁, v₁, u₁, v, u} k M)
      (fun _ _ _ => constOmegaCell k) M.monoidal.pentagonator pentagonator :=
  fun _ _ _ _ => by
    delta hta1Left hta1Right hta1Source hta1Target ωFig TensorAssociator.tensorIso33
      constChiHom constSource constTarget constPseudofunctor tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only [assocData_tensorHom, assocData_assocApp, assocData_assocNat, pentagonator_app,
      tensor_map, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    refine EqAlong.ext (denseOnePoint₄ k) ?_ ?_ <;>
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
      | with_reducible exact eqAlong_pentagonCell _ _ _ _
      | with_reducible apply eqAlong_tensorIso3
      | with_reducible apply eqAlong_tensorLeftIso3
      | with_reducible apply eqAlong_tensorRightIso3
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

/-- The axiom (HTA2) of the constant homomorphism. -/
theorem const_hta2 :
    HTA2 (S' := assocData.{0, v, u} k) (U := M.monoidal.tensorUnit)
      (U' := tensorUnit.{v, u} k) (constChiHom.{w₁, v₁, u₁, v, u} k M) (𝟙 (unitCat.{v, u} k))
      (fun _ _ _ => constOmegaCell k) (fun _ => constGammaCell k) (fun _ => constDeltaCell k)
      M.monoidal.twoUnitors (twoUnitors.{v, u} k) :=
  fun _ _ => by
    delta hta2Left hta2Right hta2Source ωFig γFig δFig TensorAssociator.tensorIso33
      TensorAssociator.tensorIso13 constChiHom constSource constTarget constPseudofunctor
      tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only [assocData_tensorHom, assocData_assocApp, assocData_assocNat, tensorUnit_unit,
      tensorUnit_rInvApp, tensor_map, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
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
      | with_reducible exact eqAlong_μFig k
      | with_reducible exact eqAlong_rCounitIso _
      | with_reducible exact eqAlong_constChiCell k
      | with_reducible exact eqAlong_constOmegaCell k
      | with_reducible exact eqAlong_constGammaCell k
      | with_reducible exact eqAlong_constDeltaCell k
      | with_reducible exact eqAlong_idNat _ _
      | with_reducible exact eqAlong_tensorIdIso _ _
      | with_reducible exact eqAlong_tensorComp _ _ _ _ _ _
      | with_reducible exact eqAlong_tensorator _ _ _ _ _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible apply eqAlong_tensorIso3
      | with_reducible apply eqAlong_tensorLeftIso3
      | with_reducible apply eqAlong_tensorRightIso3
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
