/-
The image of a balanced pseudomonoid under the constant homomorphism at the unit category.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.PseudomonoidImage
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.Homomorphism

/-!
# The cells of a constant pseudomonoid at the unit category

Cells on the unit category that are identities at the pure tensors of the object `1` satisfy the
equations of a braided pseudomonoid.  The image of a balanced pseudomonoid under the constant
homomorphism consists of such cells.

* `ShortProofs.TuraevViroConstant.pentagonLaw_of_eqAlong`, `triangleLaw_of_eqAlong`,
  `hexagonLaw_of_eqAlong`, `hexagonLaw'_of_eqAlong`: the equations.
* `ShortProofs.TuraevViroConstant.eqAlong_constMapAssoc`, `eqAlong_constMapLeftUnit`,
  `eqAlong_constMapRightUnit`, `eqAlong_constMapBraid`: the cells of the image.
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

section Laws

variable {k : Type} [Field k] [IsAlgClosed k]
  {m : (assocData.{0, v, u} k).tensorObj (unitCat.{v, u} k) (unitCat k) ⟶ unitCat k}
  {e : unitCat.{v, u} k ⟶ unitCat.{v, u} k}
  {α : (assocData.{0, v, u} k).tensorHom m (𝟙 (unitCat k)) ≫ m ≅
    (assocData k).assocApp (unitCat k) (unitCat k) (unitCat k) ≫
      (assocData k).tensorHom (𝟙 (unitCat k)) m ≫ m}
  {l : (assocData.{0, v, u} k).tensorHom e (𝟙 (unitCat k)) ≫ m ≅ (tensorUnit k).lApp (unitCat k)}
  {r : (assocData.{0, v, u} k).tensorHom (𝟙 (unitCat k)) e ≫ m ≅ (tensorUnit k).rApp (unitCat k)}
  {c : m ≅ (deligneBraided.{v, u} k).braiding.bApp (unitCat k) (unitCat k) ≫ m}

/-- An associator that is the identity at `(1 ⊠ 1) ⊠ 1` satisfies the pentagon equation. -/
theorem pentagonLaw_of_eqAlong (hm : MapsTo m (onePoint₂ k) (onePoint k))
    (hα : EqAlong (tens (onePoint₂ k) (onePoint k)) α.hom) :
    Pseudomonoid.PentagonLaw (S := assocData.{0, v, u} k) pentagonator m α := by
  delta Pseudomonoid.PentagonLaw TensorAssociator.tensorRightIso₂₃ TensorAssociator.tensorLeftIso₂₃
    TensorAssociator.tensorInterchange₂ TensorAssociator.tensorInterchange
    TensorAssociator.tensorCompRight TensorAssociator.tensorCompLeft
  dsimp only [assocData_tensorHom, assocData_assocApp, assocData_assocNat, pentagonator_app,
    tensor_map, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  refine EqAlong.ext (denseOnePoint₄ k) ?_ ?_ <;>
  repeat' first
    | with_reducible exact hα
    | with_reducible exact eqAlong_id _ _
    | with_reducible exact eqAlong_refl _ _
    | with_reducible exact eqAlong_associator _ _ _ _
    | with_reducible exact eqAlong_associator_inv _ _ _ _
    | with_reducible exact eqAlong_leftUnitor _ _
    | with_reducible exact eqAlong_leftUnitor_inv _ _
    | with_reducible exact eqAlong_rightUnitor _ _
    | with_reducible exact eqAlong_rightUnitor_inv _ _
    | with_reducible exact eqAlong_tensorIdIso _ _
    | with_reducible exact eqAlong_tensorator _ _ _ _ _ _
    | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
    | with_reducible exact eqAlong_pentagonCell _ _ _ _
    | with_reducible apply eqAlong_tensorHomIso
    | with_reducible apply EqAlong.trans
    | with_reducible apply EqAlong.whiskerLeftIso
    | with_reducible apply EqAlong.symm
    | with_reducible apply EqAlong.inv
    | with_reducible apply EqAlong.comp
    | with_reducible apply EqAlong.whiskerLeft
    | with_reducible apply EqAlong.whiskerRight

/-- An associator and unitors that are identities at the pure tensors of `1` satisfy the triangle
equation. -/
theorem triangleLaw_of_eqAlong (he : MapsTo e (onePoint k) (onePoint k))
    (hα : EqAlong (tens (onePoint₂ k) (onePoint k)) α.hom)
    (hl : EqAlong (onePoint₂ k) l.hom) (hr : EqAlong (onePoint₂ k) r.hom) :
    Pseudomonoid.TriangleLaw (S := assocData.{0, v, u} k) (twoUnitors.{v, u} k) m e α l r := by
  delta Pseudomonoid.TriangleLaw TensorAssociator.tensorCompRight TensorAssociator.tensorCompLeft
  dsimp only [assocData_tensorHom, assocData_assocApp, assocData_assocNat, tensorUnit_unit,
    twoUnitors, TwoUnitors.ofInverse_middleApp, tensor_map, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  refine EqAlong.ext (denseOnePoint₃ k) ?_ ?_ <;>
  repeat' first
    | with_reducible exact hα
    | with_reducible exact hl
    | with_reducible exact hr
    | with_reducible exact eqAlong_id _ _
    | with_reducible exact eqAlong_refl _ _
    | with_reducible exact eqAlong_associator _ _ _ _
    | with_reducible exact eqAlong_associator_inv _ _ _ _
    | with_reducible exact eqAlong_leftUnitor _ _
    | with_reducible exact eqAlong_middleTriangle _ _
    | with_reducible exact eqAlong_tensorator _ _ _ _ _ _
    | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
    | with_reducible apply eqAlong_tensorHomIso
    | with_reducible apply EqAlong.trans
    | with_reducible apply EqAlong.symm
    | with_reducible apply EqAlong.inv
    | with_reducible apply EqAlong.comp
    | with_reducible apply EqAlong.whiskerLeft
    | with_reducible apply EqAlong.whiskerRight

/-- An associator and a braiding that are identities at the pure tensors of `1` satisfy the first
hexagon equation. -/
theorem hexagonLaw_of_eqAlong (hm : MapsTo m (onePoint₂ k) (onePoint k))
    (hα : EqAlong (tens (onePoint₂ k) (onePoint k)) α.hom)
    (hc : EqAlong (onePoint₂ k) c.hom) :
    BalancedPseudomonoid.HexagonLaw (deligneBraided.{v, u} k).hexagonators m α c := by
  delta BalancedPseudomonoid.HexagonLaw TensorAssociator.tensorCompRight
    TensorAssociator.tensorCompLeft
  dsimp only [deligneBraided, symmetricStructure, assocData_tensorHom, assocData_assocApp,
    braiding_bApp, braiding_bNat, hexagonators_hexR, tensor_map, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (denseOnePoint₃ k) ?_ ?_ <;>
  repeat' first
    | with_reducible exact hα
    | with_reducible exact hc
    | with_reducible exact eqAlong_id _ _
    | with_reducible exact eqAlong_refl _ _
    | with_reducible exact eqAlong_associator _ _ _ _
    | with_reducible exact eqAlong_associator_inv _ _ _ _
    | with_reducible exact eqAlong_leftUnitor _ _
    | with_reducible exact eqAlong_tensorator _ _ _ _ _ _
    | with_reducible exact eqAlong_braidNatIso _ _ _ _
    | with_reducible exact eqAlong_hexagonR _ _ _
    | with_reducible apply eqAlong_tensorHomIso
    | with_reducible apply EqAlong.symm
    | with_reducible apply EqAlong.inv
    | with_reducible apply EqAlong.comp
    | with_reducible apply EqAlong.whiskerLeft
    | with_reducible apply EqAlong.whiskerRight

/-- An associator and a braiding that are identities at the pure tensors of `1` satisfy the second
hexagon equation. -/
theorem hexagonLaw'_of_eqAlong (hm : MapsTo m (onePoint₂ k) (onePoint k))
    (hα : EqAlong (tens (onePoint₂ k) (onePoint k)) α.hom)
    (hc : EqAlong (onePoint₂ k) c.hom) :
    BalancedPseudomonoid.HexagonLaw' (deligneBraided.{v, u} k).hexagonators m α c := by
  delta BalancedPseudomonoid.HexagonLaw' Pseudomonoid.assocInv TensorAssociator.tensorCompRight
    TensorAssociator.tensorCompLeft
  dsimp only [deligneBraided, symmetricStructure, assocData_tensorHom, assocData_assocInvApp,
    braiding_bApp, braiding_bNat, hexagonators_hexS, tensor_map, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  refine EqAlong.ext (denseOnePoint₃' k) ?_ ?_ <;>
  repeat' first
    | with_reducible exact hα
    | with_reducible exact hc
    | with_reducible exact eqAlong_id _ _
    | with_reducible exact eqAlong_refl _ _
    | with_reducible exact eqAlong_associator _ _ _ _
    | with_reducible exact eqAlong_associator_inv _ _ _ _
    | with_reducible exact eqAlong_leftUnitor _ _
    | with_reducible exact eqAlong_leftUnitor_inv _ _
    | with_reducible exact eqAlong_tensorator _ _ _ _ _ _
    | with_reducible exact eqAlong_assocCounitIso _ _ _
    | with_reducible exact eqAlong_braidNatIso _ _ _ _
    | with_reducible exact eqAlong_hexagonS _ _ _
    | with_reducible apply eqAlong_tensorHomIso
    | with_reducible apply EqAlong.symm
    | with_reducible apply EqAlong.inv
    | with_reducible apply EqAlong.comp
    | with_reducible apply EqAlong.whiskerLeft
    | with_reducible apply EqAlong.whiskerRight

end Laws

variable (k : Type) [Field k] [IsAlgClosed k] {M : SymMonBicat.{w₁, v₁, u₁}}
  (P : BalancedPseudomonoid M)

/-- The associator of the image under the constant homomorphism is the identity at
`(1 ⊠ 1) ⊠ 1`. -/
theorem eqAlong_constMapAssoc :
    EqAlong (tens (onePoint₂.{v, u} k) (onePoint k))
      (TensorComparison.mapAssoc (C' := monoidalBicategory.{v, u} k)
        (constChiHom.{w₁, v₁, u₁, v, u} k M) P.toPseudomonoid
        fun _ _ _ => constOmegaCell k).hom := by
  delta TensorComparison.mapAssoc mapMulLeft mapMulRight mapMul χNatLeft χNatRight ωFig
    TensorAssociator.tensorCompRight TensorAssociator.tensorCompLeft bicategoricalIsoComp
    constChiHom constSource constTarget constPseudofunctor Pseudofunctor.comp Pseudofunctor.prod
    PrelaxFunctor.comp χApp χNat tensorComparisonNat Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso
    Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
  dsimp only [monoidalBicategory, assocData_tensorHom, assocData_assocApp, tensor_map,
    BicategoricalCoherence.iso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | with_reducible exact eqAlong_id _ _
    | with_reducible exact eqAlong_refl _ _
    | with_reducible exact eqAlong_associator _ _ _ _
    | with_reducible exact eqAlong_associator_inv _ _ _ _
    | with_reducible exact eqAlong_leftUnitor _ _
    | with_reducible exact eqAlong_leftUnitor_inv _ _
    | with_reducible exact eqAlong_constChiCell k
    | with_reducible exact eqAlong_constOmegaCell k
    | with_reducible exact eqAlong_tensorator _ _ _ _ _ _
    | with_reducible apply eqAlong_tensorHomIso
    | with_reducible apply EqAlong.trans
    | with_reducible apply EqAlong.whiskerLeftIso
    | with_reducible apply EqAlong.whiskerRightIso
    | with_reducible apply EqAlong.symm
    | with_reducible apply EqAlong.inv
    | with_reducible apply EqAlong.comp
    | with_reducible apply EqAlong.whiskerLeft
    | with_reducible apply EqAlong.whiskerRight

/-- The left unitor of the image under the constant homomorphism is the identity at `1 ⊠ 1`. -/
theorem eqAlong_constMapLeftUnit :
    EqAlong (onePoint₂.{v, u} k)
      (TensorComparison.mapLeftUnit (C' := monoidalBicategory.{v, u} k)
        (constChiHom.{w₁, v₁, u₁, v, u} k M) P.toPseudomonoid (ι := 𝟙 (unitCat.{v, u} k))
        fun _ => constGammaCell k).hom := by
  delta TensorComparison.mapLeftUnit mapMulLeft mapMul χNatRight γFig
    TensorAssociator.tensorCompRight bicategoricalIsoComp
    constChiHom constSource constTarget constPseudofunctor Pseudofunctor.comp Pseudofunctor.prod
    PrelaxFunctor.comp χApp χNat tensorComparisonNat PrelaxFunctor.map₂Iso Functor.mapIso
    PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
  dsimp only [monoidalBicategory, assocData_tensorHom, tensorUnit_unit, tensor_map,
    BicategoricalCoherence.iso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | with_reducible exact eqAlong_id _ _
    | with_reducible exact eqAlong_refl _ _
    | with_reducible exact eqAlong_associator _ _ _ _
    | with_reducible exact eqAlong_associator_inv _ _ _ _
    | with_reducible exact eqAlong_leftUnitor _ _
    | with_reducible exact eqAlong_constChiCell k
    | with_reducible exact eqAlong_constGammaCell k
    | with_reducible exact eqAlong_tensorator _ _ _ _ _ _
    | with_reducible apply eqAlong_tensorHomIso
    | with_reducible apply EqAlong.symm
    | with_reducible apply EqAlong.inv
    | with_reducible apply EqAlong.comp
    | with_reducible apply EqAlong.whiskerLeft
    | with_reducible apply EqAlong.whiskerRight

/-- The right unitor of the image under the constant homomorphism is the identity at `1 ⊠ 1`. -/
theorem eqAlong_constMapRightUnit :
    EqAlong (onePoint₂.{v, u} k)
      (TensorComparison.mapRightUnit (C' := monoidalBicategory.{v, u} k)
        (constChiHom.{w₁, v₁, u₁, v, u} k M) P.toPseudomonoid (ι := 𝟙 (unitCat.{v, u} k))
        fun _ => constDeltaCell k).hom := by
  delta TensorComparison.mapRightUnit mapMulRight mapMul χNatLeft
    TensorAssociator.tensorCompLeft bicategoricalIsoComp
    constChiHom constSource constTarget constPseudofunctor Pseudofunctor.comp Pseudofunctor.prod
    PrelaxFunctor.comp χApp χNat tensorComparisonNat PrelaxFunctor.map₂Iso Functor.mapIso
    PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
  dsimp only [monoidalBicategory, assocData_tensorHom, tensorUnit_unit, tensor_map,
    BicategoricalCoherence.iso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | with_reducible exact eqAlong_id _ _
    | with_reducible exact eqAlong_refl _ _
    | with_reducible exact eqAlong_associator _ _ _ _
    | with_reducible exact eqAlong_associator_inv _ _ _ _
    | with_reducible exact eqAlong_leftUnitor _ _
    | with_reducible exact eqAlong_constChiCell k
    | with_reducible exact eqAlong_constDeltaCell k
    | with_reducible exact eqAlong_tensorator _ _ _ _ _ _
    | with_reducible apply eqAlong_tensorHomIso
    | with_reducible apply EqAlong.symm
    | with_reducible apply EqAlong.inv
    | with_reducible apply EqAlong.comp
    | with_reducible apply EqAlong.whiskerLeft
    | with_reducible apply EqAlong.whiskerRight

/-- The braiding of the image under the constant homomorphism is the identity at `1 ⊠ 1`. -/
theorem eqAlong_constMapBraid :
    EqAlong (onePoint₂.{v, u} k)
      (TensorComparison.mapBraid (C' := monoidalBicategory.{v, u} k)
        (Br := M.sylleptic.toBraidedMonoidalBicategory) (Br' := deligneBraided.{v, u} k)
        (constChiHom.{w₁, v₁, u₁, v, u} k M) (fun _ _ => constBraidCell k) P.braid).hom := by
  dsimp only [deligneBraided, symmetricStructure]
  delta TensorComparison.mapBraid constChiHom constSource constTarget constPseudofunctor
    Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp PrelaxFunctor.map₂Iso
    Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
  dsimp only [monoidalBicategory, braiding_bApp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  repeat' first
    | with_reducible exact eqAlong_id _ _
    | with_reducible exact eqAlong_associator _ _ _ _
    | with_reducible exact eqAlong_associator_inv _ _ _ _
    | with_reducible exact eqAlong_leftUnitor_inv _ _
    | with_reducible exact eqAlong_constBraidCell k
    | with_reducible apply EqAlong.inv
    | with_reducible apply EqAlong.comp
    | with_reducible apply EqAlong.whiskerLeft
    | with_reducible apply EqAlong.whiskerRight

end ShortProofs.TuraevViroConstant
