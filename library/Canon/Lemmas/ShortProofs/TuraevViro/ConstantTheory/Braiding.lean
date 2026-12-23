/-
The braiding axioms of the constant homomorphism at the unit category.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.Chi

/-!
# The braiding cell of the constant homomorphism

* `ShortProofs.TuraevViroConstant.constBraid_natural`: the braiding cell is natural.
* `ShortProofs.TuraevViroConstant.const_bha1`, `const_bha2`, `const_sha1`: the axioms it satisfies.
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

/-- The braided structure of the Deligne product, unbundled. -/
abbrev deligneBraided : BraidedMonoidalBicategory (assocData.{0, v, u} k) pentagonator
    pentagonator_associahedron (tensorUnit k) (twoUnitors k) :=
  (symmetricStructure k (tensorUnit k) (twoUnitors k)).toBraidedMonoidalBicategory

/-- The braiding cell is natural. -/
theorem constBraid_natural :
    BraidingCellNatural (Br := M.sylleptic.toBraidedMonoidalBicategory)
      (Br' := deligneBraided.{v, u} k) (constChiHom.{w₁, v₁, u₁, v, u} k M)
      (fun _ _ => constBraidCell k) :=
  fun _ _ => by
    dsimp only [deligneBraided, symmetricStructure]
    delta constChiHom constSource constTarget constPseudofunctor tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only [assocData_tensorHom, braiding_bApp, braiding_bNat, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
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
      | with_reducible exact eqAlong_constBraidCell k
      | with_reducible exact eqAlong_idNat _ _
      | with_reducible exact eqAlong_tensorIdIso _ _
      | with_reducible exact eqAlong_tensorComp _ _ _ _ _ _
      | with_reducible exact eqAlong_tensorator _ _ _ _ _ _
      | with_reducible exact eqAlong_braidNatIso _ _ _ _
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

/-- The axiom (BHA1) of the constant homomorphism. -/
theorem const_bha1 (A B C : M.carrier) :
    (bha1a (Br := M.sylleptic.toBraidedMonoidalBicategory) (Br' := deligneBraided.{v, u} k)
      (constChiHom.{w₁, v₁, u₁, v, u} k M) (fun _ _ _ => constOmegaCell k)
      (fun _ _ => constBraidCell k) A B C).hom =
    (bha1b (Br := M.sylleptic.toBraidedMonoidalBicategory) (Br' := deligneBraided.{v, u} k)
      (constChiHom.{w₁, v₁, u₁, v, u} k M) (fun _ _ _ => constOmegaCell k)
      (fun _ _ => constBraidCell k) A B C).hom := by
    dsimp only [deligneBraided, symmetricStructure]
    delta bha1a bha1b constChiHom constSource constTarget constPseudofunctor tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only [assocData_tensorHom, assocData_assocApp, braiding_bApp, braiding_bNat,
      hexagonators_hexR, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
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
      | with_reducible exact eqAlong_constBraidCell k
      | with_reducible exact eqAlong_idNat _ _
      | with_reducible exact eqAlong_tensorIdIso _ _
      | with_reducible exact eqAlong_tensorComp _ _ _ _ _ _
      | with_reducible exact eqAlong_tensorator _ _ _ _ _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_braidNatIso _ _ _ _
      | with_reducible exact eqAlong_hexagonR _ _ _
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

set_option maxHeartbeats 400000 in
/-- The axiom (BHA2) of the constant homomorphism. -/
theorem const_bha2 (A B C : M.carrier) :
    (bha2a (Br := M.sylleptic.toBraidedMonoidalBicategory) (Br' := deligneBraided.{v, u} k)
      (constChiHom.{w₁, v₁, u₁, v, u} k M) (fun _ _ _ => constOmegaCell k)
      (fun _ _ => constBraidCell k) A B C).hom =
    (bha2b (Br := M.sylleptic.toBraidedMonoidalBicategory) (Br' := deligneBraided.{v, u} k)
      (constChiHom.{w₁, v₁, u₁, v, u} k M) (fun _ _ _ => constOmegaCell k)
      (fun _ _ => constBraidCell k) A B C).hom := by
    dsimp only [deligneBraided, symmetricStructure]
    delta bha2a bha2b ωStar constChiHom constSource constTarget constPseudofunctor
      tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only [assocData_tensorHom, assocData_assocInvApp, braiding_bApp, braiding_bNat,
      hexagonators_hexS, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    refine EqAlong.ext (denseOnePoint₃' k) ?_ ?_ <;>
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
      | with_reducible exact eqAlong_constBraidCell k
      | with_reducible exact eqAlong_idNat _ _
      | with_reducible exact eqAlong_tensorIdIso _ _
      | with_reducible exact eqAlong_tensorComp _ _ _ _ _ _
      | with_reducible exact eqAlong_tensorator _ _ _ _ _ _
      | with_reducible exact eqAlong_assocUnitIso _ _ _
      | with_reducible exact eqAlong_assocCounitIso _ _ _
      | with_reducible exact eqAlong_assocNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_assocInvNatIso _ _ _ _ _ _
      | with_reducible exact eqAlong_braidNatIso _ _ _ _
      | with_reducible exact eqAlong_hexagonS _ _ _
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

/-- The sylleptic structure of the Deligne product, unbundled. -/
abbrev deligneSylleptic : SyllepticMonoidalBicategory (assocData.{0, v, u} k) pentagonator
    pentagonator_associahedron (tensorUnit k) (twoUnitors k) :=
  (symmetricStructure k (tensorUnit k) (twoUnitors k)).toSyllepticMonoidalBicategory

/-- The axiom (SHA1) of the constant homomorphism. -/
theorem const_sha1 :
    SyllepsisCompatible (Sy := M.sylleptic) (Sy' := deligneSylleptic.{v, u} k)
      (χ := constChiHom.{w₁, v₁, u₁, v, u} k M) (fun _ _ => constBraidCell k) :=
  fun _ _ => by
    dsimp only [deligneSylleptic, symmetricStructure, Syllepsis.fullTwistIso, syllepsis]
    delta constChiHom constSource constTarget constPseudofunctor tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only [braiding_bApp, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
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
      | with_reducible exact eqAlong_constBraidCell k
      | with_reducible exact eqAlong_idNat _ _
      | with_reducible exact eqAlong_syllepsisCell _ _
      | with_reducible exact eqAlong_bCounitIso _ _
      | with_reducible exact eqAlong_braidNatIso _ _ _ _
      | with_reducible apply eqAlong_pasteNat
      | with_reducible apply eqAlong_tensorNat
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
