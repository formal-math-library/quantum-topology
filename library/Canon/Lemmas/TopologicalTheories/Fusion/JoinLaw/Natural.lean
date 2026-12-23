/-
Naturality of joining three in the point.
-/
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.Comparison
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.JoinNatural
import Canon.Lemmas.TopologicalTheories.Fusion.CentreCellClosure
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.LiftLaw
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.LiftNatural
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ActionSquares

/-!
# Joining three is natural in the point

Joining three at three identities, with the unit legs read as identities, is a modification in
the point.

* `FarTopology.Fusion.squareComm_joinCell_id`: the law.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M) (x y z : C)

variable {x y z} {m m' : M} (g : m ⟶ m')

/-- The associator acting at identities is the naturality of its action. -/
theorem legsComm_actNat_assocNat_id :
    LegsComm (A.actNat (MC.assocNat (𝟙 x) (𝟙 y) (𝟙 z)) (idNat g))
      ((actTrans A (MC.assocApp x y z)).naturality g)
      (A.actHomIso (MC.tensorHomIso (MC.tensorIdIso x y) (Iso.refl (𝟙 z)) ≪≫
        MC.tensorIdIso (MC.tensorObj x y) z) (Iso.refl g)).hom
      (A.actHomIso (MC.tensorHomIso (Iso.refl (𝟙 x)) (MC.tensorIdIso y z) ≪≫
        MC.tensorIdIso x (MC.tensorObj y z)) (Iso.refl g)).hom := by
  rw [actTrans_naturality, actNat_eq_mapSquare, actNat_eq_mapSquare]
  exact A.act.mapSquare_legsComm
    (Prod.ext (legsComm_assocNat_id (S := MC.toTensorAssociator) x y z) (LegsComm.refl (idNat g)))

/-- Inverse associativities at a unit constraint on the left. -/
theorem legsComm_actInvNat_idLeft :
    LegsComm (actInvNat A (MC.tensorHom (𝟙 x) (𝟙 y)) (𝟙 z) g)
      (assocInvIdNat A (MC.tensorObj x y) z g)
      (A.actHomIso (MC.tensorIdIso x y) (Iso.refl (A.actHom (𝟙 z) g))).hom
      (A.actHomIso (MC.tensorHomIso (MC.tensorIdIso x y) (Iso.refl (𝟙 z)) ≪≫
        MC.tensorIdIso (MC.tensorObj x y) z) (Iso.refl g)).hom := by
  have h := A.assoc.inv.naturality_naturality
    (a := ((MC.tensorObj x y, z), m)) (b := ((MC.tensorObj x y, z), m'))
    (f := (MC.tensorHom (𝟙 x) (𝟙 y) ×ₘ 𝟙 z) ×ₘ g)
    (g := (𝟙 (MC.tensorObj x y) ×ₘ 𝟙 z) ×ₘ g)
    (((MC.tensorIdIso x y).hom ×ₘ 𝟙 (𝟙 z)) ×ₘ 𝟙 g)
  refine LegsComm.of_eq
    (LegsComm.comp h (legsComm_assocInvIdNat (B := A) (MC.tensorObj x y) z g)) ?_ ?_
  · exact (Category.comp_id _).trans (congrArg A.act.map₂ (Prod.ext rfl (A.act.map₂_id _)))
  · exact (A.act.map₂_comp _ _).symm.trans
      (congrArg A.act.map₂ (Prod.ext rfl (Category.comp_id _)))

/-- Inverse associativities at a unit constraint on the right. -/
theorem legsComm_actInvNat_idRight :
    LegsComm (actInvNat A (𝟙 x) (MC.tensorHom (𝟙 y) (𝟙 z)) g)
      (assocInvIdNat A x (MC.tensorObj y z) g)
      (A.actHomIso (Iso.refl (𝟙 x)) (A.actHomIso (MC.tensorIdIso y z) (Iso.refl g))).hom
      (A.actHomIso (MC.tensorHomIso (Iso.refl (𝟙 x)) (MC.tensorIdIso y z) ≪≫
        MC.tensorIdIso x (MC.tensorObj y z)) (Iso.refl g)).hom := by
  have h := A.assoc.inv.naturality_naturality
    (a := ((x, MC.tensorObj y z), m)) (b := ((x, MC.tensorObj y z), m'))
    (f := (𝟙 x ×ₘ MC.tensorHom (𝟙 y) (𝟙 z)) ×ₘ g)
    (g := (𝟙 x ×ₘ 𝟙 (MC.tensorObj y z)) ×ₘ g)
    ((𝟙 (𝟙 x) ×ₘ (MC.tensorIdIso y z).hom) ×ₘ 𝟙 g)
  refine LegsComm.of_eq
    (LegsComm.comp h (legsComm_assocInvIdNat (B := A) x (MC.tensorObj y z) g)) ?_ ?_
  · exact Category.comp_id _
  · exact (A.act.map₂_comp _ _).symm.trans
      (congrArg A.act.map₂ (Prod.ext rfl (Category.comp_id _)))

variable (x y z)

/-- **Joining three is natural in the point.** -/
theorem squareComm_joinCell_id :
    SquareComm
      (pasteNat (assocInvIdNat A x y (A.actHom (𝟙 z) g))
        (pasteNat (assocInvIdNat A (MC.tensorObj x y) z g)
          ((actTrans A (MC.assocApp x y z)).naturality g)))
      (pasteNat ((A.actBy x).mapSquare (assocInvIdNat A y z g))
        (assocInvIdNat A x (MC.tensorObj y z) g))
      (joinCell A x y z m).hom (joinCell A x y z m').hom := by
  have h₁ := (legsComm_assocInvIdNat (B := A) x y (A.actHom (𝟙 z) g)).pasteNat
    ((legsComm_actInvNat_idLeft A (x := x) (y := y) (z := z) g).pasteNat
      (legsComm_actNat_assocNat_id A (x := x) (y := y) (z := z) g))
  have e : (A.actBy x).mapSquare (assocInvIdNat A y z g) =
      A.actNat (idNat (𝟙 x)) (assocInvIdNat A y z g) :=
    HigherFusion.ModuleTwoCategory.actBy_mapSquare A x _
  have h₂ : LegsComm (A.actNat (idNat (𝟙 x)) (actInvNat A (𝟙 y) (𝟙 z) g))
      ((A.actBy x).mapSquare (assocInvIdNat A y z g))
      (𝟙 _) (A.actHomIso (Iso.refl (𝟙 x))
        (A.actHomIso (MC.tensorIdIso y z) (Iso.refl g))).hom := by
    refine legsComm_of_eq_squares ?_ (actNat_eq_mapSquare A _ _).symm
      ((actNat_eq_mapSquare A _ _).symm.trans e.symm)
    refine LegsComm.of_eq (A.act.mapSquare_legsComm (s := (𝟙 (𝟙 x) ×ₘ 𝟙 _))
      (t := (𝟙 (𝟙 x) ×ₘ (A.actHomIso (MC.tensorIdIso y z) (Iso.refl g)).hom)) ?_)
      (A.act.map₂_id _) rfl
    exact Prod.ext (LegsComm.refl (idNat (𝟙 x))) (legsComm_assocInvIdNat (B := A) y z g)
  exact SquareComm.of_legsComm_iso (Iso.refl _) _ h₁
    (h₂.pasteNat (legsComm_actInvNat_idRight A (x := x) (y := y) (z := z) g))
    (joinCell_squareComm A (𝟙 x) (𝟙 y) (𝟙 z) g)

end FarTopology.Fusion

end
