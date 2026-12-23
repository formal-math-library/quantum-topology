/-
The section of the unit under the action of the unit object, joined and cancelled.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.Natural
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.Comparison
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairTrans
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.UnitEquation
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.FreeMap
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.AssocCube
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Unitor
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Whisker

/-!
# The section of the unit is inverse to joining with the unit

The transformation `x ▷ m ⟶ (x ⊗ I) ▷ m ⟶ x ▷ m` after the image of the section of the unit is
the identity, by the middle triangle.

* `FarTopology.Fusion.unitJoinIso`: the invertible modification.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)

/-- The action of the right unitor on the square of the join is that of its naturality. -/
theorem assocInvIdNat_paste_rApp (c : C) {m m' : M} (x : m ⟶ m') :
    pasteNat (assocInvIdNat A c MC.tensorUnit.unit x)
        ((actTrans A (MC.tensorUnit.rApp c)).naturality x) =
      pasteNat (actInvNat A (𝟙 c) (𝟙 MC.tensorUnit.unit) x)
        (A.actNat (MC.tensorUnit.rNat (𝟙 c)) (idNat x)) := by
  have hr : whiskerRightIso (MC.tensorIdIso c MC.tensorUnit.unit) (MC.tensorUnit.rApp c) ≪≫
      (idNat (MC.tensorUnit.rApp c)).symm = MC.tensorUnit.rNat (𝟙 c) := by
    ext
    rw [Iso.trans_hom, ← ModuleTwoFunctor.rNat_id]
    simp
  have hf := A.toActionData.actNat_firstLeg (MC.tensorIdIso c MC.tensorUnit.unit)
    (idNat (MC.tensorUnit.rApp c)).symm (idNat x)
  rw [hr] at hf
  refine Eq.trans (congrArg (pasteNat _) (actTrans_naturality A (MC.tensorUnit.rApp c) x)) ?_
  refine Eq.trans (congrArg (pasteNat _) ?_) ((pasteNat_conj_middle (actInvNat A (𝟙 c)
    (𝟙 MC.tensorUnit.unit) x) (A.actHomIso (MC.tensorIdIso c MC.tensorUnit.unit) (Iso.refl x))
    (A.actNat (MC.tensorUnit.rNat (𝟙 c)) (idNat x))))
  ext
  have hfh := congrArg Iso.hom hf
  simp only [Iso.trans_hom, whiskerRightIso_hom] at hfh
  exact ((congrArg (fun z => _ ≫ z) hfh.symm).trans (inv_hom_whiskerRight_assoc _ _ _)).symm

/-- The transformation `I ▷ (I ▷ m) ⟶ (I ⊗ I) ▷ m ⟶ I ▷ m`. -/
abbrev unitJoin :
    (A.actBy MC.tensorUnit.unit).comp (A.actBy MC.tensorUnit.unit) ⟶
      A.actBy MC.tensorUnit.unit :=
  pairTrans A MC.tensorUnit.unit MC.tensorUnit.unit ≫
    actTrans A (MC.tensorUnit.rApp MC.tensorUnit.unit)

/-- The image of the section of the unit. -/
abbrev unitSectionImage :
    (Pseudofunctor.id M).comp (A.actBy MC.tensorUnit.unit) ⟶
      (A.actBy MC.tensorUnit.unit).comp (A.actBy MC.tensorUnit.unit) :=
  Pseudofunctor.StrongTrans.postWhisker A.unit.inv (A.actBy MC.tensorUnit.unit)

/-- **The section is inverse to joining with the unit.** -/
def unitJoinIso :
    unitSectionImage A ≫ unitJoin A ≅
      HigherFusion.leftUnitTrans (A.actBy MC.tensorUnit.unit) :=
  Pseudofunctor.StrongTrans.isoMk (fun m => unitRightCell A MC.tensorUnit.unit m)
    fun {m m'} x => by
      have h := unitRightCell_naturality A (𝟙 MC.tensorUnit.unit) x
      have h₁ : (unitSectionImage A).naturality x =
          A.actNat (idNat (𝟙 MC.tensorUnit.unit)) (unitSectionNat A x) := by
        rw [idNat_id_eq_refl, actNat_refl_eq_mapSquare]
        rfl
      rw [← h₁] at h
      erw [← assocInvIdNat_paste_rApp] at h
      have hn : (unitSectionImage A ≫ unitJoin A).naturality x =
          pasteNat ((unitSectionImage A).naturality x)
            (pasteNat (assocInvIdNat A MC.tensorUnit.unit MC.tensorUnit.unit x)
              ((actTrans A (MC.tensorUnit.rApp MC.tensorUnit.unit)).naturality x)) := by
        rw [naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat]
        rfl
      rw [hn]
      exact h

end FarTopology.Fusion

end
