/-
The second axiom of a monoidal homomorphism at two objects, without mates.
-/
import Canon.Lemmas.Bicategory.UnitTriangle

/-!
# (HTA2) at two objects as a triangle of squares

The axiom (HTA2) of a monoidal homomorphism at two objects, which has the mate of the right unit
cell, is equivalent to its open form: the pasting of the square of `ω` with that of `1 ⊗ γ` commutes
with the square of `δ ⊗ 1` and the two middle 2-unitors.

## Main results

* `RefinedNotions.SegalForm.hta2_iff_triangle`: the axiom at two objects in its open form.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.SegalForm

open MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  (H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit) (A B : M)

/-- (HTA2) at two objects is the relation of the pasting of the unit squares and the unit square of
`χ` with the two middle 2-unitors. -/
theorem hta2_iff_unitSquare :
    H.hta2Left MB'.twoUnitors A B = H.hta2Right MB.twoUnitors A B ↔
      LegsComm (sqVPaste (H.unitFirst A B) (sqVPaste (H.unitMiddle A B) (H.unitLast A B)))
        (unitSquare (H.χApp A B)) (MB'.twoUnitors.μFig (H.obj A) (H.obj B)).hom
        ((H.mapComp₃ _ _ _).symm ≪≫ H.map₂Iso (MB.twoUnitors.μFig A B) ≪≫ H.mapId _).hom := by
  rw [hta2Left_eq, legsComm_iff_inv, show H.hta2Right MB.twoUnitors A B =
    H.χApp A B ◁ ((H.mapComp₃ _ _ _).symm ≪≫ H.map₂Iso (MB.twoUnitors.μFig A B) ≪≫
      H.mapId _).hom ≫ (ρ_ _).hom from core_whisker_unit _]
  simp only [unitSquare, Iso.trans_inv, Iso.symm_inv]
  rw [← Category.assoc, ← Category.assoc, ← Iso.eq_comp_inv]

/-- (HTA2) at two objects without mates: the pasting of the square of `ω` with that of `1 ⊗ γ`
commutes with the square of `δ ⊗ 1` and the two middle 2-unitors. -/
theorem hta2_iff_triangle :
    H.hta2Left MB'.twoUnitors A B = H.hta2Right MB.twoUnitors A B ↔
      LegsComm (sqVPaste (H.unitMiddle A B) (H.unitLast A B)) (H.unitRight A B)
        (MB'.twoUnitors.middleApp (H.obj A) (H.obj B)).hom
        ((H.mapComp _ _).inv ≫ H.map₂ (MB.twoUnitors.middleApp A B).hom) := by
  let s := tensorator MB'.tensor (MB'.tensorUnit.rInvApp (H.obj A))
      (MB'.tensorUnit.rApp (H.obj A)) (𝟙 (H.obj B)) (𝟙 (H.obj B)) ≪≫
    MB'.tensorHomIso (MB'.tensorUnit.rCounitIso (H.obj A)) (λ_ (𝟙 (H.obj B))) ≪≫
    MB'.tensorIdIso (H.obj A) (H.obj B)
  let t := (H.mapComp (MB.tensorHom (MB.tensorUnit.rInvApp A) (𝟙 B))
      (MB.tensorHom (MB.tensorUnit.rApp A) (𝟙 B))).symm ≪≫
    H.map₂Iso (tensorator MB.tensor _ _ _ _ ≪≫
      MB.tensorHomIso (MB.tensorUnit.rCounitIso A) (λ_ (𝟙 B)) ≪≫ MB.tensorIdIso A B) ≪≫
    H.mapId _
  have hk : LegsComm (Bicategory.sqVPaste (H.unitFirst A B) (H.unitRight A B))
      (unitSquare (H.χApp A B)) s.hom t.hom := by
    have h := ((H.tensorSquare_sqVPaste A B).congr_ends (H.unitEnd A B) (H.unitEnd A B)
      (SquareComm.sqVPaste
        (conjSquare_squareComm (H.tensorSquare (H.δSquare A) (H.idSquare B)) (H.unitEnd A B)
          (Iso.refl _))
        (conjSquare_squareComm (H.tensorSquare (H.δEndSquare A) (H.idSquare B)) (Iso.refl _)
          (H.unitEnd A B)))
      (conjSquare_squareComm _ _ _)).comp (H.unitSquare_tensorSquare A B)
    simp only [s, t, Iso.trans_hom, Iso.symm_hom, TensorAssociator.tensorHomIso,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
    simp only [Category.assoc, PrelaxFunctor.map₂_comp] at h ⊢
    exact h
  have hs : (MB'.twoUnitors.μFig (H.obj A) (H.obj B)).hom =
      MB'.tensorHom (MB'.tensorUnit.rInvApp (H.obj A)) (𝟙 (H.obj B)) ◁
        (MB'.twoUnitors.middleApp (H.obj A) (H.obj B)).hom ≫ s.hom := by
    simp only [s, TwoUnitors.μFig, Iso.trans_hom, whiskerLeftIso_hom]
  have ht : ((H.mapComp₃ _ _ _).symm ≪≫ H.map₂Iso (MB.twoUnitors.μFig A B) ≪≫ H.mapId _).hom =
      H.map (MB.tensorHom (MB.tensorUnit.rInvApp A) (𝟙 B)) ◁
        ((H.mapComp _ _).inv ≫ H.map₂ (MB.twoUnitors.middleApp A B).hom) ≫ t.hom := by
    simp only [t, TwoUnitors.μFig, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      PrelaxFunctor.map₂Iso_hom, Pseudofunctor.mapComp₃, Iso.trans_inv, whiskerLeftIso_inv,
      PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Category.assoc,
      whiskerLeft_comp, Iso.inv_hom_id_assoc]
  rw [hta2_iff_unitSquare, hs, ht]
  constructor
  · intro h
    refine LegsComm.cancel_left (H.unitFirst A B) (H.rInvTensorRetract A B) ?_
    have hc := h.comp (hk.inv s t)
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hc
  · intro h
    have hc := (LegsComm.sqVPaste (LegsComm.refl (H.unitFirst A B)) h).comp hk
    simpa only [id_whiskerRight, Category.id_comp] using hc

end RefinedNotions.SegalForm
