/-
Naturality of the cancellations along successive 1-morphisms.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.Natural
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.JoinSplit

/-!
# The cancellations along successive 1-morphisms

In the opposite tensor product of endofunctors a tensor of two 1-morphisms acts by one after the
other. Along such legs the two cancellations by `lambda` and `mu` are natural.

* `FarTopology.Fusion.unitLeftCell_squareComm_split`,
  `FarTopology.Fusion.unitRightCell_squareComm_split`: the laws.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- An identity square is a unit square along an isomorphism of legs. -/
theorem legsComm_unitSquare {a b : Q} {u g : a ⟶ b} (κ : u ≅ g) :
    LegsComm (ρ_ u ≪≫ κ ≪≫ (λ_ g).symm) (idNat g) κ.hom (𝟙 g) := by
  simp only [LegsComm, idNat, Iso.trans_hom, Iso.symm_hom]
  bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)

/-- One after the other, starting with an identity, cancels it. -/
theorem splitAt_id {a a' : C} (f : a ⟶ a') (n : M) :
    (splitAt A f (𝟙 n)).hom =
      (A.actIdIso a n).hom ▷ A.actHom f (𝟙 n) ≫ (λ_ (A.actHom f (𝟙 n))).hom := by
  have h := A.act.map₂_left_unitor (f ×ₘ 𝟙 n : (a, n) ⟶ (a', n))
  simp only [splitAt, Iso.trans_hom, ActionData.actComp, ActionData.actHomIso,
    PrelaxFunctor.map₂Iso_hom, Iso.symm_hom, Iso.prod_hom]
  rw [unitors_equal.symm]
  erw [h]
  erw [Iso.inv_hom_id_assoc]
  rfl

/-- The section is natural at an identity by the unit of the action. -/
theorem unitSectionNat_id (n : M) :
    unitSectionNat A (𝟙 n) = λ_ (unitSection A n) ≪≫ (ρ_ (unitSection A n)).symm ≪≫
      whiskerLeftIso (unitSection A n) (A.actIdIso MC.tensorUnit.unit n).symm := by
  have hi := actBy_mapId A MC.tensorUnit.unit n
  have h : (unitSectionNat A (𝟙 n)).hom ≫
      unitSection A n ◁ ((A.actBy MC.tensorUnit.unit).mapId n).hom =
      (λ_ (unitSection A n)).hom ≫ (ρ_ (unitSection A n)).inv := by
    refine (A.unit.inv.naturality_id n).trans ?_
    exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)
  rw [hi] at h
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  exact ((Iso.eq_comp_inv (whiskerLeftIso _ (A.actIdIso MC.tensorUnit.unit n))).2 h).trans
    (Category.assoc _ _ _)

/-- The square of the section above that at an identity is that of the section. -/
theorem legsComm_sectionAbove {n n' : M} (w : n ⟶ n') :
    LegsComm (sqVPaste (unitSectionNat A w) (unitSectionNat A (𝟙 n'))) (unitSectionNat A w)
      (ρ_ w).hom (splitAt A (𝟙 MC.tensorUnit.unit) w).hom := by
  have h : LegsComm (sqVPaste (unitSectionNat A w) (unitSectionNat A (𝟙 n')))
      (unitSectionNat A w) _ _ :=
    LegsComm.comp (A.unit.inv.naturality_sqVPaste w (𝟙 n'))
      (A.unit.inv.naturality_naturality (ρ_ w).hom)
  refine h.of_eq (Category.id_comp _) ?_
  refine (congrArg (· ≫ _) (congrArg Iso.hom (A.actBy_mapComp _ w (𝟙 n')))).trans ?_
  refine (congrArg (_ ≫ ·) (A.actBy_map₂ _ (ρ_ w).hom)).trans ?_
  simp only [splitAt, ActionData.mergeRight, ActionData.actHomIso, Iso.trans_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  refine (Category.assoc _ _ _).trans (congrArg (fun z => _ ≫ z)
    ((act_map₂_pair A _ _ _ _).trans ?_))
  exact congrArg A.act.map₂ (Prod.ext (Category.comp_id _) (Category.id_comp _))

variable {a a' : C} (f : a ⟶ a') (n : M)

/-- **The left cancellation along successive 1-morphisms.** -/
theorem unitLeftCell_squareComm_split :
    SquareComm
      (pasteNat (sqVPaste (unitSectionNat A (A.actHom f (𝟙 n)))
          (unitSectionNat A (𝟙 (A.actObj a' n))))
        (pasteNat (joinNat A (𝟙 MC.tensorUnit.unit) f n)
          (A.actNat (MC.tensorUnit.lNat f) (idNat (𝟙 n)))))
      (ρ_ _ ≪≫ ρ_ (A.actHom f (𝟙 n)) ≪≫ (λ_ (A.actHom f (𝟙 n))).symm)
      (unitLeftCell A a n).hom (unitLeftCell A a' n).hom := by
  have hs := (legsComm_sectionAbove A (A.actHom f (𝟙 n))).pasteNat
    ((legsComm_joinNat A (𝟙 MC.tensorUnit.unit) f n).pasteNat
      (LegsComm.refl (A.actNat (MC.tensorUnit.lNat f) (idNat (𝟙 n)))))
  exact SquareComm.of_legsComm_iso (ρ_ _).symm (Iso.refl _)
    (LegsComm.inv (ρ_ _) (Iso.refl _) hs)
    (LegsComm.inv (ρ_ _) (Iso.refl _) (legsComm_unitSquare (ρ_ (A.actHom f (𝟙 n)))))
    (unitLeftCell_naturality A f (𝟙 n))

/-- **The middle cancellation along successive 1-morphisms.** -/
theorem unitRightCell_squareComm_split :
    SquareComm
      (pasteNat (sqVPaste ((A.actBy a).mapSquare (unitSectionNat A (𝟙 n)))
          ((actTrans A f).naturality (unitSection A n)).symm)
        (pasteNat (joinNat A f (𝟙 MC.tensorUnit.unit) n)
          (A.actNat (MC.tensorUnit.rNat f) (idNat (𝟙 n)))))
      (ρ_ _ ≪≫ splitAt A f (𝟙 n) ≪≫ (λ_ (A.actHom f (𝟙 n))).symm)
      (unitRightCell A a n).hom (unitRightCell A a' n).hom := by
  have hs := (legsComm_actSlide A f (unitSectionNat A (𝟙 n))).pasteNat
    ((legsComm_joinNat A f (𝟙 MC.tensorUnit.unit) n).pasteNat
      (LegsComm.refl (A.actNat (MC.tensorUnit.rNat f) (idNat (𝟙 n)))))
  exact SquareComm.of_legsComm_iso (splitAt A f (𝟙 n)).symm (Iso.refl _)
    (LegsComm.inv (splitAt A f (𝟙 n)) (Iso.refl _) hs)
    (LegsComm.inv (splitAt A f (𝟙 n)) (Iso.refl _) (legsComm_unitSquare (splitAt A f (𝟙 n))))
    (unitRightCell_naturality A f (𝟙 n))

end FarTopology.Fusion

end
