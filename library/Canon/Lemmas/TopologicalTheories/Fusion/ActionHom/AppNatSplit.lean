/-
The square of the commutation at an identity, as three squares.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.Regular
import Canon.Lemmas.Bicategory.SerreNatId

/-!
# The square of the commutation at an identity

* `FarTopology.Fusion.actAppNat_id_inv`: the inverse square of `actApp` at an identity and a
  1-morphism is the inverse squares of the associators around an interchange.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}
  (β : Braiding MB.toTensorAssociator)

/-- The braiding square at identities beside a 1-morphism is an interchange. -/
theorem tensorNat_bNat_id (c x : B) {p q : B} (g : p ⟶ q) :
    MB.tensorNat (β.bNat (𝟙 c) (𝟙 x)) (idNat g) =
      whiskerRightIso (MB.tensorHomIso (MB.tensorIdIso c x) (Iso.refl g)) _ ≪≫
        (MB.tensorInterchange (β.bApp c x) g).symm ≪≫
        whiskerLeftIso _ (MB.tensorHomIso (MB.tensorIdIso x c).symm (Iso.refl g)) := by
  have h : (β.bNat (𝟙 c) (𝟙 x)).hom =
      (MB.tensorIdIso c x).hom ▷ β.bApp c x ≫ (λ_ (β.bApp c x)).hom ≫ (ρ_ (β.bApp c x)).inv ≫
        β.bApp c x ◁ (MB.tensorIdIso x c).inv := by
    have e := β.bNat_id c x
    rw [← cancel_epi ((MB.tensorIdIso c x).inv ▷ β.bApp c x), e]
    simp [MonoidalBicategory.FullyDualPair.sqId]
  ext
  let b := β.bApp c x
  let a₁ : (MB.tensorHom (𝟙 c) (𝟙 x) ×ₘ g : (MB.tensorObj c x, p) ⟶ (MB.tensorObj c x, q)) ⟶
      (𝟙 (MB.tensorObj c x) ×ₘ g) := (MB.tensorIdIso c x).hom ×ₘ 𝟙 g
  let a₂ : (𝟙 (MB.tensorObj x c) ×ₘ g : (MB.tensorObj x c, p) ⟶ (MB.tensorObj x c, q)) ⟶
      (MB.tensorHom (𝟙 x) (𝟙 c) ×ₘ g) := (MB.tensorIdIso x c).inv ×ₘ 𝟙 g
  let mid : (𝟙 (MB.tensorObj c x) ≫ b ×ₘ g ≫ 𝟙 q : (MB.tensorObj c x, p) ⟶
      (MB.tensorObj x c, q)) ⟶ (b ≫ 𝟙 (MB.tensorObj x c) ×ₘ 𝟙 p ≫ g) :=
    ((λ_ b).hom ≫ (ρ_ b).inv) ×ₘ ((ρ_ g).hom ≫ (λ_ g).inv)
  have e : ((β.bNat (𝟙 c) (𝟙 x)).hom ×ₘ ((ρ_ g).hom ≫ (λ_ g).inv) :
      (MB.tensorHom (𝟙 c) (𝟙 x) ×ₘ g : (MB.tensorObj c x, p) ⟶ (MB.tensorObj c x, q)) ≫
          (b ×ₘ 𝟙 q : (MB.tensorObj c x, q) ⟶ (MB.tensorObj x c, q)) ⟶
        (b ×ₘ 𝟙 p : (MB.tensorObj c x, p) ⟶ (MB.tensorObj x c, p)) ≫
          (MB.tensorHom (𝟙 x) (𝟙 c) ×ₘ g : (MB.tensorObj x c, p) ⟶ (MB.tensorObj x c, q))) =
      a₁ ▷ (b ×ₘ 𝟙 q : (MB.tensorObj c x, q) ⟶ (MB.tensorObj x c, q)) ≫ mid ≫
        (b ×ₘ 𝟙 p : (MB.tensorObj c x, p) ⟶ (MB.tensorObj x c, p)) ◁ a₂ := by
    refine Prod.ext ?_ ?_
    · exact h.trans (by simp [a₁, a₂, mid, b])
    · simp [a₁, a₂, mid]
  simp only [TensorAssociator.tensorNat, TensorAssociator.tensorInterchange, tensorator,
    TensorAssociator.tensorHomIso, idNat, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.trans_inv]
  refine (congrArg (fun t => _ ≫ MB.tensor.map₂ t ≫ _) e).trans ?_
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  erw [Category.comp_id]
  rfl

/-- **The inverse square of the commutation at an identity.** -/
theorem actAppNat_id_inv (x c : B) {p q : B} (g : p ⟶ q) :
    (actAppNat β x (𝟙 c) g).inv =
      𝟙 ((MB.assocInvApp c x p ≫ MB.tensorHom (β.bApp c x) (𝟙 p) ≫ MB.assocApp x c p) ≫
          MB.tensorHom (𝟙 x) (MB.tensorHom (𝟙 c) g)) ⊗≫
        (MB.assocInvApp c x p ≫ MB.tensorHom (β.bApp c x) (𝟙 p)) ◁
          (whiskerRightIso (MB.tensorHomIso (MB.tensorIdIso x c).symm (Iso.refl g)) _ ≪≫
            MB.assocNat (𝟙 x) (𝟙 c) g).inv ⊗≫
        (MB.assocInvApp c x p ◁ (MB.tensorInterchange (β.bApp c x) g).hom) ▷
          MB.assocApp x c q ⊗≫
        (MB.assocInvNat (𝟙 c) (𝟙 x) g ≪≫
            whiskerLeftIso _ (MB.tensorHomIso (MB.tensorIdIso c x) (Iso.refl g))).inv ▷
          (MB.tensorHom (β.bApp c x) (𝟙 q) ≫ MB.assocApp x c q) ⊗≫
        𝟙 (MB.tensorHom (𝟙 c) (MB.tensorHom (𝟙 x) g) ≫
          MB.assocInvApp c x q ≫ MB.tensorHom (β.bApp c x) (𝟙 q) ≫ MB.assocApp x c q) := by
  simp only [actAppNat, tensorNat_bNat_id, pasteNat, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

end FarTopology.Fusion

end
