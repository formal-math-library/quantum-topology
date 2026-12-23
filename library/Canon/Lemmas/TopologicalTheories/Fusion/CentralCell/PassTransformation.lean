/-
Passing a 1-morphism commutes with module transformations.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.Cell

/-!
# Passing a 1-morphism and module transformations

* `FarTopology.Fusion.passNat_transformation`: passing `f` through the source and through the
  target of a module transformation agree along its comparisons.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

/-- A prism rotated along two of its faces. -/
theorem core_prism {D : Type u₂} [Bicategory.{w₂, v₂} D] {a a' b b' c c' : D} {af : a ⟶ a'}
    {ag : b ⟶ b'} {Tf : c ⟶ c'} {u : a ⟶ b} {u' : a' ⟶ b'} {p : a ⟶ c} {p' : a' ⟶ c'}
    {d d' : D} {t : c ⟶ d} {t' : c' ⟶ d'} {Tg : d ⟶ d'}
    {r : b ⟶ d} {r' : b' ⟶ d'} (K : p ≫ t ≅ u ≫ r) (K' : p' ≫ t' ≅ u' ≫ r')
    (Q : af ≫ u' ≅ u ≫ ag) (Pg : ag ≫ r' ≅ r ≫ Tg) (Pf : af ≫ p' ≅ p ≫ Tf)
    (L : Tf ≫ t' ≅ t ≫ Tg)
    (h : af ◁ K'.hom ≫ (pasteNat Q Pg).hom = (pasteNat Pf L).hom ≫ K.hom ▷ Tg) :
    u ◁ Pg.hom ≫ (pasteNat K.symm L.symm).hom =
      (pasteNat Q.symm K'.symm).hom ≫ Pf.hom ▷ t' := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom] at h ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ Q.inv ▷ r' ⊗≫ af ◁ K'.inv ⊗≫ Pf.hom ▷ t' ⊗≫ p ◁ (L.hom ≫ L.inv) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, Bicategory.whiskerLeft_id]; bicategory
    _ = 𝟙 _ ⊗≫ Q.inv ▷ r' ⊗≫ af ◁ K'.inv ⊗≫ Pf.hom ▷ t' ⊗≫ p ◁ L.hom ⊗≫
          (K.hom ≫ K.inv) ▷ Tg ⊗≫ p ◁ L.inv ⊗≫ 𝟙 _ := by
      rw [K.hom_inv_id, id_whiskerRight]; bicategory
    _ = 𝟙 _ ⊗≫ Q.inv ▷ r' ⊗≫ af ◁ K'.inv ⊗≫ (((α_ _ _ _).inv ≫ Pf.hom ▷ t' ≫ (α_ _ _ _).hom ≫
            p ◁ L.hom ≫ (α_ _ _ _).inv) ≫ K.hom ▷ Tg) ⊗≫ K.inv ▷ Tg ⊗≫ p ◁ L.inv ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ Q.inv ▷ r' ⊗≫ af ◁ (K'.inv ≫ K'.hom) ⊗≫ Q.hom ▷ r' ⊗≫ u ◁ Pg.hom ⊗≫
          K.inv ▷ Tg ⊗≫ p ◁ L.inv ⊗≫ 𝟙 _ := by
      rw [← h]; bicategory
    _ = 𝟙 _ ⊗≫ (Q.inv ≫ Q.hom) ▷ r' ⊗≫ u ◁ Pg.hom ⊗≫
          K.inv ▷ Tg ⊗≫ p ◁ L.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F G : ModuleTwoFunctor A B}

/-- **Passing a 1-morphism commutes with a module transformation.** -/
theorem passNat_transformation (θ : ModuleTwoFunctor.Transformation F G) {c c' : C}
    (f : c ⟶ c') (m : M) :
    B.actHom (𝟙 c) (θ.trans.app m) ◁ (passNat G f m).hom ≫
        (pasteNat (θ.comparison c m).symm (θ.trans.naturality (A.actHom f (𝟙 m))).symm).hom =
      (pasteNat ((actTrans B f).naturality (θ.trans.app m)) (θ.comparison c' m).symm).hom ≫
        (passNat F f m).hom ▷ θ.trans.app (A.actObj c' m) := by
  have hF : LegsComm (F.χNat f (𝟙 m)) (passNat F f m)
      (B.actHomIso (Iso.refl f) (F.toPseudofunctor.mapId m)).hom
      (Iso.refl (F.map (A.actHom f (𝟙 m)))).hom := by
    simp [LegsComm, passNat]
  have hG : LegsComm (G.χNat f (𝟙 m)) (passNat G f m)
      (B.actHomIso (Iso.refl f) (G.toPseudofunctor.mapId m)).hom
      (Iso.refl (G.map (A.actHom f (𝟙 m)))).hom := by
    simp [LegsComm, passNat]
  have hθ : LegsComm (θ.trans.naturality (𝟙 m)) (idNat (θ.trans.app m)).symm
      (F.toPseudofunctor.mapId m).hom (G.toPseudofunctor.mapId m).hom := by
    simp [LegsComm, idNat, θ.trans.naturality_id m]
  have h0 : SquareComm (pasteNat (F.χNat f (𝟙 m)) (θ.trans.naturality (A.actHom f (𝟙 m))))
      (pasteNat (B.actNat (idNat f) (θ.trans.naturality (𝟙 m))) (G.χNat f (𝟙 m)))
      (θ.comparison c m).hom (θ.comparison c' m).hom :=
    θ.comparison_naturality f (𝟙 m)
  have hL : LegsComm (θ.trans.naturality (A.actHom f (𝟙 m)))
      (θ.trans.naturality (A.actHom f (𝟙 m))) (𝟙 _) (Iso.refl _).hom := LegsComm.refl _
  have h := h0.of_legsComm_iso (B.actHomIso (Iso.refl f) (F.toPseudofunctor.mapId m))
    (Iso.refl (G.map (A.actHom f (𝟙 m)))) (hF.pasteNat hL)
    ((actNat_legsComm₂ (B := B) (idNat f) _ _ hθ).pasteNat hG)
  refine (core_prism (θ.comparison c m) (θ.comparison c' m)
    (B.actNat (idNat f) (idNat (θ.trans.app m)).symm) (passNat G f m) (passNat F f m)
    (θ.trans.naturality (A.actHom f (𝟙 m))) h).trans
      (congrArg (fun Q => (pasteNat Q (θ.comparison c' m).symm).hom ≫ _) ?_)
  rw [actTrans_naturality]
  ext
  simp only [ActionData.actNat, ActionData.actHomIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
  rfl

end FarTopology.Fusion

end
