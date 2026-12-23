/-
The equation of passing as a pasting of cells.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.Lemmas.Bicategory.OverCell
import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# The equation of passing, over plain cells

An associativity cell lying over another between pasted squares gives the equation of a module
transformation between two composites, both written out.

* `FarTopology.Fusion.core_passAssoc`: the equation.
* `FarTopology.Fusion.core_passAssoc'`: the equation for composite cells.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

noncomputable section

namespace FarTopology.Fusion

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {R : Type u₂} [Bicategory.{w₂, v₂} R] (G : R ⥤ᵖ D)

set_option maxHeartbeats 1000000 in
-- Eleven cells are cancelled one at a time.
/-- **The equation of passing**, over plain cells. -/
theorem core_passAssoc {R₀ R₁ R₂ R₃ R₄ : R} {gC : R₀ ⟶ R₁} {gP : R₁ ⟶ R₂} {gQ : R₀ ⟶ R₃}
    {gB : R₃ ⟶ R₄} {gA : R₄ ⟶ R₂} {o o₁ o₂ o₃ o₄ w₁ w₂ q₁ q₂ k₁ k₂ p₁ p₂ : D}
    {tC : o ⟶ o₁} {a₁ : o₁ ⟶ o₂} {a₀ : o ⟶ o₃} {tB : o₃ ⟶ o₄} {tA₀ : o₄ ⟶ o₂}
    {pC : o₁ ⟶ w₁} {qC : w₁ ⟶ G.obj R₁} {a₁' : w₁ ⟶ w₂} {qD : w₂ ⟶ G.obj R₂}
    {E : o₂ ⟶ w₂} {pB : o₂ ⟶ k₁} {pA : k₁ ⟶ w₂} {uB : o₄ ⟶ k₂} {tA : k₂ ⟶ k₁}
    {S₁ : o₃ ⟶ k₂} {sA : k₂ ⟶ p₂} {rA : p₂ ⟶ G.obj R₄} {sC : o ⟶ q₁} {rC : q₁ ⟶ G.obj R₀}
    {a₀' : q₁ ⟶ q₂} {V : o₃ ⟶ q₂} {rB : q₂ ⟶ p₁} {rA₀ : p₁ ⟶ G.obj R₃} {rBb : p₁ ⟶ p₂}
    {T₁ : q₂ ⟶ p₂} {G₂ : o₃ ⟶ p₁} {G₃ : o₄ ⟶ p₂}
    (PC : tC ≫ pC ≫ qC ≅ (sC ≫ rC) ≫ G.map gC) (NC : a₁' ≫ qD ≅ qC ≫ G.map gP)
    (W : pC ≫ a₁' ≅ a₁ ≫ E) (μ : E ≅ pB ≫ pA) (t : tC ≫ a₁ ≅ a₀ ≫ tB ≫ tA₀)
    (NA : uB ≫ tA ≅ tA₀ ≫ pB) (mS : tB ≫ uB ≅ S₁)
    (PA : tA ≫ pA ≫ qD ≅ (sA ≫ rA) ≫ G.map gA) (m₃ : G₃ ≅ uB ≫ sA)
    (P₃ : tB ≫ G₃ ≅ G₂ ≫ rBb) (NB : rBb ≫ rA ≅ rA₀ ≫ G.map gB) (m₂ : G₂ ≅ V ≫ rB)
    (mT : rB ≫ rBb ≅ T₁) (AIN : sC ≫ a₀' ≅ a₀ ≫ V)
    (ω' : rC ≫ G.map gQ ≅ a₀' ≫ rB ≫ rA₀) (σ : gC ≫ gP ≅ gQ ≫ gB ≫ gA)
    (AB : S₁ ≫ sA ≅ V ≫ T₁)
    (hAB : AB.hom = mS.inv ▷ sA ⊗≫ tB ◁ m₃.inv ⊗≫ P₃.hom ⊗≫ m₂.hom ▷ rBb ⊗≫ V ◁ mT.hom)
    (h : G.OverCell (G.compOver PC (pasteNat W.symm NC))
      (G.compOver
        (Bicategory.conjSquare (pasteNat AIN.symm ω'.symm) (Iso.refl (sC ≫ rC))
          (whiskerRightIso m₂ rA₀ ≪≫ α_ V rB rA₀).symm)
        (G.compOver (pasteNat P₃ NB)
          (Bicategory.conjSquare (pasteNat NA.symm PA)
            (whiskerRightIso m₃ rA ≪≫ α_ uB sA rA).symm
            (whiskerRightIso μ qD ≪≫ α_ pB pA qD).symm)))
      t.hom σ.hom) :
    (tC ≫ pC) ◁ NC.inv ⊗≫
      (tC ◁ (W.hom ≫ a₁ ◁ μ.hom) ⊗≫ t.hom ▷ (pB ≫ pA) ⊗≫ a₀ ◁ tB ◁ NA.inv ▷ pA ⊗≫
        a₀ ◁ mS.hom ▷ (tA ≫ pA)) ▷ qD ⊗≫
      (a₀ ≫ S₁) ◁ PA.hom ⊗≫ a₀ ◁ AB.hom ▷ (rA ≫ G.map gA) =
    𝟙 _ ⊗≫ PC.hom ▷ G.map gP ⊗≫
      sC ◁ (rC ◁ ((G.mapComp gC gP).inv ≫ G.map₂ σ.hom ≫ (G.mapComp gQ (gB ≫ gA)).hom ≫
          G.map gQ ◁ (G.mapComp gB gA).hom) ⊗≫
        ω'.hom ▷ (G.map gB ≫ G.map gA) ⊗≫ a₀' ◁ rB ◁ NB.inv ▷ G.map gA ⊗≫
        a₀' ◁ mT.hom ▷ (rA ≫ G.map gA)) ⊗≫
      AIN.hom ▷ (T₁ ≫ rA ≫ G.map gA) ⊗≫ 𝟙 _ := by
  unfold Pseudofunctor.OverCell LegsComm at h
  rw [← Iso.eq_comp_inv] at h
  rw [hAB]
  simp only [Pseudofunctor.compOver, sqVPaste, pasteNat, Bicategory.conjSquare, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    id_whiskerRight, Category.id_comp] at h
  calc
    _ = 𝟙 _ ⊗≫ (tC ≫ pC) ◁ NC.inv ⊗≫ tC ◁ W.hom ▷ qD ⊗≫
          ((tC ≫ a₁) ◁ μ.hom ▷ qD ≫ t.hom ▷ ((pB ≫ pA) ≫ qD)) ⊗≫
          a₀ ◁ tB ◁ NA.inv ▷ (pA ≫ qD) ⊗≫
          a₀ ◁ (mS.hom ▷ (tA ≫ pA ≫ qD) ≫ S₁ ◁ PA.hom) ⊗≫
          a₀ ◁ (mS.inv ▷ sA ⊗≫ tB ◁ m₃.inv ⊗≫ P₃.hom ⊗≫ m₂.hom ▷ rBb ⊗≫ V ◁ mT.hom) ▷
            (rA ≫ G.map gA) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (tC ≫ pC) ◁ NC.inv ⊗≫ tC ◁ W.hom ▷ qD ⊗≫
          (t.hom ▷ (E ≫ qD) ≫ (a₀ ≫ tB ≫ tA₀) ◁ μ.hom ▷ qD) ⊗≫
          a₀ ◁ tB ◁ NA.inv ▷ (pA ≫ qD) ⊗≫
          a₀ ◁ tB ◁ uB ◁ PA.hom ⊗≫ a₀ ◁ (mS.hom ≫ mS.inv) ▷ ((sA ≫ rA) ≫ G.map gA) ⊗≫
          a₀ ◁ tB ◁ m₃.inv ▷ (rA ≫ G.map gA) ⊗≫ a₀ ◁ P₃.hom ▷ (rA ≫ G.map gA) ⊗≫
          a₀ ◁ m₂.hom ▷ (rBb ≫ rA ≫ G.map gA) ⊗≫
          a₀ ◁ V ◁ mT.hom ▷ (rA ≫ G.map gA) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange t.hom, ← whisker_exchange mS.hom]; bicategory
    _ = 𝟙 _ ⊗≫ (tC ≫ pC) ◁ NC.inv ⊗≫ tC ◁ (W.hom ≫ W.inv) ▷ qD ⊗≫
          (tC ≫ pC) ◁ NC.hom ⊗≫ PC.hom ▷ G.map gP ⊗≫
          (sC ≫ rC) ◁ ((G.mapComp gC gP).inv ≫ G.map₂ σ.hom ≫
            (G.mapComp gQ (gB ≫ gA)).hom) ⊗≫
          sC ◁ ω'.hom ▷ G.map (gB ≫ gA) ⊗≫ AIN.hom ▷ (rB ≫ rA₀ ≫ G.map (gB ≫ gA)) ⊗≫
          a₀ ◁ (m₂.inv ▷ (rA₀ ≫ G.map (gB ≫ gA)) ≫ G₂ ◁ rA₀ ◁ (G.mapComp gB gA).hom) ⊗≫
          a₀ ◁ G₂ ◁ NB.inv ▷ G.map gA ⊗≫ a₀ ◁ P₃.inv ▷ (rA ≫ G.map gA) ⊗≫
          a₀ ◁ tB ◁ m₃.hom ▷ (rA ≫ G.map gA) ⊗≫ a₀ ◁ tB ◁ uB ◁ PA.inv ⊗≫
          a₀ ◁ tB ◁ NA.hom ▷ (pA ≫ qD) ⊗≫
          (a₀ ≫ tB ≫ tA₀) ◁ (μ.inv ≫ μ.hom) ▷ qD ⊗≫
          a₀ ◁ tB ◁ NA.inv ▷ (pA ≫ qD) ⊗≫
          a₀ ◁ tB ◁ uB ◁ PA.hom ⊗≫ a₀ ◁ (mS.hom ≫ mS.inv) ▷ ((sA ≫ rA) ≫ G.map gA) ⊗≫
          a₀ ◁ tB ◁ m₃.inv ▷ (rA ≫ G.map gA) ⊗≫ a₀ ◁ P₃.hom ▷ (rA ≫ G.map gA) ⊗≫
          a₀ ◁ m₂.hom ▷ (rBb ≫ rA ≫ G.map gA) ⊗≫
          a₀ ◁ V ◁ mT.hom ▷ (rA ≫ G.map gA) ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ (tC ≫ pC) ◁ (NC.inv ≫ NC.hom) ⊗≫ PC.hom ▷ G.map gP ⊗≫
          (sC ≫ rC) ◁ ((G.mapComp gC gP).inv ≫ G.map₂ σ.hom ≫
            (G.mapComp gQ (gB ≫ gA)).hom) ⊗≫
          sC ◁ ω'.hom ▷ G.map (gB ≫ gA) ⊗≫ AIN.hom ▷ (rB ≫ rA₀ ≫ G.map (gB ≫ gA)) ⊗≫
          a₀ ◁ (V ≫ rB) ◁ rA₀ ◁ (G.mapComp gB gA).hom ⊗≫
          a₀ ◁ (m₂.inv ▷ ((rA₀ ≫ G.map gB) ≫ G.map gA) ≫ G₂ ◁ (NB.inv ▷ G.map gA)) ⊗≫
          a₀ ◁ P₃.inv ▷ (rA ≫ G.map gA) ⊗≫
          a₀ ◁ tB ◁ m₃.hom ▷ (rA ≫ G.map gA) ⊗≫ a₀ ◁ tB ◁ uB ◁ PA.inv ⊗≫
          a₀ ◁ tB ◁ (NA.hom ≫ NA.inv) ▷ (pA ≫ qD) ⊗≫
          a₀ ◁ tB ◁ uB ◁ PA.hom ⊗≫
          a₀ ◁ tB ◁ m₃.inv ▷ (rA ≫ G.map gA) ⊗≫ a₀ ◁ P₃.hom ▷ (rA ≫ G.map gA) ⊗≫
          a₀ ◁ m₂.hom ▷ (rBb ≫ rA ≫ G.map gA) ⊗≫
          a₀ ◁ V ◁ mT.hom ▷ (rA ≫ G.map gA) ⊗≫ 𝟙 _ := by
      rw [W.hom_inv_id, μ.inv_hom_id, mS.hom_inv_id, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ PC.hom ▷ G.map gP ⊗≫
          (sC ≫ rC) ◁ ((G.mapComp gC gP).inv ≫ G.map₂ σ.hom ≫
            (G.mapComp gQ (gB ≫ gA)).hom) ⊗≫
          sC ◁ ω'.hom ▷ G.map (gB ≫ gA) ⊗≫ AIN.hom ▷ (rB ≫ rA₀ ≫ G.map (gB ≫ gA)) ⊗≫
          a₀ ◁ (V ≫ rB) ◁ rA₀ ◁ (G.mapComp gB gA).hom ⊗≫
          a₀ ◁ (V ≫ rB) ◁ (NB.inv ▷ G.map gA) ⊗≫
          a₀ ◁ m₂.inv ▷ ((rBb ≫ rA) ≫ G.map gA) ⊗≫
          a₀ ◁ P₃.inv ▷ (rA ≫ G.map gA) ⊗≫
          a₀ ◁ tB ◁ m₃.hom ▷ (rA ≫ G.map gA) ⊗≫ a₀ ◁ tB ◁ uB ◁ (PA.inv ≫ PA.hom) ⊗≫
          a₀ ◁ tB ◁ m₃.inv ▷ (rA ≫ G.map gA) ⊗≫ a₀ ◁ P₃.hom ▷ (rA ≫ G.map gA) ⊗≫
          a₀ ◁ m₂.hom ▷ (rBb ≫ rA ≫ G.map gA) ⊗≫
          a₀ ◁ V ◁ mT.hom ▷ (rA ≫ G.map gA) ⊗≫ 𝟙 _ := by
      rw [NC.inv_hom_id, NA.hom_inv_id, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ PC.hom ▷ G.map gP ⊗≫
          (sC ≫ rC) ◁ ((G.mapComp gC gP).inv ≫ G.map₂ σ.hom ≫
            (G.mapComp gQ (gB ≫ gA)).hom) ⊗≫
          sC ◁ ω'.hom ▷ G.map (gB ≫ gA) ⊗≫ AIN.hom ▷ (rB ≫ rA₀ ≫ G.map (gB ≫ gA)) ⊗≫
          a₀ ◁ (V ≫ rB) ◁ rA₀ ◁ (G.mapComp gB gA).hom ⊗≫
          a₀ ◁ (V ≫ rB) ◁ (NB.inv ▷ G.map gA) ⊗≫
          a₀ ◁ m₂.inv ▷ ((rBb ≫ rA) ≫ G.map gA) ⊗≫
          a₀ ◁ P₃.inv ▷ (rA ≫ G.map gA) ⊗≫
          a₀ ◁ tB ◁ (m₃.hom ≫ m₃.inv) ▷ (rA ≫ G.map gA) ⊗≫ a₀ ◁ P₃.hom ▷ (rA ≫ G.map gA) ⊗≫
          a₀ ◁ m₂.hom ▷ (rBb ≫ rA ≫ G.map gA) ⊗≫
          a₀ ◁ V ◁ mT.hom ▷ (rA ≫ G.map gA) ⊗≫ 𝟙 _ := by
      rw [PA.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ PC.hom ▷ G.map gP ⊗≫
          (sC ≫ rC) ◁ ((G.mapComp gC gP).inv ≫ G.map₂ σ.hom ≫
            (G.mapComp gQ (gB ≫ gA)).hom) ⊗≫
          sC ◁ ω'.hom ▷ G.map (gB ≫ gA) ⊗≫ AIN.hom ▷ (rB ≫ rA₀ ≫ G.map (gB ≫ gA)) ⊗≫
          a₀ ◁ (V ≫ rB) ◁ rA₀ ◁ (G.mapComp gB gA).hom ⊗≫
          a₀ ◁ (V ≫ rB) ◁ (NB.inv ▷ G.map gA) ⊗≫
          a₀ ◁ m₂.inv ▷ ((rBb ≫ rA) ≫ G.map gA) ⊗≫
          a₀ ◁ (P₃.inv ≫ P₃.hom) ▷ (rA ≫ G.map gA) ⊗≫
          a₀ ◁ m₂.hom ▷ (rBb ≫ rA ≫ G.map gA) ⊗≫
          a₀ ◁ V ◁ mT.hom ▷ (rA ≫ G.map gA) ⊗≫ 𝟙 _ := by
      rw [m₃.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ PC.hom ▷ G.map gP ⊗≫
          (sC ≫ rC) ◁ ((G.mapComp gC gP).inv ≫ G.map₂ σ.hom ≫
            (G.mapComp gQ (gB ≫ gA)).hom) ⊗≫
          sC ◁ ω'.hom ▷ G.map (gB ≫ gA) ⊗≫ AIN.hom ▷ (rB ≫ rA₀ ≫ G.map (gB ≫ gA)) ⊗≫
          a₀ ◁ (V ≫ rB) ◁ rA₀ ◁ (G.mapComp gB gA).hom ⊗≫
          a₀ ◁ (V ≫ rB) ◁ (NB.inv ▷ G.map gA) ⊗≫
          a₀ ◁ (m₂.inv ≫ m₂.hom) ▷ (rBb ≫ rA ≫ G.map gA) ⊗≫
          a₀ ◁ V ◁ mT.hom ▷ (rA ≫ G.map gA) ⊗≫ 𝟙 _ := by
      rw [P₃.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ PC.hom ▷ G.map gP ⊗≫
          (sC ≫ rC) ◁ ((G.mapComp gC gP).inv ≫ G.map₂ σ.hom ≫
            (G.mapComp gQ (gB ≫ gA)).hom) ⊗≫
          sC ◁ ω'.hom ▷ G.map (gB ≫ gA) ⊗≫
          (AIN.hom ▷ (rB ≫ rA₀ ≫ G.map (gB ≫ gA)) ≫
            (a₀ ≫ V) ◁ (rB ◁ rA₀ ◁ (G.mapComp gB gA).hom ⊗≫ rB ◁ NB.inv ▷ G.map gA ⊗≫
              mT.hom ▷ (rA ≫ G.map gA))) ⊗≫ 𝟙 _ := by
      rw [m₂.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ PC.hom ▷ G.map gP ⊗≫
          (sC ≫ rC) ◁ ((G.mapComp gC gP).inv ≫ G.map₂ σ.hom ≫
            (G.mapComp gQ (gB ≫ gA)).hom) ⊗≫
          sC ◁ (ω'.hom ▷ G.map (gB ≫ gA) ≫
            (a₀' ≫ rB ≫ rA₀) ◁ (G.mapComp gB gA).hom) ⊗≫
          sC ◁ a₀' ◁ rB ◁ NB.inv ▷ G.map gA ⊗≫ sC ◁ a₀' ◁ mT.hom ▷ (rA ≫ G.map gA) ⊗≫
          AIN.hom ▷ (T₁ ≫ rA ≫ G.map gA) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange AIN.hom]; bicategory
    _ = _ := by
      rw [← whisker_exchange ω'.hom]; bicategory

/-- **The equation of passing**, for the cells of the two composites as they are defined. -/
theorem core_passAssoc' {R₀ R₁ R₂ R₃ R₄ : R} {gC : R₀ ⟶ R₁} {gP : R₁ ⟶ R₂} {gQ : R₀ ⟶ R₃}
    {gB : R₃ ⟶ R₄} {gA : R₄ ⟶ R₂} {o o₁ o₂ o₃ o₄ w₁ w₂ q₁ q₂ k₁ k₂ p₁ p₂ : D}
    {tC : o ⟶ o₁} {a₁ : o₁ ⟶ o₂} {a₀ : o ⟶ o₃} {tB : o₃ ⟶ o₄} {tA₀ : o₄ ⟶ o₂}
    {pC : o₁ ⟶ w₁} {qC : w₁ ⟶ G.obj R₁} {a₁' : w₁ ⟶ w₂} {qD : w₂ ⟶ G.obj R₂}
    {E : o₂ ⟶ w₂} {pB : o₂ ⟶ k₁} {pA : k₁ ⟶ w₂} {uB : o₄ ⟶ k₂} {tA : k₂ ⟶ k₁}
    {S₁ : o₃ ⟶ k₂} {sA : k₂ ⟶ p₂} {rA : p₂ ⟶ G.obj R₄} {sC : o ⟶ q₁} {rC : q₁ ⟶ G.obj R₀}
    {a₀' : q₁ ⟶ q₂} {V : o₃ ⟶ q₂} {rB : q₂ ⟶ p₁} {rA₀ : p₁ ⟶ G.obj R₃} {rBb : p₁ ⟶ p₂}
    {T₁ : q₂ ⟶ p₂} {G₂ : o₃ ⟶ p₁} {G₃ : o₄ ⟶ p₂}
    (PC : tC ≫ pC ≫ qC ≅ (sC ≫ rC) ≫ G.map gC) (NC : a₁' ≫ qD ≅ qC ≫ G.map gP)
    (W : pC ≫ a₁' ≅ a₁ ≫ E) (μ : E ≅ pB ≫ pA) (t : tC ≫ a₁ ≅ a₀ ≫ tB ≫ tA₀)
    (NA : uB ≫ tA ≅ tA₀ ≫ pB) (mS : tB ≫ uB ≅ S₁)
    (PA : tA ≫ pA ≫ qD ≅ (sA ≫ rA) ≫ G.map gA) (m₃ : G₃ ≅ uB ≫ sA)
    (P₃ : tB ≫ G₃ ≅ G₂ ≫ rBb) (NB : rBb ≫ rA ≅ rA₀ ≫ G.map gB) (m₂ : G₂ ≅ V ≫ rB)
    (mT : rB ≫ rBb ≅ T₁) (AIN : sC ≫ a₀' ≅ a₀ ≫ V)
    (ω' : rC ≫ G.map gQ ≅ a₀' ≫ rB ≫ rA₀) (σ : gC ≫ gP ≅ gQ ≫ gB ≫ gA)
    (AB : S₁ ≫ sA ≅ V ≫ T₁)
    (hAB : AB.hom = mS.inv ▷ sA ⊗≫ tB ◁ m₃.inv ⊗≫ P₃.hom ⊗≫ m₂.hom ▷ rBb ⊗≫ V ◁ mT.hom)
    (h : G.OverCell (G.compOver PC (pasteNat W.symm NC))
      (G.compOver
        (Bicategory.conjSquare (pasteNat AIN.symm ω'.symm) (Iso.refl (sC ≫ rC))
          (whiskerRightIso m₂ rA₀ ≪≫ α_ V rB rA₀).symm)
        (G.compOver (pasteNat P₃ NB)
          (Bicategory.conjSquare (pasteNat NA.symm PA)
            (whiskerRightIso m₃ rA ≪≫ α_ uB sA rA).symm
            (whiskerRightIso μ qD ≪≫ α_ pB pA qD).symm)))
      t.hom σ.hom)
    {SC : o ⟶ w₁} {SA : k₂ ⟶ w₂} {TC : q₁ ⟶ G.obj R₁} {TA : p₂ ⟶ G.obj R₂}
    (hSC : SC = tC ≫ pC) (hSA : SA = tA ≫ pA) (hTC : TC = rC ≫ G.map gC)
    (hTA : TA = rA ≫ G.map gA) {cC : SC ≫ qC ≅ sC ≫ TC} {cA : SA ≫ qD ≅ sA ≫ TA}
    {Sω : SC ≫ a₁' ≅ a₀ ≫ S₁ ≫ SA} {Tω : TC ≫ G.map gP ≅ a₀' ≫ T₁ ≫ TA}
    (hcC : cC.hom ≍ (α_ tC pC qC ≪≫ PC ≪≫ α_ sC rC (G.map gC)).hom)
    (hcA : cA.hom ≍ (α_ tA pA qD ≪≫ PA ≪≫ α_ sA rA (G.map gA)).hom)
    (hSω : Sω.hom ≍ (α_ _ _ _ ≪≫ whiskerLeftIso tC (W ≪≫ whiskerLeftIso a₁ μ) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso t (pB ≫ pA) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso a₀
        (α_ _ _ _ ≪≫ whiskerLeftIso tB ((α_ _ _ _).symm ≪≫ whiskerRightIso NA.symm pA ≪≫
          α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso mS (tA ≫ pA))).hom)
    (hTω : Tω.hom ≍ (α_ _ _ _ ≪≫ whiskerLeftIso rC ((G.mapComp gC gP).symm ≪≫ G.map₂Iso σ ≪≫
        G.mapComp₃ gQ gB gA) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ω' (G.map gB ≫ G.map gA) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso a₀'
        (α_ _ _ _ ≪≫ whiskerLeftIso rB ((α_ _ _ _).symm ≪≫ whiskerRightIso NB.symm (G.map gA) ≪≫
          α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso mT (rA ≫ G.map gA))).hom) :
    SC ◁ NC.inv ⊗≫ Sω.hom ▷ qD ⊗≫ (a₀ ≫ S₁) ◁ cA.hom ⊗≫ a₀ ◁ AB.hom ▷ TA =
      𝟙 _ ⊗≫ cC.hom ▷ G.map gP ⊗≫ sC ◁ Tω.hom ⊗≫ AIN.hom ▷ (T₁ ≫ TA) ⊗≫ 𝟙 _ := by
  subst hSC hSA hTC hTA
  rw [eq_of_heq hcC, eq_of_heq hcA, eq_of_heq hSω, eq_of_heq hTω]
  have hk := core_passAssoc G PC NC W μ t NA mS PA m₃ P₃ NB m₂ mT AIN ω' σ AB hAB h
  simp only [Pseudofunctor.mapComp₃, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom]
  refine Eq.trans ?_ (hk.trans ?_) <;> bicategory

end FarTopology.Fusion

end
