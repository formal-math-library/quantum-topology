/-
Plain cores of the monoidality cell of passing.
-/
import Canon.Lemmas.Bicategory.HomomorphismCellSquares
import Canon.Lemmas.Bicategory.OverCell
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CellMonoidal

/-!
# Cores of the monoidality cell of passing

The law of a modification between two composites of three changes of comparison, reduced to one
equation between their pastings, and that equation for a composite of two passings.

* `FarTopology.Fusion.core_passTensorLaw`: the reduction.
* `FarTopology.Fusion.core_passTensorCmp`: the equation.
-/

universe w v u w₂ v₂ u₂

open CategoryTheory Bicategory

noncomputable section

namespace FarTopology.Fusion

variable {D : Type u} [Bicategory.{w, v} D]

/-- The equation of a composite of two passings. -/
theorem core_passTensorCmp {R : Type u₂} [Bicategory.{w₂, v₂} R] (X : R ⥤ᵖ D)
    {r₀ r₁ r₂ r₃ r₄ r₅ : R} {qy : r₀ ⟶ r₁} {ay : r₁ ⟶ r₂} {yY : r₂ ⟶ r₃} {y₄ : r₀ ⟶ r₄}
    {y₅ : r₄ ⟶ r₅} {y₆ : r₅ ⟶ r₃} {O O₁ O₂ O₃ P₁ P₂ : D} {tw : O ⟶ O₁} {a₁ : O₁ ⟶ O₂}
    {a₂ : O₂ ⟶ O₃} {a₁₂ : O₁ ⟶ O₃} {T₁ : O₃ ⟶ X.obj r₂} {T₁' : O₂ ⟶ X.obj r₁} {g₁ : O ⟶ P₁}
    {g₂ : P₁ ⟶ P₂} {g₁₂ : O ⟶ P₂} {w₁ : P₁ ⟶ X.obj r₀} {w₂ : P₂ ⟶ X.obj r₄}
    (μ₀ : a₁₂ ≅ a₁ ≫ a₂) (N₁ : a₂ ≫ T₁ ≅ T₁' ≫ X.map ay)
    (PX : tw ≫ a₁ ≫ T₁' ≅ (g₁ ≫ w₁) ≫ X.map qy) (PY : qy ≫ ay ≫ yY ≅ (y₄ ≫ y₅) ≫ y₆)
    (N₂ : g₂ ≫ w₂ ≅ w₁ ≫ X.map y₄) (μt : g₁₂ ≅ g₁ ≫ g₂)
    (P' : tw ≫ a₁₂ ≫ T₁ ≫ X.map yY ≅ (g₁₂ ≫ w₂ ≫ X.map y₅) ≫ X.map y₆)
    (hP : P'.hom = 𝟙 _ ⊗≫ tw ◁ μ₀.hom ▷ (T₁ ≫ X.map yY) ⊗≫
      tw ◁ a₁ ◁ (N₁.hom ▷ X.map yY) ⊗≫ tw ◁ a₁ ◁ T₁' ◁ (X.mapComp ay yY).inv ⊗≫
      (pasteNat PX (X.mapSquare PY)).hom ⊗≫
      g₁ ◁ w₁ ◁ (X.mapComp y₄ y₅).hom ▷ X.map y₆ ⊗≫
      g₁ ◁ N₂.inv ▷ X.map y₅ ▷ X.map y₆ ⊗≫ μt.inv ▷ (w₂ ≫ X.map y₅ ≫ X.map y₆) ⊗≫ 𝟙 _) :
    (α_ tw a₁ a₂ ≪≫ whiskerLeftIso tw μ₀.symm).hom ▷ (T₁ ≫ X.map yY) ≫
        (α_ _ _ _ ≪≫ P' ≪≫ α_ _ _ _).hom ≫
        g₁₂ ◁ (α_ w₂ _ _ ≪≫ whiskerLeftIso w₂ (X.mapComp y₅ y₆).symm).hom =
      (α_ _ _ _).inv ≫
        (α_ (tw ≫ a₁) a₂ T₁ ≪≫ whiskerLeftIso _ N₁ ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ tw a₁ T₁' ≪≫ PX ≪≫ α_ g₁ w₁ (X.map qy)) _ ≪≫ α_ _ _ _).hom ▷
            X.map yY ≫ (α_ _ _ _).hom ≫
        g₁ ◁ ((α_ w₁ (X.map qy) (X.map ay) ≪≫
              whiskerLeftIso w₁ (X.mapComp qy ay).symm).hom ▷ X.map yY ≫
            (α_ _ _ _ ≪≫ whiskerLeftIso w₁ ((X.mapComp (qy ≫ ay) yY).symm ≪≫
              X.map₂Iso (α_ qy ay yY ≪≫ PY ≪≫ α_ y₄ y₅ y₆) ≪≫ X.mapComp y₄ (y₅ ≫ y₆)) ≪≫
              (α_ _ _ _).symm ≪≫ whiskerRightIso N₂.symm _ ≪≫ α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ μt.inv ▷ (w₂ ≫ X.map (y₅ ≫ y₆)) := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, hP]
  simp only [Pseudofunctor.mapSquare, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, X.map₂_associator,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    _ = 𝟙 _ ⊗≫ tw ◁ (μ₀.inv ≫ μ₀.hom) ▷ (T₁ ≫ X.map yY) ⊗≫
          tw ◁ a₁ ◁ (N₁.hom ▷ X.map yY) ⊗≫
          ((tw ≫ a₁ ≫ T₁') ◁ (X.mapComp ay yY).inv ≫ PX.hom ▷ X.map (ay ≫ yY)) ⊗≫
          g₁ ◁ w₁ ◁ ((X.mapComp qy (ay ≫ yY)).inv ≫ X.map₂ PY.hom ≫
            (X.mapComp (y₄ ≫ y₅) y₆).hom ≫ (X.mapComp y₄ y₅).hom ▷ X.map y₆) ⊗≫
          g₁ ◁ (N₂.inv ▷ (X.map y₅ ≫ X.map y₆)) ⊗≫
          (μt.inv ▷ (w₂ ≫ X.map y₅ ≫ X.map y₆) ≫
            g₁₂ ◁ w₂ ◁ (X.mapComp y₅ y₆).inv) := by bicategory
    _ = 𝟙 _ ⊗≫ tw ◁ a₁ ◁ (N₁.hom ▷ X.map yY) ⊗≫ PX.hom ▷ (X.map ay ≫ X.map yY) ⊗≫
          ((g₁ ≫ w₁) ≫ X.map qy) ◁ (X.mapComp ay yY).inv ⊗≫
          g₁ ◁ w₁ ◁ ((X.mapComp qy (ay ≫ yY)).inv ≫ X.map₂ PY.hom ≫
            (X.mapComp (y₄ ≫ y₅) y₆).hom ≫ (X.mapComp y₄ y₅).hom ▷ X.map y₆) ⊗≫
          g₁ ◁ (N₂.inv ▷ (X.map y₅ ≫ X.map y₆) ≫
            (g₂ ≫ w₂) ◁ (X.mapComp y₅ y₆).inv) ⊗≫
          μt.inv ▷ (w₂ ≫ X.map (y₅ ≫ y₆)) := by
      rw [Iso.inv_hom_id, whisker_exchange PX.hom, ← whisker_exchange μt.inv]; bicategory
    _ = 𝟙 _ ⊗≫ tw ◁ a₁ ◁ (N₁.hom ▷ X.map yY) ⊗≫ PX.hom ▷ (X.map ay ≫ X.map yY) ⊗≫
          g₁ ◁ w₁ ◁ ((X.mapComp qy ay).inv ≫ (X.mapComp qy ay).hom) ▷ X.map yY ⊗≫
          ((g₁ ≫ w₁) ≫ X.map qy) ◁ (X.mapComp ay yY).inv ⊗≫
          g₁ ◁ w₁ ◁ ((X.mapComp qy (ay ≫ yY)).inv ≫ X.map₂ PY.hom ≫
            (X.mapComp (y₄ ≫ y₅) y₆).hom ≫ (X.mapComp y₄ y₅).hom ▷ X.map y₆) ⊗≫
          g₁ ◁ w₁ ◁ X.map y₄ ◁ (X.mapComp y₅ y₆).inv ⊗≫
          g₁ ◁ N₂.inv ▷ X.map (y₅ ≫ y₆) ⊗≫
          μt.inv ▷ (w₂ ≫ X.map (y₅ ≫ y₆)) := by
      rw [← whisker_exchange N₂.inv, Iso.inv_hom_id]; bicategory
    _ = _ := by bicategory

/-- A square over a composite as its pasting, with the commutations solved. -/
theorem core_passComposite {R : Type u₂} [Bicategory.{w₂, v₂} R] (X : R ⥤ᵖ D)
    {r₀ r₁ r₂ r₃ r₄ r₅ : R} {qy : r₀ ⟶ r₁} {ay : r₁ ⟶ r₂} {yY : r₂ ⟶ r₃} {y₄ : r₀ ⟶ r₄}
    {y₅ : r₄ ⟶ r₅} {y₆ : r₅ ⟶ r₃} {O O₁ O₂ O₃ P₁ P₂ : D} {tw : O ⟶ O₁} {a₁ : O₁ ⟶ O₂}
    {a₂ : O₂ ⟶ O₃} {a₁₂ : O₁ ⟶ O₃} {T₁ : O₃ ⟶ X.obj r₂} {T₁' : O₂ ⟶ X.obj r₁} {g₁ : O ⟶ P₁}
    {g₂ : P₁ ⟶ P₂} {g₁₂ : O ⟶ P₂} {w₁ : P₁ ⟶ X.obj r₀} {w₂ : P₂ ⟶ X.obj r₄}
    (μ₀ : a₁₂ ≅ a₁ ≫ a₂) (N₁ : a₂ ≫ T₁ ≅ T₁' ≫ X.map ay)
    (PX : tw ≫ a₁ ≫ T₁' ≅ (g₁ ≫ w₁) ≫ X.map qy) (PY : qy ≫ ay ≫ yY ≅ (y₄ ≫ y₅) ≫ y₆)
    (N₂ : g₂ ≫ w₂ ≅ w₁ ≫ X.map y₄) (μt : g₁₂ ≅ g₁ ≫ g₂)
    (P' : tw ≫ a₁₂ ≫ T₁ ≫ X.map yY ≅ (g₁₂ ≫ w₂ ≫ X.map y₅) ≫ X.map y₆)
    (h : SquareComm (pasteNat PX (X.mapSquare PY)) P'
      (whiskerLeftIso _ (X.mapComp y₄ y₅) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso g₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso N₂.symm _ ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso μt.symm _).hom
      (whiskerLeftIso _ (X.mapComp ay yY) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso a₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso N₁.symm _ ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso μ₀.symm _).hom) :
    P'.hom = 𝟙 _ ⊗≫ tw ◁ μ₀.hom ▷ (T₁ ≫ X.map yY) ⊗≫
      tw ◁ a₁ ◁ (N₁.hom ▷ X.map yY) ⊗≫ tw ◁ a₁ ◁ T₁' ◁ (X.mapComp ay yY).inv ⊗≫
      (pasteNat PX (X.mapSquare PY)).hom ⊗≫
      g₁ ◁ w₁ ◁ (X.mapComp y₄ y₅).hom ▷ X.map y₆ ⊗≫
      g₁ ◁ N₂.inv ▷ X.map y₅ ▷ X.map y₆ ⊗≫ μt.inv ▷ (w₂ ≫ X.map y₅ ≫ X.map y₆) ⊗≫ 𝟙 _ := by
  unfold SquareComm at h
  rw [← whiskerLeftIso_hom, ← Iso.eq_inv_comp] at h
  rw [h]
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The law of the modification, reduced to the equation of the pastings. -/
theorem core_passTensorLaw {E : Type u₂} [Bicategory.{w₂, v₂} E] (G : E ⥤ᵖ D) {e₀ e₁ e₂ : E}
    {t₁ : e₀ ⟶ e₁} {t₂ : e₁ ⟶ e₂} {o p q : D} {χA χB : G.obj e₀ ⟶ o} {χC χD : G.obj e₂ ⟶ q}
    {χE χF : G.obj e₁ ⟶ p} {T₁ : o ⟶ p} {T₂ : p ⟶ q} (e : χA ≅ χB)
    (K : χB ≫ T₁ ≫ T₂ ≅ G.map (t₁ ≫ t₂) ≫ χC) (e' : χC ≅ χD)
    (K₁ : χA ≫ T₁ ≅ G.map t₁ ≫ χE) (e'' : χE ≅ χF) (K₂ : χF ≫ T₂ ≅ G.map t₂ ≫ χD)
    (h : e.hom ▷ (T₁ ≫ T₂) ≫ K.hom ≫ G.map (t₁ ≫ t₂) ◁ e'.hom =
      (α_ _ _ _).inv ≫ K₁.hom ▷ T₂ ≫ (α_ _ _ _).hom ≫
        G.map t₁ ◁ (e''.hom ▷ T₂ ≫ K₂.hom) ≫ (α_ _ _ _).inv ≫
        (G.mapComp t₁ t₂).inv ▷ χD) :
    χA ◁ passTensorCell T₁ T₂ ≫
        (pasteNat K₁ (pasteNat (whiskerRightIso e'' (𝟙 p) ≪≫ ρ_ χF ≪≫ (λ_ χF).symm ≪≫
            whiskerRightIso (G.mapId e₁).symm χF) K₂ ≪≫
          whiskerRightIso (G.mapComp (𝟙 e₁) t₂).symm χD)).hom ≫
        (G.mapComp t₁ (𝟙 e₁ ≫ t₂)).inv ▷ χD =
      ((pasteNat (whiskerRightIso e (𝟙 o) ≪≫ ρ_ χB ≪≫ (λ_ χB).symm ≪≫
            whiskerRightIso (G.mapId e₀).symm χB)
          (pasteNat K (whiskerRightIso e' (𝟙 q) ≪≫ ρ_ χD ≪≫ (λ_ χD).symm ≪≫
              whiskerRightIso (G.mapId e₂).symm χD) ≪≫
            whiskerRightIso (G.mapComp (t₁ ≫ t₂) (𝟙 e₂)).symm χD)).hom ≫
        (G.mapComp (𝟙 e₀) ((t₁ ≫ t₂) ≫ 𝟙 e₂)).inv ▷ χD) ≫
        G.map₂ (passTensorCell t₁ t₂) ▷ χD := by
  have hl : G.map₂ (λ_ t₂).inv = (λ_ (G.map t₂)).inv ≫ (G.mapId e₁).inv ▷ G.map t₂ ≫
      (G.mapComp (𝟙 e₁) t₂).inv := by
    rw [← cancel_mono (G.map₂ (λ_ t₂).hom), ← G.map₂_comp, Iso.inv_hom_id, G.map₂_id,
      G.map₂_left_unitor]
    simp
  simp only [passTensorCell, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂_comp, G.map₂_whisker_left, hl,
    G.map₂_left_unitor, G.map₂_right_unitor, Category.assoc, comp_whiskerRight,
    inv_hom_whiskerRight_assoc]
  symm
  calc
    _ = 𝟙 _ ⊗≫ e.hom ▷ (T₁ ≫ T₂) ⊗≫ (G.mapId e₀).inv ▷ (χB ≫ T₁ ≫ T₂) ⊗≫
          (G.map (𝟙 e₀) ◁ (K.hom ≫ G.map (t₁ ≫ t₂) ◁ e'.hom ⊗≫
              G.map (t₁ ≫ t₂) ◁ (G.mapId e₂).inv ▷ χD ⊗≫
              (G.mapComp (t₁ ≫ t₂) (𝟙 e₂)).inv ▷ χD) ≫
            (G.mapId e₀).hom ▷ (G.map ((t₁ ≫ t₂) ≫ 𝟙 e₂) ≫ χD)) ⊗≫
          (G.mapComp (t₁ ≫ t₂) (𝟙 e₂)).hom ▷ χD ⊗≫
          G.map (t₁ ≫ t₂) ◁ (G.mapId e₂).hom ▷ χD ⊗≫
          (G.mapComp t₁ t₂).hom ▷ χD ⊗≫
          G.map t₁ ◁ ((G.mapId e₁).inv ▷ G.map t₂ ≫ (G.mapComp (𝟙 e₁) t₂).inv) ▷ χD ⊗≫
          (G.mapComp t₁ (𝟙 e₁ ≫ t₂)).inv ▷ χD := by bicategory
    _ = 𝟙 _ ⊗≫ e.hom ▷ (T₁ ≫ T₂) ⊗≫
          ((G.mapId e₀).inv ≫ (G.mapId e₀).hom) ▷ (χB ≫ T₁ ≫ T₂) ⊗≫
          K.hom ⊗≫ G.map (t₁ ≫ t₂) ◁ e'.hom ⊗≫
          G.map (t₁ ≫ t₂) ◁ (G.mapId e₂).inv ▷ χD ⊗≫
          ((G.mapComp (t₁ ≫ t₂) (𝟙 e₂)).inv ≫ (G.mapComp (t₁ ≫ t₂) (𝟙 e₂)).hom) ▷ χD ⊗≫
          G.map (t₁ ≫ t₂) ◁ (G.mapId e₂).hom ▷ χD ⊗≫
          (G.mapComp t₁ t₂).hom ▷ χD ⊗≫
          G.map t₁ ◁ ((G.mapId e₁).inv ▷ G.map t₂ ≫ (G.mapComp (𝟙 e₁) t₂).inv) ▷ χD ⊗≫
          (G.mapComp t₁ (𝟙 e₁ ≫ t₂)).inv ▷ χD := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (e.hom ▷ (T₁ ≫ T₂) ≫ K.hom ≫ G.map (t₁ ≫ t₂) ◁ e'.hom) ⊗≫
          G.map (t₁ ≫ t₂) ◁ ((G.mapId e₂).inv ≫ (G.mapId e₂).hom) ▷ χD ⊗≫
          (G.mapComp t₁ t₂).hom ▷ χD ⊗≫
          G.map t₁ ◁ ((G.mapId e₁).inv ▷ G.map t₂ ≫ (G.mapComp (𝟙 e₁) t₂).inv) ▷ χD ⊗≫
          (G.mapComp t₁ (𝟙 e₁ ≫ t₂)).inv ▷ χD := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ K₁.hom ▷ T₂ ⊗≫ G.map t₁ ◁ e''.hom ▷ T₂ ⊗≫
          G.map t₁ ◁ (𝟙 _ ◁ K₂.hom ≫ (G.mapId e₁).inv ▷ (G.map t₂ ≫ χD)) ⊗≫
          G.map t₁ ◁ (G.mapComp (𝟙 e₁) t₂).inv ▷ χD ⊗≫
          (G.mapComp t₁ (𝟙 e₁ ≫ t₂)).inv ▷ χD := by
      rw [h, Iso.inv_hom_id]
      calc
        _ = 𝟙 _ ⊗≫ K₁.hom ▷ T₂ ⊗≫ G.map t₁ ◁ (e''.hom ▷ T₂ ≫ K₂.hom) ⊗≫
              ((G.mapComp t₁ t₂).inv ≫ (G.mapComp t₁ t₂).hom) ▷ χD ⊗≫
              G.map t₁ ◁ ((G.mapId e₁).inv ▷ G.map t₂ ≫ (G.mapComp (𝟙 e₁) t₂).inv) ▷ χD ⊗≫
              (G.mapComp t₁ (𝟙 e₁ ≫ t₂)).inv ▷ χD := by bicategory
        _ = _ := by rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end FarTopology.Fusion

end
