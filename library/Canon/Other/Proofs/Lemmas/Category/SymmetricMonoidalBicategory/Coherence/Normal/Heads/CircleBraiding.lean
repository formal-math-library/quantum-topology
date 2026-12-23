import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.CircleScalarNat
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeCubes
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Related
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SquareNatural

/-!
# The circle in front of an endomorphism of the unit object

An inserted and removed pair passes an endomorphism of the unit object by the braiding of the
endomorphisms of the unit object.

## Main results

* `headCircle_end`: the circle in front of an endomorphism of the unit object.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicategoricalCoherence

universe w v u

/-- A square pasted between two squares over a retraction, read on the retract. -/
theorem unitPaste_isCompatible {B : Type*} [Bicategory B] {o T : B} {i : o ⟶ T} {j : T ⟶ o}
    {h x : o ⟶ o} {H X : T ⟶ T} (κ : i ≫ j ≅ 𝟙 o) (L : BicatSquare i i h H)
    (R : BicatSquare j j H h) (rn : x ≫ i ≅ i ≫ X) (Q : BicatSquare X X H H)
    (β : BicatSquare x x h h)
    (hκ : BicatSquare.IsCompatible (BicatSquare.paste L R) (BicatSquare.id h) κ κ)
    (hβ : β.hom ▷ i = (α_ h x i).hom ≫ h ◁ rn.hom ≫ (α_ h i X).inv ≫ L.hom ▷ X ≫ (α_ i H X).hom ≫
      i ◁ Q.hom ≫ (α_ i X H).inv ≫ rn.inv ▷ H ≫ (α_ x i H).hom ≫ x ◁ L.inv ≫ (α_ x h i).inv) :
    BicatSquare.IsCompatible (BicatSquare.paste L (BicatSquare.paste Q R)) β
      ((α_ _ _ _).symm ≪≫ whiskerRightIso rn.symm j ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso x κ ≪≫ ρ_ x)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso rn.symm j ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso x κ ≪≫ ρ_ x) := by
  simp only [BicatSquare.IsCompatible] at hκ ⊢
  have hZ : i ◁ R.hom ⊗≫ κ.hom ▷ h ⊗≫ 𝟙 h =
      𝟙 _ ⊗≫ L.inv ▷ j ⊗≫ h ◁ κ.hom ⊗≫ 𝟙 h := by
    calc _ = 𝟙 _ ⊗≫ (L.inv ≫ L.hom) ▷ j ⊗≫ i ◁ R.hom ⊗≫ κ.hom ▷ h ⊗≫ 𝟙 h := by
          rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ L.inv ▷ j ⊗≫ ((BicatSquare.paste L R).hom ≫ κ.hom ▷ h) ⊗≫ 𝟙 h := by
          dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
      _ = _ := by rw [← hκ]; dsimp [BicatSquare.id]; bicategory
  have hk : ∀ {p q : o ⟶ o} (η : p ⟶ q), η ≫ (ρ_ q).inv ≫ q ◁ κ.inv =
      (ρ_ p).inv ≫ p ◁ κ.inv ≫ η ▷ (i ≫ j) := fun η => by
    calc η ≫ (ρ_ _).inv ≫ _ ◁ κ.inv = (ρ_ _).inv ≫ η ▷ 𝟙 o ≫ _ ◁ κ.inv := by simp
      _ = _ := by rw [← whisker_exchange]
  rw [← cancel_mono ((ρ_ (x ≫ h)).inv ≫ (x ≫ h) ◁ κ.inv), Category.assoc, Category.assoc, hk]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ h ◁ rn.inv ▷ j ⊗≫ h ◁ x ◁ (κ.hom ≫ κ.inv) ⊗≫ (β.hom ▷ i) ▷ j ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ h ◁ (rn.inv ≫ rn.hom) ▷ j ⊗≫ L.hom ▷ (X ≫ j) ⊗≫ i ◁ Q.hom ▷ j ⊗≫
          rn.inv ▷ (H ≫ j) ⊗≫ x ◁ L.inv ▷ j ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id κ, hβ]; bicategory
    _ = 𝟙 _ ⊗≫ L.hom ▷ (X ≫ j) ⊗≫ i ◁ Q.hom ▷ j ⊗≫ rn.inv ▷ (H ≫ j) ⊗≫
          x ◁ (𝟙 (i ≫ H ≫ j) ⊗≫ L.inv ▷ j ⊗≫ h ◁ κ.hom ⊗≫ 𝟙 h) ⊗≫ x ◁ h ◁ κ.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id rn]
      calc _ = 𝟙 _ ⊗≫ L.hom ▷ (X ≫ j) ⊗≫ i ◁ Q.hom ▷ j ⊗≫ rn.inv ▷ (H ≫ j) ⊗≫
            x ◁ L.inv ▷ j ⊗≫ x ◁ h ◁ (κ.hom ≫ κ.inv) ⊗≫ 𝟙 _ := by
              rw [Iso.hom_inv_id κ]; bicategory
        _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ L.hom ▷ (X ≫ j) ⊗≫ i ◁ Q.hom ▷ j ⊗≫
          (rn.inv ▷ (H ≫ j) ≫ (x ≫ i) ◁ R.hom) ⊗≫ x ◁ κ.hom ▷ h ⊗≫ x ◁ h ◁ κ.inv ⊗≫ 𝟙 _ := by
      rw [← hZ]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A square over an equivalence, with the comparison of the unitors changed. -/
theorem braiding_rebase {B : Type*} [Bicategory B] {o T : B} {r i : o ⟶ T} {h x : o ⟶ o}
    {H X : T ⟶ T} (P : i ≅ r) (L : BicatSquare i i h H) (rn : x ≫ r ≅ r ≫ X)
    (I : X ≫ H ≅ H ≫ X) (β : x ≫ h ≅ h ≫ x)
    (hn : BicatSquare.IsNatural (BicatSquare.comp rn (BicatSquare.changeEnds P P L))
      (BicatSquare.comp (BicatSquare.changeEnds P P L) rn) β.hom I.hom) :
    β.inv ▷ i = (α_ h x i).hom ≫
      h ◁ (whiskerLeftIso x P ≪≫ rn ≪≫ whiskerRightIso P.symm X).hom ≫ (α_ h i X).inv ≫
      L.hom ▷ X ≫ (α_ i H X).hom ≫ i ◁ I.inv ≫ (α_ i X H).inv ≫
      (whiskerLeftIso x P ≪≫ rn ≪≫ whiskerRightIso P.symm X).inv ▷ H ≫ (α_ x i H).hom ≫
      x ◁ L.inv ≫ (α_ x h i).inv := by
  simp only [BicatSquare.IsNatural] at hn
  have h₁ : β.inv ▷ r = (BicatSquare.comp (BicatSquare.changeEnds P P L) rn).hom ≫ r ◁ I.inv ≫
      (BicatSquare.comp rn (BicatSquare.changeEnds P P L)).inv := by
    rw [← cancel_epi (β.hom ▷ r), reassoc_of% hn]
    simp
  have h₂ : β.inv ▷ i = (h ≫ x) ◁ P.hom ≫ β.inv ▷ r ≫ (x ≫ h) ◁ P.inv := by
    rw [← whisker_exchange, Bicategory.whiskerLeft_hom_inv_assoc]
  rw [h₂, h₁]
  dsimp [BicatSquare.comp, BicatSquare.changeEnds, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ h ◁ x ◁ P.hom ⊗≫ h ◁ rn.hom ⊗≫ h ◁ P.inv ▷ X ⊗≫ L.hom ▷ X ⊗≫
          (P.hom ▷ (H ≫ X) ≫ r ◁ I.inv) ⊗≫ rn.inv ▷ H ⊗≫
          x ◁ P.inv ▷ H ⊗≫ x ◁ L.inv ⊗≫ x ◁ h ◁ (P.hom ≫ P.inv) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [← whisker_exchange, Iso.hom_inv_id]; bicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}

/-- An inserted and removed pair passes an endomorphism of the unit object by the braiding. -/
theorem headCircle_end (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj a b)
    (h : (unit : M) ⟶ unit) :
    headCircle e c h = whiskerLeftIso h (headCircleUnit e c) ≪≫ endUnitBraiding h (c ≫ e) := by
  let P := (rightUnitorUnitIso (B := M)).symm
  let X := tensorHom (c ≫ e) (𝟙 (unit : M))
  let Q : BicatSquare X X (tensorHom (𝟙 (unit : M)) h) (tensorHom (𝟙 unit) h) :=
    BicatSquare.tensor (BicatSquare.idSides (c ≫ e)) (BicatSquare.id h)
  let rn := whiskerLeftIso (c ≫ e) P ≪≫ rightUnitorNat (c ≫ e) ≪≫ whiskerRightIso P.symm X
  have hI : (interchange (c ≫ e) h).symm = Q := by
    ext
    simp [Q, BicatSquare.tensor, BicatSquare.idSides, BicatSquare.id]
  have hβ := braiding_rebase P (leftUnitorNat h).mate (rightUnitorNat (c ≫ e))
    (interchange (c ≫ e) h) (endUnitBraiding (c ≫ e) h) (isNatural_endUnitBraiding (c ≫ e) h)
  rw [show (interchange (c ≫ e) h).inv = Q.hom from congrArg Iso.hom hI,
    show (endUnitBraiding (c ≫ e) h).inv = (endUnitBraiding h (c ≫ e)).hom by
      rw [endUnitBraiding_symmetry h (c ≫ e), Iso.symm_hom]] at hβ
  have hτ := unitPaste_isCompatible (leftUnitor (unit : M)).counit (leftUnitorNat h).mate
    (leftUnitorNat h) rn Q (endUnitBraiding h (c ≫ e)) (isCompatible_leftUnitor_counit h) hβ
  let τ := (α_ _ _ _).symm ≪≫ whiskerRightIso rn.symm (leftUnitor (unit : M)).hom ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (c ≫ e) (leftUnitor (unit : M)).counit ≪≫ ρ_ (c ≫ e)
  have hu : headCircleUnit e c = circleScalarIso e c (unit : M) ≪≫ τ := by
    ext
    simp only [headCircleUnit, τ, rn, P, X, bicategoricalIsoComp]
    dsimp [circleScalarIso, cancelMiddle, whiskerLeftIso, whiskerRightIso]
    bicategory
  have key : BicatSquare.IsCompatible
      (BicatSquare.paste (coevHeadNat c h) (evHeadNat e h))
      (endUnitBraiding h (c ≫ e) : BicatSquare (c ≫ e) (c ≫ e) h h)
      (headCircleUnit e c) (headCircleUnit e c) := by
    rw [hu]
    exact (isCompatible_paste_elbowNat e c h).trans hτ
  simp only [BicatSquare.IsCompatible] at key
  ext
  simp only [headCircle, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [key]
  simp [BicatSquare.paste]

end Canon.SymmetricMonoidalBicategoryData
