import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Cancel
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Rotate
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Solve

/-!
# Two-cells between inverses and squares on inverse sides

A 2-cell between two 1-morphisms with inverses gives one between the inverses. When the second
1-morphism is a composite, this is the square on inverse sides of the square given by the 2-cell,
and it is kept by pseudofunctors.

## Main definitions

* `cancelIso₂`: two cancellations, one inside the other.

## Main results

* `WeakInverse.isoInv_comp₃`, `WeakInverse.isoInv_comp`: the 2-cell between the inverses of
  composites is the square on inverse sides.
* `WeakInverse.isoInv_map`: pseudofunctors keep the 2-cell between inverses.
* `isNatural_cancelIso₂`, `map_cancelIso₂`: two cancellations at once are natural and are kept.
-/

namespace Canon

open CategoryTheory Bicategory BicatSquare

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- A cancellation inserted behind cancels with the opposite one. -/
theorem IsZigzag.inv_whisker {a b : B} {f : a ⟶ b} {g : b ⟶ a} {p : f ≫ g ≅ 𝟙 a}
    {q : g ≫ f ≅ 𝟙 b} (z : IsZigzag p q) :
    𝟙 f ⊗≫ f ◁ q.inv ⊗≫ p.hom ▷ f ⊗≫ 𝟙 f = 𝟙 f := by
  simp only [IsZigzag] at z
  calc
    _ = 𝟙 f ⊗≫ f ◁ q.inv ⊗≫ (p.hom ▷ f ≫ (λ_ f).hom) ⊗≫ 𝟙 f := by bicategory
    _ = 𝟙 f ⊗≫ f ◁ (q.inv ≫ q.hom) ⊗≫ 𝟙 f := by rw [z]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A cancellation inserted in front cancels with the opposite one. -/
theorem IsZigzag.inv_whiskerRight {a b : B} {f : a ⟶ b} {g : b ⟶ a} {p : f ≫ g ≅ 𝟙 a}
    {q : g ≫ f ≅ 𝟙 b} (z : IsZigzag p q) :
    𝟙 f ⊗≫ p.inv ▷ f ⊗≫ f ◁ q.hom ⊗≫ 𝟙 f = 𝟙 f := by
  simp only [IsZigzag] at z
  calc
    _ = 𝟙 f ⊗≫ p.inv ▷ f ⊗≫ ((α_ f g f).hom ≫ f ◁ q.hom ≫ (ρ_ f).hom) ⊗≫ 𝟙 f := by bicategory
    _ = 𝟙 f ⊗≫ (p.inv ≫ p.hom) ▷ f ⊗≫ 𝟙 f := by rw [← z]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- Two cancellations, one inside the other. -/
abbrev cancelIso₂ {a b c : B} {e₁ : a ⟶ b} {e₂ : b ⟶ c} {f₂ : c ⟶ b} {f₁ : b ⟶ a}
    (p₁ : e₁ ≫ f₁ ≅ 𝟙 a) (p₂ : e₂ ≫ f₂ ≅ 𝟙 b) : (e₁ ≫ e₂) ≫ f₂ ≫ f₁ ≅ 𝟙 a :=
  α_ _ _ _ ≪≫ whiskerLeftIso e₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso p₂ f₁ ≪≫ λ_ f₁) ≪≫ p₁

/-- Squares natural along two cancellations compose to squares natural along both. -/
theorem isNatural_cancelIso₂ {a b c a' b' c' : B} {u₀ : a ⟶ a'} {u₁ : b ⟶ b'} {u₂ : c ⟶ c'}
    {e₁ : a ⟶ b} {e₂ : b ⟶ c} {f₂ : c ⟶ b} {f₁ : b ⟶ a} {e₁' : a' ⟶ b'} {e₂' : b' ⟶ c'}
    {f₂' : c' ⟶ b'} {f₁' : b' ⟶ a'} {p₁ : e₁ ≫ f₁ ≅ 𝟙 a} {p₁' : e₁' ≫ f₁' ≅ 𝟙 a'}
    {p₂ : e₂ ≫ f₂ ≅ 𝟙 b} {p₂' : e₂' ≫ f₂' ≅ 𝟙 b'} {s₁ : BicatSquare u₀ u₁ e₁ e₁'}
    {s₂ : BicatSquare u₁ u₂ e₂ e₂'} {t₁ : BicatSquare u₁ u₀ f₁ f₁'}
    {t₂ : BicatSquare u₂ u₁ f₂ f₂'}
    (H₁ : IsNatural (BicatSquare.comp s₁ t₁) (idSides u₀) p₁.hom p₁'.hom)
    (H₂ : IsNatural (BicatSquare.comp s₂ t₂) (idSides u₁) p₂.hom p₂'.hom) :
    IsNatural (BicatSquare.comp (BicatSquare.comp s₁ s₂) (BicatSquare.comp t₂ t₁)) (idSides u₀)
      (cancelIso₂ p₁ p₂).hom (cancelIso₂ p₁' p₂').hom := by
  have k := (isNatural_comp_assoc s₁ s₂ (BicatSquare.comp t₂ t₁)).trans
    (((isNatural_refl s₁).comp ((isNatural_comp_assoc s₂ t₂ t₁).inv_cells.trans
      ((H₂.comp (isNatural_refl t₁)).trans (isNatural_idSides_comp t₁)))).trans H₁)
  convert k using 1 <;> simp

/-- The image of two cancellations, one inside the other. -/
theorem map_cancelIso₂ {C : Type u} [Bicategory.{w, v} C] (F : B ⥤ᵖ C) {a b c : B} {e₁ : a ⟶ b}
    {e₂ : b ⟶ c} {f₂ : c ⟶ b} {f₁ : b ⟶ a} (p₁ : e₁ ≫ f₁ ≅ 𝟙 a) (p₂ : e₂ ≫ f₂ ≅ 𝟙 b) :
    ((F.mapComp e₁ e₂).inv ▷ (F.map f₂ ≫ F.map f₁) ≫
        F.map (e₁ ≫ e₂) ◁ (F.mapComp f₂ f₁).inv) ≫
      ((F.mapComp (e₁ ≫ e₂) (f₂ ≫ f₁)).inv ≫ F.map₂ (cancelIso₂ p₁ p₂).hom ≫
        (F.mapId a).hom) =
    (cancelIso₂ ((F.mapComp e₁ f₁).symm ≪≫ F.map₂Iso p₁ ≪≫ F.mapId a)
      ((F.mapComp e₂ f₂).symm ≪≫ F.map₂Iso p₂ ≪≫ F.mapId b)).hom := by
  rw [← whisker_exchange]
  simp [BicatSquare.map₂_associator_inv]

/-- The square on inverse sides gives the 2-cell between the inverses of the composites. -/
theorem WeakInverse.isoInv_comp₃ {p q p' q' : B} {U : p ⟶ q} {U' : q ⟶ p} {V : p' ⟶ q'}
    {V' : q' ⟶ p'} {F : p ⟶ p'} {F' : p' ⟶ p} {G : q ⟶ q'} {G' : q' ⟶ q} (iU : WeakInverse U U')
    (iV : WeakInverse V V') (iF : WeakInverse F F') (iG : WeakInverse G G')
    (c : V ≅ F' ≫ U ≫ G) (hV : IsZigzag iV.unit.symm iV.counit)
    (hF : IsZigzag iF.unit.symm iF.counit) (hG : IsZigzag iG.counit iG.unit.symm) :
    WeakInverse.isoInv iV
        ((⟨iF.counit.symm, iF.unit.symm⟩ : WeakInverse F' F).comp₃ iU iG) c =
      (λ_ _).symm ≪≫ whiskerRightIso iG.counit.symm V' ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso G' (invertSides (whiskerLeftIso F c ≪⊗≫
          whiskerRightIso iF.unit.symm (U ≫ G) ≪⊗≫ Iso.refl _) iU iV) := by
  obtain ⟨ηV, εV⟩ := iV
  obtain ⟨ηF, εF⟩ := iF
  obtain ⟨ηG, εG⟩ := iG
  have zV' := hV
  simp only [IsZigzag, Iso.symm_hom] at zV'
  have zF := hF.inv_whisker
  simp only [Iso.symm_hom] at zF
  let W : 𝟙 p' ⟶ V ≫ G' ≫ U' ≫ F :=
    εF.inv ⊗≫ F' ◁ iU.unit.hom ▷ F ⊗≫ F' ◁ U ◁ ηG.hom ▷ (U' ≫ F) ⊗≫
      c.inv ▷ (G' ≫ U' ≫ F) ⊗≫ 𝟙 (V ≫ G' ≫ U' ≫ F)
  let σ : U ≫ G ⟶ F ≫ V := 𝟙 _ ⊗≫ ηF.hom ▷ (U ≫ G) ⊗≫ F ◁ c.inv ⊗≫ 𝟙 (F ≫ V)
  let σ' : F ≫ V ⟶ U ≫ G := 𝟙 _ ⊗≫ F ◁ c.hom ⊗≫ ηF.inv ▷ (U ≫ G) ⊗≫ 𝟙 (U ≫ G)
  have hσ : σ ≫ σ' = 𝟙 _ := by
    dsimp [σ, σ']
    calc
      _ = 𝟙 _ ⊗≫ ηF.hom ▷ (U ≫ G) ⊗≫ F ◁ (c.inv ≫ c.hom) ⊗≫ ηF.inv ▷ (U ≫ G) ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ (ηF.hom ≫ ηF.inv) ▷ (U ≫ G) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  let I : V' ⟶ G' ≫ U' ≫ F := 𝟙 _ ⊗≫ V' ◁ W ⊗≫ εV.hom ▷ (G' ≫ U' ≫ F) ⊗≫ 𝟙 (G' ≫ U' ≫ F)
  have hX : (invertSides (whiskerLeftIso F c ≪⊗≫ whiskerRightIso ηF.symm (U ≫ G) ≪⊗≫
        Iso.refl _ : BicatSquare U V F G) iU ⟨ηV, εV⟩).hom =
      𝟙 _ ⊗≫ G ◁ I ⊗≫ ηG.inv ▷ (U' ≫ F) ⊗≫ 𝟙 (U' ≫ F) := by
    refine whiskerLeft_injective_of_iso iU.counit ?_
    simp only [invertSides, WeakInverse.whiskerLeft_whiskerLeftPreimage]
    symm
    calc
      _ = 𝟙 _ ⊗≫ (σ ≫ σ') ▷ V' ⊗≫ U ◁ G ◁ V' ◁ W ⊗≫
            U ◁ G ◁ εV.hom ▷ (G' ≫ U' ≫ F) ⊗≫ U ◁ ηG.inv ▷ (U' ≫ F) ⊗≫ 𝟙 _ := by
        rw [hσ]; dsimp [I]; bicategory
      _ = 𝟙 _ ⊗≫ σ ▷ V' ⊗≫
            (σ' ▷ V' ≫ (U ≫ G) ◁ (𝟙 V' ⊗≫ V' ◁ W ⊗≫ εV.hom ▷ (G' ≫ U' ≫ F) ⊗≫
              𝟙 (G' ≫ U' ≫ F))) ⊗≫ U ◁ ηG.inv ▷ (U' ≫ F) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ σ ▷ V' ⊗≫ F ◁ V ◁ V' ◁ W ⊗≫
            F ◁ ((α_ V V' V).hom ≫ V ◁ εV.hom ≫ (ρ_ V).hom) ▷ (G' ≫ U' ≫ F) ⊗≫
            σ' ▷ (G' ≫ U' ≫ F) ⊗≫ U ◁ ηG.inv ▷ (U' ≫ F) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ σ ▷ V' ⊗≫ F ◁ ((V ≫ V') ◁ W ≫ ηV.inv ▷ (V ≫ G' ≫ U' ≫ F)) ⊗≫
            σ' ▷ (G' ≫ U' ≫ F) ⊗≫ U ◁ ηG.inv ▷ (U' ≫ F) ⊗≫ 𝟙 _ := by
        rw [← zV']; bicategory
      _ = 𝟙 _ ⊗≫ σ ▷ V' ⊗≫ F ◁ ηV.inv ⊗≫ F ◁ εF.inv ⊗≫
            F ◁ F' ◁ iU.unit.hom ▷ F ⊗≫ F ◁ F' ◁ U ◁ ηG.hom ▷ (U' ≫ F) ⊗≫
            F ◁ (c.inv ≫ c.hom) ▷ (G' ≫ U' ≫ F) ⊗≫
            ηF.inv ▷ (U ≫ G ≫ G' ≫ U' ≫ F) ⊗≫ U ◁ ηG.inv ▷ (U' ≫ F) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; dsimp [W, σ']; bicategory
      _ = 𝟙 _ ⊗≫ σ ▷ V' ⊗≫ F ◁ ηV.inv ⊗≫ F ◁ εF.inv ⊗≫
            ((F ≫ F') ◁ (iU.unit.hom ▷ F ⊗≫ U ◁ ηG.hom ▷ (U' ≫ F) ⊗≫
                𝟙 (U ≫ G ≫ G' ≫ U' ≫ F)) ≫ ηF.inv ▷ (U ≫ G ≫ G' ≫ U' ≫ F)) ⊗≫
            U ◁ ηG.inv ▷ (U' ≫ F) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ σ ▷ V' ⊗≫ F ◁ ηV.inv ⊗≫ (𝟙 F ⊗≫ F ◁ εF.inv ⊗≫ ηF.inv ▷ F ⊗≫ 𝟙 F) ⊗≫
            iU.unit.hom ▷ F ⊗≫ U ◁ (ηG.hom ≫ ηG.inv) ▷ (U' ≫ F) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = _ := by
        rw [zF, Iso.hom_inv_id]
        dsimp [σ, whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp,
          BicategoricalCoherence.iso]
        bicategory
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, hX]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (εG.inv ▷ V' ≫ (G' ≫ G) ◁ I) ⊗≫ G' ◁ ηG.inv ▷ (U' ≫ F) ⊗≫ 𝟙 _ := by
      dsimp [whiskerLeftIso, whiskerRightIso]
      bicategory
    _ = 𝟙 _ ⊗≫ I ⊗≫ (𝟙 G' ⊗≫ εG.inv ▷ G' ⊗≫ G' ◁ ηG.inv ⊗≫ 𝟙 G') ▷ (U' ≫ F) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      have zG' := hG.inv_whiskerRight
      simp only [Iso.symm_hom] at zG'
      rw [zG']
      dsimp [I, W, whiskerLeftIso, whiskerRightIso]
      bicategory

/-- The square on inverse sides with an identity in front gives the 2-cell between inverses. -/
theorem WeakInverse.isoInv_comp {p q p' : B} {U : p ⟶ q} {U' : q ⟶ p} {G : q ⟶ p'} {G' : p' ⟶ q}
    {V : p ⟶ p'} {V' : p' ⟶ p} (iU : WeakInverse U U') (iV : WeakInverse V V')
    (iG : WeakInverse G G') (c : V ≅ U ≫ G) (hV : IsZigzag iV.unit.symm iV.counit)
    (hG : IsZigzag iG.counit iG.unit.symm) :
    WeakInverse.isoInv iV (iU.comp iG) c =
      (λ_ _).symm ≪≫ whiskerRightIso iG.counit.symm V' ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso G' (invertSides (λ_ _ ≪≫ c : BicatSquare U V (𝟙 p) G) iU iV ≪≫
          ρ_ U') := by
  have h := WeakInverse.isoInv_comp₃ iU iV (⟨(λ_ _).symm, λ_ _⟩ : WeakInverse (𝟙 p) (𝟙 p)) iG
    (c ≪≫ (λ_ _).symm) hV (by simp [IsZigzag, unitors_equal]) hG
  refine Eq.trans ?_ ((congrArg (fun k => k ≪≫ whiskerLeftIso G' (ρ_ U'))
    (h.trans (congrArg (fun s => (λ_ _).symm ≪≫ whiskerRightIso iG.counit.symm V' ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso G' (invertSides s iU iV))
        (show _ = (λ_ _ ≪≫ c : BicatSquare U V (𝟙 p) G) from ?_)))).trans ?_)
  · ext
    dsimp [whiskerLeftIso, whiskerRightIso]
    bicategory
  · ext
    dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
    bicategory
  · ext
    simp

/-- A pseudofunctor keeps the 2-cell between inverses. -/
theorem WeakInverse.isoInv_map {C : Type u} [Bicategory.{w, v} C] (F : B ⥤ᵖ C) {a b : B}
    {f g : a ⟶ b} {f' g' : b ⟶ a} (i : WeakInverse f f') (j : WeakInverse g g') (p : f ≅ g) :
    WeakInverse.isoInv (i.map F) (j.map F) (F.map₂Iso p) =
      F.map₂Iso (WeakInverse.isoInv i j p) := by
  ext
  have hr : F.map₂ (ρ_ f').inv =
      (ρ_ _).inv ≫ F.map f' ◁ (F.mapId a).inv ≫ (F.mapComp f' (𝟙 a)).inv := by
    rw [← cancel_mono (F.map₂ (ρ_ f').hom), ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id,
      PrelaxFunctor.map₂_id, F.map₂_right_unitor]
    simp
  simp only [WeakInverse.isoInv, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂_comp,
    F.map₂_whisker_left,
    F.map₂_whisker_right, F.map₂_left_unitor, BicatSquare.map₂_associator_inv, hr]
  simp

end Canon
