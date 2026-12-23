import Canon.Other.Proofs.Lemmas.Category.Bicategory.Pseudofunctor.Three

/-!
# A contraction carried through a slide by a pseudofunctor

A 1-morphism inserted in front of the image of a crossing and removed behind it contracts by the
image of a zigzag. When the crossing is exchanged with the image along three slides, this
contraction is the image of the zigzag between the slides.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- An equality of word cells, written with composites of coherence. -/
theorem crossingWord_eq {q q' : B} (F : Pseudofunctor B B)
    (Sab : q ⟶ q') (Sba : q' ⟶ q) (Sbb : q ⟶ q) (Saa : F.obj q ⟶ F.obj q)
    (inv₀ : Sab ≫ Sba ≅ 𝟙 q) (nat : Saa ≫ F.map Sbb ≅ F.map Sbb ≫ Saa)
    (invaa : Saa ≫ Saa ≅ 𝟙 _)
    (ν : F.map (Sba ≫ Sbb ≫ Sab) ≅
      (F.map Sba ≫ Saa) ≫ F.map Sab ≫ F.map (Sba ≫ Sbb) ≫ Saa ≫ F.map Sab)
    (h : whiskerLeftIso Saa ((F.mapComp Sab (Sba ≫ Sbb ≫ Sab)).symm ≪≫
          F.map₂Iso ((α_ Sab Sba (Sbb ≫ Sab)).symm ≪≫ whiskerRightIso inv₀ (Sbb ≫ Sab) ≪≫ λ_ _) ≪≫
          (F.mapComp Sbb Sab).symm.symm) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso nat (F.map Sab) ≪≫ α_ _ _ _ ≪≫ (λ_ _).symm ≪≫
        whiskerRightIso ((F.mapId q).symm ≪≫ F.map₂Iso inv₀.symm ≪≫ (F.mapComp Sab Sba).symm.symm)
          _ ≪≫ α_ _ _ _ =
      whiskerLeftIso Saa (whiskerLeftIso (F.map Sab) ν) ≪≫
        whiskerLeftIso Saa (whiskerLeftIso (F.map Sab) (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
        whiskerLeftIso Saa (whiskerRightIso
          ((F.mapComp Sab Sba).symm ≪≫ F.map₂Iso inv₀ ≪≫ F.mapId q) _ ≪≫ λ_ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso invaa _ ≪≫ λ_ _ ≪≫
        whiskerLeftIso (F.map Sab) (whiskerRightIso (F.mapComp Sba Sbb).symm.symm _) ≪≫
        whiskerLeftIso (F.map Sab) (α_ _ _ _)) :
    𝟙 (Saa ≫ F.map Sab ≫ F.map (Sba ≫ Sbb ≫ Sab)) ⊗≫
        Saa ◁ ((F.mapComp Sab _).inv ≫
          F.map₂ ((α_ _ _ _).inv ≫ inv₀.hom ▷ _ ≫ (λ_ _).hom) ≫ (F.mapComp Sbb Sab).hom) ⊗≫
        nat.hom ▷ F.map Sab ⊗≫
        ((F.mapId q).inv ≫ F.map₂ inv₀.inv ≫ (F.mapComp Sab Sba).hom) ▷
          (F.map Sbb ≫ Saa ≫ F.map Sab) ⊗≫
        𝟙 (F.map Sab ≫ F.map Sba ≫ F.map Sbb ≫ Saa ≫ F.map Sab) =
      𝟙 (Saa ≫ F.map Sab ≫ F.map (Sba ≫ Sbb ≫ Sab)) ⊗≫ (Saa ≫ F.map Sab) ◁ ν.hom ⊗≫
        Saa ◁ ((F.mapComp Sab Sba).inv ≫ F.map₂ inv₀.hom ≫ (F.mapId q).hom) ▷
          (Saa ≫ F.map Sab ≫ F.map (Sba ≫ Sbb) ≫ Saa ≫ F.map Sab) ⊗≫
        invaa.hom ▷ (F.map Sab ≫ F.map (Sba ≫ Sbb) ≫ Saa ≫ F.map Sab) ⊗≫
        F.map Sab ◁ (F.mapComp Sba Sbb).hom ▷ (Saa ≫ F.map Sab) ⊗≫
        𝟙 (F.map Sab ≫ F.map Sba ≫ F.map Sbb ≫ Saa ≫ F.map Sab) := by
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom] at h'
  refine Eq.trans ?_ (h'.trans ?_)
  · bicategory
  · bicategory

/-- A contraction through three slides is the shifted image of the zigzag. -/
theorem cancel_eq_slides {p q q' : B} (F : Pseudofunctor B B) (C₀ : p ⟶ q)
    (Sab : q ⟶ q') (Sba : q' ⟶ q) (Sbb : q ⟶ q) (V₀ : q ⟶ p) (Wb : q' ⟶ p)
    (C : F.obj p ⟶ F.obj q') (V : F.obj q' ⟶ F.obj p) (Saa : F.obj q ⟶ F.obj q)
    (inv₀ : Sab ≫ Sba ≅ 𝟙 q) (evb : Sba ≫ Sbb ≫ V₀ ≅ Wb) (cusp : C₀ ≫ Sab ≫ Wb ≅ 𝟙 p)
    (slideC : F.map C₀ ≫ Saa ≫ F.map Sab ≅ C) (slideV : Saa ≫ F.map Sab ≫ V ≅ F.map V₀)
    (nat : Saa ≫ F.map Sbb ≅ F.map Sbb ≫ Saa) (invaa : Saa ≫ Saa ≅ 𝟙 _)
    (ν : F.map (Sba ≫ Sbb ≫ Sab) ≅
      (F.map Sba ≫ Saa) ≫ F.map Sab ≫ F.map (Sba ≫ Sbb) ≫ Saa ≫ F.map Sab)
    (hΩ : 𝟙 (Saa ≫ F.map Sab ≫ F.map (Sba ≫ Sbb ≫ Sab)) ⊗≫
        Saa ◁ ((F.mapComp Sab _).inv ≫
          F.map₂ ((α_ _ _ _).inv ≫ inv₀.hom ▷ _ ≫ (λ_ _).hom) ≫ (F.mapComp Sbb Sab).hom) ⊗≫
        nat.hom ▷ F.map Sab ⊗≫
        ((F.mapId q).inv ≫ F.map₂ inv₀.inv ≫ (F.mapComp Sab Sba).hom) ▷
          (F.map Sbb ≫ Saa ≫ F.map Sab) ⊗≫
        𝟙 (F.map Sab ≫ F.map Sba ≫ F.map Sbb ≫ Saa ≫ F.map Sab) =
      𝟙 (Saa ≫ F.map Sab ≫ F.map (Sba ≫ Sbb ≫ Sab)) ⊗≫ (Saa ≫ F.map Sab) ◁ ν.hom ⊗≫
        Saa ◁ ((F.mapComp Sab Sba).inv ≫ F.map₂ inv₀.hom ≫ (F.mapId q).hom) ▷
          (Saa ≫ F.map Sab ≫ F.map (Sba ≫ Sbb) ≫ Saa ≫ F.map Sab) ⊗≫
        invaa.hom ▷ (F.map Sab ≫ F.map (Sba ≫ Sbb) ≫ Saa ≫ F.map Sab) ⊗≫
        F.map Sab ◁ (F.mapComp Sba Sbb).hom ▷ (Saa ≫ F.map Sab) ⊗≫
        𝟙 (F.map Sab ≫ F.map Sba ≫ F.map Sbb ≫ Saa ≫ F.map Sab)) :
    𝟙 (C ≫ F.map (Sba ≫ Sbb ≫ Sab) ≫ V) ⊗≫
        slideC.inv ▷ (F.map (Sba ≫ Sbb ≫ Sab) ≫ V) ⊗≫
        (F.map C₀ ≫ Saa) ◁ ((F.mapComp Sab _).inv ≫
          F.map₂ ((α_ _ _ _).inv ≫ inv₀.hom ▷ _ ≫ (λ_ _).hom) ≫ (F.mapComp Sbb Sab).hom) ▷ V ⊗≫
        F.map C₀ ◁ nat.hom ▷ (F.map Sab ≫ V) ⊗≫
        (F.map C₀ ≫ F.map Sbb) ◁ slideV.hom ⊗≫
        ((map₃Iso F C₀ Sbb V₀).hom ≫
          F.map₂ (C₀ ◁ ((λ_ _).inv ≫ inv₀.inv ▷ _ ≫ (α_ _ _ _).hom ≫ Sab ◁ evb.hom) ≫ cusp.hom) ≫
          (F.mapId p).hom) =
      𝟙 (C ≫ F.map (Sba ≫ Sbb ≫ Sab) ≫ V) ⊗≫ C ◁ ν.hom ▷ V ⊗≫
        slideC.inv ▷ (F.map Sba ≫ Saa ≫ F.map Sab ≫ F.map (Sba ≫ Sbb) ≫ Saa ≫ F.map Sab ≫ V) ⊗≫
        (F.map C₀ ≫ Saa) ◁ ((F.mapComp Sab Sba).inv ≫ F.map₂ inv₀.hom ≫ (F.mapId q).hom) ▷
          (Saa ≫ F.map Sab ≫ F.map (Sba ≫ Sbb) ≫ Saa ≫ F.map Sab ≫ V) ⊗≫
        F.map C₀ ◁ invaa.hom ▷ (F.map Sab ≫ F.map (Sba ≫ Sbb) ≫ Saa ≫ F.map Sab ≫ V) ⊗≫
        (F.map C₀ ≫ F.map Sab) ◁ (F.map (Sba ≫ Sbb) ◁ slideV.hom ≫
          (F.mapComp (Sba ≫ Sbb) V₀).inv ≫ F.map₂ ((α_ _ _ _).hom ≫ evb.hom)) ⊗≫
        ((map₃Iso F C₀ Sab Wb).hom ≫ F.map₂ cusp.hom ≫ (F.mapId p).hom) := by
  calc
    _ = 𝟙 _ ⊗≫ slideC.inv ▷ (F.map (Sba ≫ Sbb ≫ Sab) ≫ V) ⊗≫
          F.map C₀ ◁ (𝟙 (Saa ≫ F.map Sab ≫ F.map (Sba ≫ Sbb ≫ Sab)) ⊗≫
            Saa ◁ ((F.mapComp Sab _).inv ≫
              F.map₂ ((α_ _ _ _).inv ≫ inv₀.hom ▷ _ ≫ (λ_ _).hom) ≫
              (F.mapComp Sbb Sab).hom) ⊗≫
            nat.hom ▷ F.map Sab ⊗≫
            ((F.mapId q).inv ≫ F.map₂ inv₀.inv ≫ (F.mapComp Sab Sba).hom) ▷
              (F.map Sbb ≫ Saa ≫ F.map Sab) ⊗≫
            𝟙 (F.map Sab ≫ F.map Sba ≫ F.map Sbb ≫ Saa ≫ F.map Sab)) ▷ V ⊗≫
          (F.map C₀ ≫ F.map Sab ≫ F.map Sba) ◁ (F.map Sbb ◁ slideV.hom) ⊗≫
          (F.map C₀ ≫ F.map Sab) ◁ ((F.map Sba) ◁ (F.mapComp Sbb V₀).inv ≫
            (F.mapComp Sba _).inv ≫ F.map₂ evb.hom) ⊗≫
          ((map₃Iso F C₀ Sab Wb).hom ≫ F.map₂ cusp.hom ≫ (F.mapId p).hom) := by
      have hX : (map₃Iso F C₀ Sbb V₀).hom ≫ F.map₂
            (C₀ ◁ ((λ_ _).inv ≫ inv₀.inv ▷ _ ≫ (α_ _ _ _).hom ≫ Sab ◁ evb.hom) ≫ cusp.hom) =
          F.map C₀ ◁ (𝟙 _ ⊗≫ ((F.mapId q).inv ≫ F.map₂ inv₀.inv ≫ (F.mapComp Sab Sba).hom) ▷
              (F.map Sbb ≫ F.map V₀) ⊗≫
            F.map Sab ◁ (F.map Sba ◁ (F.mapComp Sbb V₀).inv ≫ (F.mapComp Sba _).inv ≫
              F.map₂ evb.hom) ⊗≫ 𝟙 (F.map Sab ≫ F.map Wb)) ≫
            (map₃Iso F C₀ Sab Wb).hom ≫ F.map₂ cusp.hom := by
        have hl : F.map₂ (λ_ (Sbb ≫ V₀)).inv = (λ_ _).inv ≫ (F.mapId q).inv ▷ _ ≫
            (F.mapComp (𝟙 q) (Sbb ≫ V₀)).inv := by
          have h : F.map₂Iso (λ_ (Sbb ≫ V₀)) =
              F.mapComp (𝟙 q) (Sbb ≫ V₀) ≪≫ whiskerRightIso (F.mapId q) _ ≪≫ λ_ _ :=
            Iso.ext (by simp [F.map₂_left_unitor])
          simpa using congrArg Iso.inv h
        simp [bicategoricalComp, F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_associator,
          BicatSquare.map₂_associator_inv, hl]
        simp only [← Bicategory.whiskerLeft_comp_assoc]
        congr 2
        calc
          _ = 𝟙 _ ⊗≫ ((F.mapComp Sbb V₀).inv ≫ 𝟙 _) ⊗≫
                ((F.mapId q).inv ▷ F.map (Sbb ≫ V₀) ≫ F.map (𝟙 q) ◁ (F.mapComp Sbb V₀).hom) ⊗≫
                F.map₂ inv₀.inv ▷ (F.map Sbb ≫ F.map V₀) ⊗≫
                (F.map (Sab ≫ Sba) ◁ (F.mapComp Sbb V₀).inv ≫
                  (F.mapComp Sab Sba).hom ▷ F.map (Sbb ≫ V₀)) ⊗≫
                F.map Sab ◁ ((F.mapComp Sba (Sbb ≫ V₀)).inv ≫ F.map₂ evb.hom) ⊗≫
                (F.mapComp Sab Wb).inv := by bicategory
          _ = 𝟙 _ ⊗≫ ((F.mapComp Sbb V₀).inv ≫ (F.mapComp Sbb V₀).hom) ⊗≫
                (F.mapId q).inv ▷ (F.map Sbb ≫ F.map V₀) ⊗≫
                F.map₂ inv₀.inv ▷ (F.map Sbb ≫ F.map V₀) ⊗≫
                (F.mapComp Sab Sba).hom ▷ (F.map Sbb ≫ F.map V₀) ⊗≫
                F.map Sab ◁ (F.map Sba ◁ (F.mapComp Sbb V₀).inv ≫
                  (F.mapComp Sba (Sbb ≫ V₀)).inv ≫ F.map₂ evb.hom) ⊗≫
                (F.mapComp Sab Wb).inv := by
            rw [← whisker_exchange, whisker_exchange (F.mapComp Sab Sba).hom]
            bicategory
          _ = _ := by rw [Iso.inv_hom_id]; bicategory
      rw [reassoc_of% hX]
      calc
        _ = 𝟙 _ ⊗≫ slideC.inv ▷ (F.map (Sba ≫ Sbb ≫ Sab) ≫ V) ⊗≫
              F.map C₀ ◁ (𝟙 (Saa ≫ F.map Sab ≫ F.map (Sba ≫ Sbb ≫ Sab)) ⊗≫
                Saa ◁ ((F.mapComp Sab _).inv ≫
                  F.map₂ ((α_ _ _ _).inv ≫ inv₀.hom ▷ _ ≫ (λ_ _).hom) ≫
                  (F.mapComp Sbb Sab).hom) ⊗≫
                nat.hom ▷ F.map Sab) ▷ V ⊗≫
              F.map C₀ ◁ ((𝟙 (F.obj q)) ◁ (F.map Sbb ◁ slideV.hom) ≫
                ((F.mapId q).inv ≫ F.map₂ inv₀.inv ≫ (F.mapComp Sab Sba).hom) ▷
                  (F.map Sbb ≫ F.map V₀)) ⊗≫
              (F.map C₀ ≫ F.map Sab) ◁ ((F.map Sba) ◁ (F.mapComp Sbb V₀).inv ≫
                (F.mapComp Sba _).inv ≫ F.map₂ evb.hom) ⊗≫
              ((map₃Iso F C₀ Sab Wb).hom ≫ F.map₂ cusp.hom ≫ (F.mapId p).hom) := by
          dsimp [map₃Iso, whiskerLeftIso]; bicategory
        _ = _ := by
          dsimp [map₃Iso, whiskerLeftIso]
          rw [whisker_exchange]; bicategory
    _ = _ := by
      rw [hΩ]
      have hA : (F.mapComp Sba Sbb).hom ▷ F.map V₀ ⊗≫ F.map Sba ◁ (F.mapComp Sbb V₀).inv ≫
          (F.mapComp Sba _).inv ≫ F.map₂ evb.hom =
          (F.mapComp (Sba ≫ Sbb) V₀).inv ≫ F.map₂ ((α_ _ _ _).hom ≫ evb.hom) := by
        simp [bicategoricalComp, F.map₂_associator]
      calc
        _ = 𝟙 _ ⊗≫ (slideC.inv ▷ (F.map (Sba ≫ Sbb ≫ Sab)) ≫
              (F.map C₀ ≫ Saa ≫ F.map Sab) ◁ ν.hom) ▷ V ⊗≫
              (F.map C₀ ≫ Saa) ◁ ((F.mapComp Sab Sba).inv ≫ F.map₂ inv₀.hom ≫ (F.mapId q).hom) ▷
                (Saa ≫ F.map Sab ≫ F.map (Sba ≫ Sbb) ≫ Saa ≫ F.map Sab ≫ V) ⊗≫
              F.map C₀ ◁ invaa.hom ▷
                (F.map Sab ≫ F.map (Sba ≫ Sbb) ≫ Saa ≫ F.map Sab ≫ V) ⊗≫
              (F.map C₀ ≫ F.map Sab) ◁ ((F.mapComp Sba Sbb).hom ▷ (Saa ≫ F.map Sab ≫ V) ≫
                (F.map Sba ≫ F.map Sbb) ◁ slideV.hom) ⊗≫
              (F.map C₀ ≫ F.map Sab) ◁ ((F.map Sba) ◁ (F.mapComp Sbb V₀).inv ≫
                (F.mapComp Sba _).inv ≫ F.map₂ evb.hom) ⊗≫
              ((map₃Iso F C₀ Sab Wb).hom ≫ F.map₂ cusp.hom ≫ (F.mapId p).hom) := by
          dsimp [map₃Iso, whiskerLeftIso]; bicategory
        _ = 𝟙 _ ⊗≫ C ◁ ν.hom ▷ V ⊗≫
              slideC.inv ▷ (F.map Sba ≫ Saa ≫ F.map Sab ≫ F.map (Sba ≫ Sbb) ≫ Saa ≫ F.map Sab ≫
                V) ⊗≫
              (F.map C₀ ≫ Saa) ◁ ((F.mapComp Sab Sba).inv ≫ F.map₂ inv₀.hom ≫ (F.mapId q).hom) ▷
                (Saa ≫ F.map Sab ≫ F.map (Sba ≫ Sbb) ≫ Saa ≫ F.map Sab ≫ V) ⊗≫
              F.map C₀ ◁ invaa.hom ▷
                (F.map Sab ≫ F.map (Sba ≫ Sbb) ≫ Saa ≫ F.map Sab ≫ V) ⊗≫
              (F.map C₀ ≫ F.map Sab) ◁ (F.map (Sba ≫ Sbb) ◁ slideV.hom ≫
                ((F.mapComp Sba Sbb).hom ▷ F.map V₀ ⊗≫ F.map Sba ◁ (F.mapComp Sbb V₀).inv ≫
                  (F.mapComp Sba _).inv ≫ F.map₂ evb.hom)) ⊗≫
              ((map₃Iso F C₀ Sab Wb).hom ≫ F.map₂ cusp.hom ≫ (F.mapId p).hom) := by
          dsimp [map₃Iso, whiskerLeftIso]
          rw [← whisker_exchange slideC.inv ν.hom, ← whisker_exchange (F.mapComp Sba Sbb).hom]
          bicategory
        _ = _ := by rw [hA]

/-- A contraction through three slides, with the slid insertion composed of three
1-morphisms, is the shifted image of the zigzag. -/
theorem cancel_eq_shift {p q q' : B} (F : Pseudofunctor B B) (C₀ : p ⟶ q)
    (Sab : q ⟶ q') (Sba : q' ⟶ q) (Sbb : q ⟶ q) (V₀ : q ⟶ p) (Wb : q' ⟶ p)
    {u u' : B} (C₁ : F.obj p ⟶ u) (C₂ : u ⟶ u') (C₃ : u' ⟶ F.obj q') (V : F.obj q' ⟶ F.obj p)
    {r r' : B} (A₁ : F.obj q ⟶ r) (A₂ : r ⟶ r') (A₃ : r' ⟶ F.obj q)
    (inv₀ : Sab ≫ Sba ≅ 𝟙 q) (evb : Sba ≫ Sbb ≫ V₀ ≅ Wb) (cusp : C₀ ≫ Sab ≫ Wb ≅ 𝟙 p)
    (slideC : F.map C₀ ≫ (A₁ ≫ A₂ ≫ A₃) ≫ F.map Sab ≅ (C₁ ≫ C₂ ≫ C₃))
    (slideV : (A₁ ≫ A₂ ≫ A₃) ≫ F.map Sab ≫ V ≅ F.map V₀)
    (nat : (A₁ ≫ A₂ ≫ A₃) ≫ F.map Sbb ≅ F.map Sbb ≫ (A₁ ≫ A₂ ≫ A₃))
    (invaa : (A₁ ≫ A₂ ≫ A₃) ≫ (A₁ ≫ A₂ ≫ A₃) ≅ 𝟙 _)
    (ν : F.map (Sba ≫ Sbb ≫ Sab) ≅
      (F.map Sba ≫ (A₁ ≫ A₂ ≫ A₃)) ≫ F.map Sab ≫ F.map (Sba ≫ Sbb) ≫ (A₁ ≫ A₂ ≫ A₃) ≫ F.map Sab)
    (h : whiskerLeftIso (A₁ ≫ A₂ ≫ A₃) ((F.mapComp Sab (Sba ≫ Sbb ≫ Sab)).symm ≪≫
          F.map₂Iso ((α_ Sab Sba (Sbb ≫ Sab)).symm ≪≫ whiskerRightIso inv₀ (Sbb ≫ Sab) ≪≫ λ_ _) ≪≫
          (F.mapComp Sbb Sab).symm.symm) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso nat (F.map Sab) ≪≫ α_ _ _ _ ≪≫ (λ_ _).symm ≪≫
        whiskerRightIso ((F.mapId q).symm ≪≫ F.map₂Iso inv₀.symm ≪≫ (F.mapComp Sab Sba).symm.symm)
          _ ≪≫ α_ _ _ _ =
      whiskerLeftIso (A₁ ≫ A₂ ≫ A₃) (whiskerLeftIso (F.map Sab) ν) ≪≫
        whiskerLeftIso (A₁ ≫ A₂ ≫ A₃) (whiskerLeftIso (F.map Sab) (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
        whiskerLeftIso (A₁ ≫ A₂ ≫ A₃) (whiskerRightIso
          ((F.mapComp Sab Sba).symm ≪≫ F.map₂Iso inv₀ ≪≫ F.mapId q) _ ≪≫ λ_ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso invaa _ ≪≫ λ_ _ ≪≫
        whiskerLeftIso (F.map Sab) (whiskerRightIso (F.mapComp Sba Sbb).symm.symm _) ≪≫
        whiskerLeftIso (F.map Sab) (α_ _ _ _)) :
    (whiskerRightIso slideC.symm (F.map (Sba ≫ Sbb ≫ Sab) ≫ V) ≪⊗≫
        whiskerLeftIso (F.map C₀ ≫ (A₁ ≫ A₂ ≫ A₃)) (whiskerRightIso
          ((F.mapComp Sab _).symm ≪≫
            F.map₂Iso ((α_ _ _ _).symm ≪≫ whiskerRightIso inv₀ _ ≪≫ λ_ _) ≪≫
            (F.mapComp Sbb Sab).symm.symm) V) ≪⊗≫
        whiskerLeftIso (F.map C₀) (whiskerRightIso nat (F.map Sab ≫ V)) ≪⊗≫
        whiskerLeftIso (F.map C₀ ≫ F.map Sbb) slideV ≪⊗≫
        (map₃Iso F C₀ Sbb V₀ ≪≫ F.map₂Iso (whiskerLeftIso C₀
          ((λ_ _).symm ≪≫ whiskerRightIso inv₀.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso Sab evb) ≪≫
            cusp) ≪≫ F.mapId p)).hom =
      𝟙 _ ⊗≫ (C₁ ≫ C₂ ≫ C₃) ◁ ν.hom ▷ V ⊗≫
        (whiskerRightIso slideC.symm (F.map Sba ≫ (A₁ ≫ A₂ ≫ A₃)) ≪⊗≫
          whiskerLeftIso (F.map C₀ ≫ (A₁ ≫ A₂ ≫ A₃)) (whiskerRightIso
            ((F.mapComp Sab Sba).symm ≪≫ F.map₂Iso inv₀ ≪≫ F.mapId q) (A₁ ≫ A₂ ≫ A₃)) ≪⊗≫
          whiskerLeftIso (F.map C₀) invaa ≪≫ ρ_ _).symm.inv ▷
          ((F.map Sab ≫ F.map (Sba ≫ Sbb) ≫ (A₁ ≫ A₂ ≫ A₃) ≫ F.map Sab) ≫ V) ⊗≫
        F.map C₀ ◁ F.map Sab ◁ (F.map (Sba ≫ Sbb) ◁ slideV.hom ≫
          (F.mapComp (Sba ≫ Sbb) V₀).inv ≫ F.map₂ ((α_ _ _ _).hom ≫ evb.hom)) ⊗≫
        ((map₃Iso F C₀ Sab Wb).hom ≫ F.map₂ cusp.hom ≫ (F.mapId p).hom) := by
  dsimp [bicategoricalIsoComp, bicategoricalIso, whiskerLeftIso, whiskerRightIso]
  refine Eq.trans ?_ ((cancel_eq_slides F C₀ Sab Sba Sbb V₀ Wb (C₁ ≫ C₂ ≫ C₃) V
    (A₁ ≫ A₂ ≫ A₃) inv₀ evb cusp slideC slideV
    nat invaa ν (crossingWord_eq F Sab Sba Sbb _ inv₀ nat invaa ν h)).trans ?_)
  · dsimp [map₃Iso, whiskerLeftIso]
    bicategory
  · dsimp [map₃Iso, whiskerLeftIso]
    bicategory

end Canon
