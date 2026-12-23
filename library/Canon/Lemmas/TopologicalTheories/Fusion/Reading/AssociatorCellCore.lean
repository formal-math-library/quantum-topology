/-
The cell of an associator from readings of its factors.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Basic
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Composites
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Trivialised

/-!
# The associator cell from readings

The cell of an associator between threefold composite half-braidings is pasted from nine cells.
When these read as coherence along isomorphisms that make the associators identities, the cell
reads as coherence.

* `FarTopology.Fusion.core_associatorCell`: the statement over plain cells.
* `FarTopology.Fusion.core_imageFactors`: five factors of a read image, with the units removed.
* `FarTopology.Fusion.core_associatorSquare`: the resulting square is an identity square.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {Q : Type u} [Bicategory.{w, v} Q]

/-- **The cell of an associator from readings.** -/
theorem core_associatorCell {p₀ p₁ p₂ p₃ : Q}
    {T₀ A₁ L₁ B₁ B₂ : p₀ ⟶ p₀} {C₁ C₂ C₃ C₄ L₃ : p₁ ⟶ p₁} {C₅ L₅ B C₆ C₇ : p₂ ⟶ p₂}
    {C₈ A₃ D₁ D₂ T' : p₃ ⟶ p₃} {L₂ L₂' E₁ : p₀ ⟶ p₁} {L₄ L₄' E₂ : p₁ ⟶ p₂}
    {R R' E₃ : p₂ ⟶ p₃} {L EL : p₀ ⟶ p₂} {N : p₁ ⟶ p₃}
    {eT₀ : T₀ ≅ 𝟙 p₀} {eA₁ : A₁ ≅ 𝟙 p₀} {eL₁ : L₁ ≅ 𝟙 p₀} {eB₁ : B₁ ≅ 𝟙 p₀}
    {eB₂ : B₂ ≅ 𝟙 p₀} {eC₁ : C₁ ≅ 𝟙 p₁} {eC₂ : C₂ ≅ 𝟙 p₁} {eC₃ : C₃ ≅ 𝟙 p₁}
    {eC₄ : C₄ ≅ 𝟙 p₁} {eL₃ : L₃ ≅ 𝟙 p₁} {eC₅ : C₅ ≅ 𝟙 p₂} {eL₅ : L₅ ≅ 𝟙 p₂}
    {eB : B ≅ 𝟙 p₂} {eC₆ : C₆ ≅ 𝟙 p₂} {eC₇ : C₇ ≅ 𝟙 p₂} {eC₈ : C₈ ≅ 𝟙 p₃}
    {eA₃ : A₃ ≅ 𝟙 p₃} {eD₁ : D₁ ≅ 𝟙 p₃} {eD₂ : D₂ ≅ 𝟙 p₃} {eT' : T' ≅ 𝟙 p₃}
    {eL₂ : L₂ ≅ E₁} {eL₂' : L₂' ≅ E₁} {eL₄ : L₄ ≅ E₂} {eL₄' : L₄' ≅ E₂} {eR : R ≅ E₃}
    {eR' : R' ≅ E₃} {eL : L ≅ EL} {eN : N ≅ E₂ ≫ E₃} (ν : EL ≅ E₁ ≫ E₂)
    (μL : L ≅ L₁ ≫ L₂ ≫ L₃ ≫ L₄ ≫ L₅) (π₁ : T₀ ≫ A₁ ≫ L₁ ≅ B₁ ≫ B₂)
    (n₂ : B₂ ≫ L₂ ≅ L₂' ≫ C₁) (q₁ : C₁ ≫ L₃ ≅ C₂ ≫ C₃ ≫ C₄) (n₄ : C₄ ≫ L₄ ≅ L₄' ≫ C₅)
    (q₂ : C₅ ≫ L₅ ≫ B ≅ C₆ ≫ C₇) (n₃ : C₇ ≫ R ≅ R' ≫ C₈) (π₂ : C₈ ≫ A₃ ≅ D₁ ≫ D₂ ≫ T')
    (μR : C₃ ≫ L₄' ≫ C₆ ≫ R' ≫ D₁ ≅ N)
    (hL : Reads μL.hom eL
      (readComp eL₁ (readComp eL₂ (readComp eL₃ (readComp eL₄ eL₅))))
      (𝟙 EL ⊗≫ ν.hom ⊗≫ 𝟙 (𝟙 p₀ ≫ E₁ ≫ 𝟙 p₁ ≫ E₂ ≫ 𝟙 p₂)))
    (hπ₁ : Reads π₁.hom (readComp eT₀ (readComp eA₁ eL₁)) (readComp eB₁ eB₂)
      (𝟙 (𝟙 p₀ ≫ 𝟙 p₀ ≫ 𝟙 p₀) ⊗≫ 𝟙 (𝟙 p₀ ≫ 𝟙 p₀)))
    (hn₂ : Reads n₂.hom (readComp eB₂ eL₂) (readComp eL₂' eC₁) ((λ_ E₁).hom ≫ (ρ_ E₁).inv))
    (hq₁ : Reads q₁.hom (readComp eC₁ eL₃) (readComp eC₂ (readComp eC₃ eC₄))
      (𝟙 (𝟙 p₁ ≫ 𝟙 p₁) ⊗≫ 𝟙 (𝟙 p₁ ≫ 𝟙 p₁ ≫ 𝟙 p₁)))
    (hn₄ : Reads n₄.hom (readComp eC₄ eL₄) (readComp eL₄' eC₅) ((λ_ E₂).hom ≫ (ρ_ E₂).inv))
    (hq₂ : Reads q₂.hom (readComp eC₅ (readComp eL₅ eB)) (readComp eC₆ eC₇)
      (𝟙 (𝟙 p₂ ≫ 𝟙 p₂ ≫ 𝟙 p₂) ⊗≫ 𝟙 (𝟙 p₂ ≫ 𝟙 p₂)))
    (hn₃ : Reads n₃.hom (readComp eC₇ eR) (readComp eR' eC₈) ((λ_ E₃).hom ≫ (ρ_ E₃).inv))
    (hπ₂ : Reads π₂.hom (readComp eC₈ eA₃) (readComp eD₁ (readComp eD₂ eT'))
      (𝟙 (𝟙 p₃ ≫ 𝟙 p₃) ⊗≫ 𝟙 (𝟙 p₃ ≫ 𝟙 p₃ ≫ 𝟙 p₃)))
    (hR : Reads μR.hom
      (readComp eC₃ (readComp eL₄' (readComp eC₆ (readComp eR' eD₁)))) eN
      (𝟙 (𝟙 p₁ ≫ E₂ ≫ 𝟙 p₂ ≫ E₃ ≫ 𝟙 p₃) ⊗≫ 𝟙 (E₂ ≫ E₃))) :
    Reads (whiskerLeftIso T₀ (whiskerLeftIso A₁ (whiskerRightIso μL (B ≫ R ≫ A₃))) ≪⊗≫
        whiskerRightIso π₁ (L₂ ≫ L₃ ≫ L₄ ≫ L₅ ≫ B ≫ R ≫ A₃) ≪⊗≫
        whiskerLeftIso B₁ (whiskerRightIso n₂ (L₃ ≫ L₄ ≫ L₅ ≫ B ≫ R ≫ A₃)) ≪⊗≫
        whiskerLeftIso (B₁ ≫ L₂') (whiskerRightIso q₁ (L₄ ≫ L₅ ≫ B ≫ R ≫ A₃)) ≪⊗≫
        whiskerLeftIso (B₁ ≫ L₂' ≫ C₂ ≫ C₃) (whiskerRightIso n₄ (L₅ ≫ B ≫ R ≫ A₃)) ≪⊗≫
        whiskerLeftIso (B₁ ≫ L₂' ≫ C₂ ≫ C₃ ≫ L₄') (whiskerRightIso q₂ (R ≫ A₃)) ≪⊗≫
        whiskerLeftIso (B₁ ≫ L₂' ≫ C₂ ≫ C₃ ≫ L₄' ≫ C₆) (whiskerRightIso n₃ A₃) ≪⊗≫
        whiskerLeftIso (B₁ ≫ L₂' ≫ C₂ ≫ C₃ ≫ L₄' ≫ C₆ ≫ R') π₂ ≪⊗≫
        whiskerLeftIso (B₁ ≫ L₂' ≫ C₂) (whiskerRightIso μR (D₂ ≫ T')) ≪⊗≫
        Iso.refl ((B₁ ≫ L₂' ≫ C₂ ≫ N ≫ D₂) ≫ T')).hom
      (readComp eT₀ (readComp eA₁ (readComp eL (readComp eB (readComp eR eA₃)))))
      (readComp (readComp eB₁ (readComp eL₂' (readComp eC₂ (readComp eN eD₂)))) eT')
      (𝟙 (𝟙 p₀ ≫ 𝟙 p₀ ≫ EL ≫ 𝟙 p₂ ≫ E₃ ≫ 𝟙 p₃) ⊗≫ ν.hom ▷ E₃ ⊗≫
        𝟙 ((𝟙 p₀ ≫ E₁ ≫ 𝟙 p₁ ≫ (E₂ ≫ E₃) ≫ 𝟙 p₃) ≫ 𝟙 p₃)) := by
  refine ((
    -- the image of the composite
    (hL.whiskerRight.comp (Reads.associator.comp (Reads.associator.whiskerLeft.comp
      (Reads.associator.whiskerLeft.whiskerLeft.comp
        Reads.associator.whiskerLeft.whiskerLeft.whiskerLeft)))).whiskerLeft.whiskerLeft.comp <|
    -- the first pentagon
    (Reads.associator_inv.whiskerLeft).comp <| Reads.associator_inv.comp <|
    hπ₁.whiskerRight.comp <| Reads.associator.comp <|
    -- the first passing
    Reads.associator_inv.whiskerLeft.comp <| hn₂.whiskerRight.whiskerLeft.comp <|
    Reads.associator.whiskerLeft.comp <|
    -- the pentagon on the right
    Reads.associator_inv.whiskerLeft.whiskerLeft.comp <|
    hq₁.whiskerRight.whiskerLeft.whiskerLeft.comp <|
    Reads.associator.whiskerLeft.whiskerLeft.comp <|
    Reads.associator.whiskerLeft.whiskerLeft.whiskerLeft.comp <|
    -- the second passing
    Reads.associator_inv.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.comp <|
    hn₄.whiskerRight.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.comp <|
    Reads.associator.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.comp <|
    -- the pentagon on the left
  Reads.associator_inv.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.comp
      <|
    Reads.associator_inv.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.comp <|
    hq₂.whiskerRight.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.comp <|
    Reads.associator.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.comp <|
    -- the third passing
  Reads.associator_inv.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.comp
      <|
    hn₃.whiskerRight.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.comp <|
    Reads.associator.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.comp <|
    -- the last pentagon
    hπ₂.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.comp <|
    -- the five factors joined
  Reads.associator_inv.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.comp
      <|
    Reads.associator_inv.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.comp <|
    Reads.associator_inv.whiskerLeft.whiskerLeft.whiskerLeft.whiskerLeft.comp <|
    Reads.associator_inv.whiskerLeft.whiskerLeft.whiskerLeft.comp <|
    hR.whiskerRight.whiskerLeft.whiskerLeft.whiskerLeft.comp <|
    -- the last leg
    Reads.associator_inv.whiskerLeft.whiskerLeft.whiskerLeft.comp <|
    Reads.associator_inv.whiskerLeft.whiskerLeft.comp <|
    Reads.associator_inv.whiskerLeft.comp Reads.associator_inv)).of_eq ?_ ?_
  · simp only [bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.refl_hom, Category.comp_id]
    bicategory
  · bicategory

/-- The composition constraint reads as the composition constraint. -/
theorem core_reads_mapComp {P : Type u₁} [Bicategory.{w₁, v₁} P] (G : P ⥤ᵖ Q) {p q r : P}
    {f f' : p ⟶ q} {g g' : q ⟶ r} (e : f ≅ f') (e' : g ≅ g') :
    Reads (G.mapComp f g).hom (G.map₂Iso (readComp e e'))
      (readComp (G.map₂Iso e) (G.map₂Iso e')) (G.mapComp f' g').hom := by
  unfold Reads
  simp only [readComp, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- A composite of a read iterated composite, with the units removed. -/
theorem core_mapComp5 {P : Type u₁} [Bicategory.{w₁, v₁} P] (G : P ⥤ᵖ Q) {p q r : P}
    (f : p ⟶ q) (g : q ⟶ r) :
    Reads ((G.mapComp (𝟙 p) (f ≫ 𝟙 q ≫ g ≫ 𝟙 r)).hom ≫
        G.map (𝟙 p) ◁ ((G.mapComp f (𝟙 q ≫ g ≫ 𝟙 r)).hom ≫
          G.map f ◁ ((G.mapComp (𝟙 q) (g ≫ 𝟙 r)).hom ≫
            G.map (𝟙 q) ◁ (G.mapComp g (𝟙 r)).hom)))
      (G.map₂Iso (λ_ (f ≫ 𝟙 q ≫ g ≫ 𝟙 r) ≪≫ whiskerLeftIso f (λ_ (g ≫ 𝟙 r) ≪≫ ρ_ g)))
      (readComp (G.mapId p) (readComp (Iso.refl (G.map f))
        (readComp (G.mapId q) (readComp (Iso.refl (G.map g)) (G.mapId r)))))
      ((G.mapComp f g).hom ⊗≫
        𝟙 (𝟙 (G.obj p) ≫ G.map f ≫ 𝟙 (G.obj q) ≫ G.map g ≫ 𝟙 (G.obj r))) := by
  simp only [Reads, readComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_left_unitor, Pseudofunctor.map₂_right_unitor, Category.assoc,
    id_whiskerRight, Category.id_comp, Category.comp_id, Bicategory.whiskerLeft_comp,
    Iso.inv_hom_id_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (G.mapComp (𝟙 p) (f ≫ 𝟙 q ≫ g ≫ 𝟙 r)).hom ⊗≫
          (G.map (𝟙 p) ◁ ((G.mapComp f (𝟙 q ≫ g ≫ 𝟙 r)).hom ≫
              G.map f ◁ ((G.mapComp (𝟙 q) (g ≫ 𝟙 r)).hom ≫
                G.map (𝟙 q) ◁ (G.mapComp g (𝟙 r)).hom)) ≫
            (G.mapId p).hom ▷ _) ⊗≫
          G.map f ◁ ((G.mapId q).hom ▷ (G.map g ≫ G.map (𝟙 r))) ⊗≫
          G.map f ◁ G.map g ◁ (G.mapId r).hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (G.mapComp (𝟙 p) (f ≫ 𝟙 q ≫ g ≫ 𝟙 r)).hom ⊗≫
          (G.mapId p).hom ▷ G.map (f ≫ 𝟙 q ≫ g ≫ 𝟙 r) ⊗≫
          (G.mapComp f (𝟙 q ≫ g ≫ 𝟙 r)).hom ⊗≫ G.map f ◁ (G.mapComp (𝟙 q) (g ≫ 𝟙 r)).hom ⊗≫
          G.map f ◁ (G.map (𝟙 q) ◁ (G.mapComp g (𝟙 r)).hom ≫
            (G.mapId q).hom ▷ (G.map g ≫ G.map (𝟙 r))) ⊗≫
          G.map f ◁ G.map g ◁ (G.mapId r).hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A read naturality with a change of the first factor. -/
theorem core_natChange {p q : Q} {W W' E : p ⟶ q} {Aq : q ⟶ q} {Ap : p ⟶ p} {V : p ⟶ q}
    {eA : Aq ≅ 𝟙 q} {eA₀ : Ap ≅ 𝟙 p} {e : W' ≅ E} {e' : V ≅ E} {T : W ≅ W'}
    {N : W ≫ Aq ≅ Ap ≫ V}
    (h : Reads N.hom (readComp (T ≪≫ e) eA) (readComp eA₀ e') ((ρ_ E).hom ≫ (λ_ E).inv)) :
    Reads (N.symm ≪≫ whiskerRightIso T Aq).hom (readComp eA₀ e') (readComp e eA)
      ((λ_ E).hom ≫ (ρ_ E).inv) := by
  have h' : Reads N.inv (readComp eA₀ e') (readComp (T ≪≫ e) eA)
      ((λ_ E).hom ≫ (ρ_ E).inv) :=
    Reads.inv (η' := ρ_ E ≪≫ (λ_ E).symm) h
  unfold Reads at *
  simp only [readComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, comp_whiskerRight,
    whiskerLeftIso_hom, Category.assoc] at h' ⊢
  exact h'

/-- A read naturality with a change of the last factor. -/
theorem core_natChangeRight {p q : Q} {W E : p ⟶ q} {Aq : q ⟶ q} {Ap : p ⟶ p} {V V' : p ⟶ q}
    {eA : Aq ≅ 𝟙 q} {eA₀ : Ap ≅ 𝟙 p} {e : W ≅ E} {e' : V' ≅ E} {T : V ≅ V'}
    {T₀ : V' ≅ V} (hT : T₀.hom = T.inv) {N : W ≫ Aq ≅ Ap ≫ V}
    (h : Reads N.hom (readComp e eA) (readComp eA₀ (T ≪≫ e')) ((ρ_ E).hom ≫ (λ_ E).inv)) :
    Reads (whiskerLeftIso Ap T₀ ≪≫ N.symm).hom (readComp eA₀ e') (readComp e eA)
      ((λ_ E).hom ≫ (ρ_ E).inv) := by
  have h' : Reads N.inv (readComp eA₀ (T ≪≫ e')) (readComp e eA)
      ((λ_ E).hom ≫ (ρ_ E).inv) :=
    Reads.inv (η' := ρ_ E ≪≫ (λ_ E).symm) h
  unfold Reads at *
  simp only [readComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc, Bicategory.whiskerLeft_comp] at h' ⊢
  rw [h', hT, whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc,
    ← Bicategory.whiskerLeft_comp_assoc, Category.assoc, Iso.inv_hom_id_assoc]

/-- The square of a cell that reads as coherence is an identity square. -/
theorem core_associatorSquare {p q : Q} {T₀ : p ⟶ p} {T' J : q ⟶ q} {Rf Lf U V E : p ⟶ q}
    {r₀' : T₀ ≅ 𝟙 p} (r₀ : T₀ ≅ 𝟙 p) (l₀ : T' ≅ J) (mi : J ≅ 𝟙 q) (u : Rf ≅ U) (v : Lf ≅ V)
    (u' : U ≅ E) (v' : V ≅ E) {eR : Rf ≅ E} {eL : Lf ≅ E} (hu : eR = u ≪≫ u') (hv : eL = v ≪≫ v')
    (κ : T₀ ≫ Rf ≅ Lf ≫ T') {η' : 𝟙 p ≫ U ⟶ V ≫ 𝟙 q}
    (hr : r₀' = r₀) (hκ : Reads κ.hom (readComp r₀' u) (readComp v (l₀ ≪≫ mi)) η')
    (hη : η' ≫ v'.hom ▷ 𝟙 q ≫ (ρ_ E).hom = 𝟙 p ◁ u'.hom ≫ (λ_ E).hom) :
    whiskerRightIso r₀.symm Rf ≪≫ κ ≪≫ whiskerLeftIso Lf l₀ =
      conjSquare (λ_ E ≪≫ (ρ_ E).symm ≪≫ whiskerLeftIso E mi.symm) eL.symm eR.symm := by
  rw [hr] at hκ
  unfold Reads at hκ
  have hκ' : κ.hom = (readComp r₀ u).hom ≫ η' ≫ (readComp v (l₀ ≪≫ mi)).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]; exact hκ
  have hη' : η' = 𝟙 p ◁ u'.hom ≫ (λ_ E).hom ≫ (ρ_ E).inv ≫ v'.inv ▷ 𝟙 q := by
    rw [← reassoc_of% hη]; simp
  subst hu hv
  ext
  simp only [conjSquare, readComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, hκ', hη',
    Category.assoc, Bicategory.whiskerLeft_comp, comp_whiskerRight]
  calc
    _ = (r₀.inv ≫ r₀.hom) ▷ Rf ⊗≫ u.hom ⊗≫ u'.hom ⊗≫ v'.inv ⊗≫
          ((V ◁ mi.inv) ≫ V ◁ l₀.inv ≫ v.inv ▷ T') ⊗≫ Lf ◁ l₀.hom := by bicategory
    _ = 𝟙 _ ⊗≫ u.hom ⊗≫ u'.hom ⊗≫ v'.inv ⊗≫ V ◁ mi.inv ⊗≫
          (V ◁ l₀.inv ≫ (v.inv ▷ T' ≫ Lf ◁ l₀.hom)) := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ u.hom ⊗≫ u'.hom ⊗≫ v'.inv ⊗≫ V ◁ mi.inv ⊗≫
          V ◁ (l₀.inv ≫ l₀.hom) ⊗≫ v.inv ▷ J := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u.hom ⊗≫ u'.hom ⊗≫ (v'.inv ▷ 𝟙 q ≫ V ◁ mi.inv) ⊗≫ v.inv ▷ J := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The first factors of a read composite half-braiding, with one of them read further. -/
theorem core_familyFirst {p₀ p₁ p₂ : Q} {A₁ : p₀ ⟶ p₀} {L L₀ F : p₀ ⟶ p₁} {B : p₁ ⟶ p₁}
    {R E : p₁ ⟶ p₂} {A₃ : p₂ ⟶ p₂} (e₁ : A₁ ≅ 𝟙 p₀) (eL : L ≅ L₀) (f : L₀ ≅ F) (eB : B ≅ 𝟙 p₁)
    (eR : R ≅ E) (e₃ : A₃ ≅ 𝟙 p₂) :
    (readComp e₁ (readComp eL (readComp eB (readComp eR e₃))) ≪≫ λ_ _ ≪≫
        whiskerLeftIso L₀ (λ_ _ ≪≫ ρ_ E)) ≪≫ whiskerRightIso f E =
      readComp e₁ (readComp (eL ≪≫ f) (readComp eB (readComp eR e₃))) ≪≫ λ_ _ ≪≫
        whiskerLeftIso F (λ_ _ ≪≫ ρ_ E) := by
  ext
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ e₁.hom ▷ (L ≫ B ≫ R ≫ A₃) ⊗≫ eL.hom ▷ (B ≫ R ≫ A₃) ⊗≫
          (L₀ ◁ ((eB.hom ▷ (R ≫ A₃) ≫ 𝟙 p₁ ◁ (eR.hom ▷ A₃ ≫ E ◁ e₃.hom)) ≫ (λ_ _).hom ≫
            (ρ_ E).hom) ≫ f.hom ▷ E) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The last factors of a read composite half-braiding, with one of them read further. -/
theorem core_familyMiddle {p₀ p₁ p₂ : Q} {A₁ : p₀ ⟶ p₀} {L E₁ : p₀ ⟶ p₁} {B : p₁ ⟶ p₁}
    {N N₀ F : p₁ ⟶ p₂} {A₃ : p₂ ⟶ p₂} (e₁ : A₁ ≅ 𝟙 p₀) (eL : L ≅ E₁) (eB : B ≅ 𝟙 p₁)
    (eN : N ≅ N₀) (f : N₀ ≅ F) (e₃ : A₃ ≅ 𝟙 p₂) :
    (readComp e₁ (readComp eL (readComp eB (readComp eN e₃))) ≪≫ λ_ _ ≪≫
        whiskerLeftIso E₁ (λ_ _ ≪≫ ρ_ N₀)) ≪≫ whiskerLeftIso E₁ f =
      readComp e₁ (readComp eL (readComp eB (readComp (eN ≪≫ f) e₃))) ≪≫ λ_ _ ≪≫
        whiskerLeftIso E₁ (λ_ _ ≪≫ ρ_ F) := by
  ext
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ e₁.hom ▷ (L ≫ B ≫ N ≫ A₃) ⊗≫ eL.hom ▷ (B ≫ N ≫ A₃) ⊗≫
          E₁ ◁ eB.hom ▷ (N ≫ A₃) ⊗≫
          E₁ ◁ eN.hom ▷ A₃ ⊗≫ E₁ ◁ (N₀ ◁ e₃.hom ≫ f.hom ▷ 𝟙 p₂) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The middle reading followed by a further comparison. -/
theorem core_familyTail {p₀ p₁ p₂ : Q} {A₁ : p₀ ⟶ p₀} {L E₁ : p₀ ⟶ p₁} {B : p₁ ⟶ p₁}
    {N N₀ F : p₁ ⟶ p₂} {A₃ : p₂ ⟶ p₂} {G : p₀ ⟶ p₂} (e₁ : A₁ ≅ 𝟙 p₀) (eL : L ≅ E₁)
    (eB : B ≅ 𝟙 p₁) (eN : N ≅ N₀) (f : N₀ ≅ F) (e₃ : A₃ ≅ 𝟙 p₂) (t : E₁ ≫ F ≅ G) :
    (readComp e₁ (readComp eL (readComp eB (readComp eN e₃))) ≪≫ λ_ _ ≪≫
        whiskerLeftIso E₁ (λ_ _ ≪≫ ρ_ N₀)) ≪≫ whiskerLeftIso E₁ f ≪≫ t =
      readComp e₁ (readComp eL (readComp eB (readComp (eN ≪≫ f) e₃))) ≪≫ λ_ _ ≪≫
        whiskerLeftIso E₁ (λ_ _ ≪≫ ρ_ F) ≪≫ t := by
  rw [← Iso.trans_assoc, core_familyMiddle]
  simp only [Iso.trans_assoc]

/-- The cell of the associator against the readings of the two sides. -/
theorem core_associatorEta {p₀ p₁ p₂ p₃ : Q} {E₁ : p₀ ⟶ p₁} {E₂ : p₁ ⟶ p₂} {EL : p₀ ⟶ p₂}
    (E₃ : p₂ ⟶ p₃) (ν : EL ≅ E₁ ≫ E₂) :
    (𝟙 (𝟙 p₀ ≫ 𝟙 p₀ ≫ EL ≫ 𝟙 p₂ ≫ E₃ ≫ 𝟙 p₃) ⊗≫ ν.hom ▷ E₃ ⊗≫
        𝟙 ((𝟙 p₀ ≫ E₁ ≫ 𝟙 p₁ ≫ (E₂ ≫ E₃) ≫ 𝟙 p₃) ≫ 𝟙 p₃)) ≫
      (λ_ _ ≪≫ whiskerLeftIso E₁ (λ_ _ ≪≫ ρ_ (E₂ ≫ E₃)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ν.symm E₃).hom ▷ 𝟙 p₃ ≫ (ρ_ (EL ≫ E₃)).hom =
    𝟙 p₀ ◁ (λ_ _ ≪≫ whiskerLeftIso EL (λ_ _ ≪≫ ρ_ E₃)).hom ≫ (λ_ (EL ≫ E₃)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (ν.hom ≫ ν.inv) ▷ E₃ ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A reading followed by an isomorphism of the target. -/
theorem core_reads_post {a b : Q} {f g f' g' g'' : a ⟶ b} {η : f ⟶ g} {ef : f ≅ f'}
    {eg : g ≅ g'} {η' : f' ⟶ g'} (h : Reads η ef eg η') (c : g' ≅ g'') :
    Reads η ef (eg ≪≫ c) (η' ≫ c.hom) := by
  unfold Reads at *
  simp only [Iso.trans_hom]
  rw [← Category.assoc, h, Category.assoc]

/-- The five factors of a read image, with the units removed. -/
theorem core_imageFactors {P : Type u₁} [Bicategory.{w₁, v₁} P] (G : P ⥤ᵖ Q) {p q r : P}
    {f : p ⟶ q} {g : q ⟶ r} {z : p ⟶ r} {T : G.obj p ⟶ G.obj r} {t : T ≅ G.map z}
    {n : z ≅ 𝟙 p ≫ f ≫ 𝟙 q ≫ g ≫ 𝟙 r} {T₁ : G.obj p ⟶ G.obj p} {T₂ : G.obj p ⟶ G.obj q}
    {T₃ : G.obj q ⟶ G.obj q} {T₄ : G.obj q ⟶ G.obj r} {T₅ : G.obj r ⟶ G.obj r}
    {t₁ : T₁ ≅ G.map (𝟙 p)} {t₂ : T₂ ≅ G.map f} {t₃ : T₃ ≅ G.map (𝟙 q)} {t₄ : T₄ ≅ G.map g}
    {t₅ : T₅ ≅ G.map (𝟙 r)} {μ : T ⟶ T₁ ≫ T₂ ≫ T₃ ≫ T₄ ≫ T₅}
    (h : Reads μ (t ≪≫ G.map₂Iso n) (readComp t₁ (readComp t₂ (readComp t₃ (readComp t₄ t₅))))
      ((G.mapComp (𝟙 p) (f ≫ 𝟙 q ≫ g ≫ 𝟙 r)).hom ≫
        G.map (𝟙 p) ◁ ((G.mapComp f (𝟙 q ≫ g ≫ 𝟙 r)).hom ≫
          G.map f ◁ ((G.mapComp (𝟙 q) (g ≫ 𝟙 r)).hom ≫
            G.map (𝟙 q) ◁ (G.mapComp g (𝟙 r)).hom)))) :
    Reads μ (t ≪≫ G.map₂Iso
        (n ≪≫ λ_ (f ≫ 𝟙 q ≫ g ≫ 𝟙 r) ≪≫ whiskerLeftIso f (λ_ (g ≫ 𝟙 r) ≪≫ ρ_ g)))
      (readComp (t₁ ≪≫ G.mapId p) (readComp t₂
        (readComp (t₃ ≪≫ G.mapId q) (readComp t₄ (t₅ ≪≫ G.mapId r)))))
      (𝟙 (G.map (f ≫ g)) ⊗≫ (G.mapComp f g).hom ⊗≫
        𝟙 (𝟙 (G.obj p) ≫ G.map f ≫ 𝟙 (G.obj q) ≫ G.map g ≫ 𝟙 (G.obj r))) := by
  have h' := Reads.trans h (core_mapComp5 G f g)
  simp only [← readComp_trans, Iso.trans_refl] at h'
  have e : (t ≪≫ G.map₂Iso n) ≪≫ G.map₂Iso (λ_ (f ≫ 𝟙 q ≫ g ≫ 𝟙 r) ≪≫
      whiskerLeftIso f (λ_ (g ≫ 𝟙 r) ≪≫ ρ_ g)) = t ≪≫ G.map₂Iso
        (n ≪≫ λ_ (f ≫ 𝟙 q ≫ g ≫ 𝟙 r) ≪≫ whiskerLeftIso f (λ_ (g ≫ 𝟙 r) ≪≫ ρ_ g)) := by
    ext
    simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Category.assoc]
  rw [e] at h'
  exact h'.of_eq rfl (by bicategory)

/-- Readings along an identity read further. -/
theorem core_reads_id_trans {a b : Q} {f g w w' : a ⟶ b} {η : f ⟶ g} {ef : f ≅ w} {eg : g ≅ w}
    (h : Reads η ef eg (𝟙 w)) (c : w ≅ w') : Reads η (ef ≪≫ c) (eg ≪≫ c) (𝟙 w') :=
  Reads.trans h Reads.id

/-- Whiskered identities compose to an identity. -/
theorem core_idChain {p₀ p₁ p₂ p₃ p₄ p₅ : Q} {f₁ : p₀ ⟶ p₁} {f₂ : p₁ ⟶ p₂} {f₃ : p₂ ⟶ p₃}
    {f₄ : p₃ ⟶ p₄} {f₅ : p₄ ⟶ p₅} :
    𝟙 (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅) ≫ f₁ ◁ (𝟙 (f₂ ≫ f₃ ≫ f₄ ≫ f₅) ≫
      f₂ ◁ (𝟙 (f₃ ≫ f₄ ≫ f₅) ≫ f₃ ◁ 𝟙 (f₄ ≫ f₅))) = 𝟙 _ := by
  simp

/-- A reading along equal isomorphisms. -/
theorem core_reads_congr {a b : Q} {f g f' g' : a ⟶ b} {η : f ⟶ g} {ef ef' : f ≅ f'}
    {eg eg' : g ≅ g'} {η' : f' ⟶ g'} (h : Reads η ef eg η') (e : ef = ef') (e' : eg = eg') :
    Reads η ef' eg' η' :=
  e ▸ e' ▸ h

/-- The image of an identity disappears. -/
theorem core_refl_map₂ {P : Type u₁} [Bicategory.{w₁, v₁} P] (G : P ⥤ᵖ Q) {p q : P}
    {z : p ⟶ q} {T W : G.obj p ⟶ G.obj q} (t : T ≅ G.map z) (u : G.map z ≅ W) {i : z ≅ z}
    (hi : i = Iso.refl z) : (t ≪≫ G.map₂Iso i) ≪≫ u = t ≪≫ u := by
  subst hi
  ext
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.refl_hom, PrelaxFunctor.map₂_id,
    Category.comp_id]

/-- The unitors of a read composite form the coherence. -/
theorem core_coherenceTail {p₀ p₁ p₂ : Q} (E₁ : p₀ ⟶ p₁) (E₂ : p₁ ⟶ p₂) :
    (Iso.refl (𝟙 p₀ ≫ E₁ ≫ 𝟙 p₁ ≫ E₂ ≫ 𝟙 p₂)).inv ≫
        (λ_ _ ≪≫ whiskerLeftIso E₁ (λ_ _ ≪≫ ρ_ E₂)).hom =
      𝟙 (𝟙 p₀ ≫ E₁ ≫ 𝟙 p₁ ≫ E₂ ≫ 𝟙 p₂) ⊗≫ 𝟙 (E₁ ≫ E₂) := by
  simp only [Iso.refl_inv, Iso.trans_hom, whiskerLeftIso_hom]
  bicategory

end FarTopology.Fusion
