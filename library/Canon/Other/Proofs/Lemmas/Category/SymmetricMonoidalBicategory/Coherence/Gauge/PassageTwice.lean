import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.Passage

/-!
# A pair passes the absorption of two inserted pairs

Two inserted pairs absorb the move of the upper pair behind the lower one. When two factors passing
a pair commute with their exchange, a factor, and therefore a pair, passes this absorption.

## Main definitions

* `coevTwiceAbsorb`: the absorption, and `coevTwiceAbsorbLeft`: the absorption behind a factor.
* `pairPassSquare`, `pairPassAbove`, `pairPassWords`: the passages of a pair.

## Main results

* `pairPassAbove_eq`: a pair passes a pair inserted above it by passing it and the interchange.
* `isCompatible_coevTwiceAbsorb`: a factor passes the absorption.
* `isCompatible_coevTwiceAbsorb_pair`: a pair passes the absorption.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare
  SymmetricMonoidalHomomorphism

universe w v u

/-- The image of an absorption in steps. -/
theorem map_absorption {B : Type u} [Bicategory.{w, v} B] {C : Type u} [Bicategory.{w, v} C]
    (F : Pseudofunctor B C) {p q r s t : B} {η : p ⟶ q} {η' θ : q ⟶ r} {k : r ⟶ s} {m : q ⟶ s}
    {l : s ⟶ t} {η'' : q ⟶ t} (σ : η ≫ η' ≅ η ≫ θ) (S : θ ≫ k ≅ m) (S' : m ≫ l ≅ η'') :
    whiskerLeftIso (F.map η) (whiskerLeftIso _ (F.mapComp k l).symm) ≪≫
        (whiskerLeftIso (F.map η) (F.mapComp η' (k ≫ l)).symm ≪≫
          (F.mapComp η (η' ≫ k ≫ l)).symm) ≪≫
        F.map₂Iso ((α_ _ _ _).symm ≪≫ whiskerRightIso σ (k ≫ l) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso η ((α_ _ _ _).symm ≪≫ whiskerRightIso S l ≪≫ S')) ≪≫
        F.mapComp η η'' =
      (α_ _ _ _).symm ≪≫
        whiskerRightIso ((F.mapComp η η').symm ≪≫ F.map₂Iso σ ≪≫ F.mapComp η θ) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (F.map η) ((α_ _ _ _).symm ≪≫
          whiskerRightIso ((F.mapComp θ k).symm ≪≫ F.map₂Iso S) (F.map l) ≪≫
          (F.mapComp m l).symm ≪≫ F.map₂Iso S') := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Bicategory.whiskerLeft_comp]
  simp [BicatSquare.map₂_associator_inv]
  generalize F.map₂ σ.hom = τ, F.mapComp k l = L, F.mapComp η η' = H, F.mapComp η θ = H',
    F.mapComp θ k = T, F.map₂ S.hom = ρ, F.mapComp m l = N, F.map₂ S'.hom = ρ'
  calc
    _ = 𝟙 _ ⊗≫ F.map η ◁ F.map η' ◁ L.inv ⊗≫
          (H.inv ▷ F.map (k ≫ l) ≫ F.map (η ≫ η') ◁ L.hom) ⊗≫ τ ▷ (F.map k ≫ F.map l) ⊗≫
          (F.map (η ≫ θ) ◁ L.inv ≫ H'.hom ▷ F.map (k ≫ l)) ⊗≫ F.map η ◁ F.map θ ◁ L.hom ⊗≫
          F.map η ◁ T.inv ▷ F.map l ⊗≫ F.map η ◁ ρ ▷ F.map l ⊗≫ F.map η ◁ N.inv ⊗≫
          F.map η ◁ ρ' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ F.map η ◁ F.map η' ◁ (L.inv ≫ L.hom) ⊗≫ H.inv ▷ (F.map k ≫ F.map l) ⊗≫
          τ ▷ (F.map k ≫ F.map l) ⊗≫ H'.hom ▷ (F.map k ≫ F.map l) ⊗≫
          F.map η ◁ F.map θ ◁ (L.inv ≫ L.hom) ⊗≫
          F.map η ◁ T.inv ▷ F.map l ⊗≫ F.map η ◁ ρ ▷ F.map l ⊗≫ F.map η ◁ N.inv ⊗≫
          F.map η ◁ ρ' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, whisker_exchange (f := F.map (η ≫ θ))]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The unitors of a regrouping of two words. -/
theorem unitors_regroup {B : Type u} [Bicategory.{w, v} B] {p q r : B} {t : p ⟶ p} (i : t ≅ 𝟙 p)
    (U : p ⟶ q) (V : q ⟶ r) :
    whiskerLeftIso t (α_ (𝟙 p) U V).symm ≪≫
        (whiskerLeftIso t (whiskerRightIso (λ_ U ≪≫ (ρ_ U).symm) V ≪≫ α_ _ _ _) ≪≫
          (α_ t U (𝟙 q ≫ V)).symm) ≪≫
        whiskerLeftIso (t ≫ U) (λ_ V) ≪≫ whiskerRightIso (whiskerRightIso i U ≪≫ λ_ U) V =
      (α_ t (𝟙 p) (U ≫ V)).symm ≪≫ whiskerLeftIso (t ≫ 𝟙 p) (Iso.refl (U ≫ V)) ≪≫
        whiskerRightIso (whiskerRightIso i _ ≪≫ λ_ (𝟙 p)) (U ≫ V) ≪≫ λ_ (U ≫ V) := by
  ext; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory

/-- The regrouping of two words through a middle exchange. -/
theorem words_regroup {B : Type u} [Bicategory.{w, v} B] {p q r r' s t : B} {A : p ⟶ q}
    {C : q ⟶ r} {C' : q ⟶ r'} {D' : r' ⟶ s} {D : r ⟶ s} {E : s ⟶ t} {AC' : p ⟶ r'}
    {DE : r ⟶ t} (N : C' ≫ D' ≅ C ≫ D) (X : A ≫ C' ≅ AC') (Y : D ≫ E ≅ DE) :
    whiskerLeftIso A (α_ C D E).symm ≪≫
        (whiskerLeftIso A (whiskerRightIso N.symm E ≪≫ α_ C' D' E) ≪≫
          (α_ A C' (D' ≫ E)).symm) ≪≫
        whiskerLeftIso (A ≫ C') (Iso.refl (D' ≫ E)) ≪≫ whiskerRightIso X (D' ≫ E) =
      (α_ A C (D ≫ E)).symm ≪≫ whiskerLeftIso (A ≫ C) Y ≪≫
        (whiskerRightIso X.symm (D' ≫ E) ≪≫ α_ A C' (D' ≫ E) ≪≫
          whiskerLeftIso A ((α_ C' D' E).symm ≪≫ whiskerRightIso N E ≪≫ α_ C D E ≪≫
            whiskerLeftIso C Y) ≪≫ (α_ A C DE).symm).symm := by
  ext; simp

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}
  (c : unit ⟶ tensorObj a b)

/-- The comparisons of composites behind a pair, through those behind its members. -/
theorem tensorComp_tensorIso {p q r : M} (h : p ⟶ q) (k : q ⟶ r) :
    tensorComp (𝟙 a) (tensorHom (𝟙 b) h) (𝟙 a) (tensorHom (𝟙 b) k) ≪≫
        tensorIso (λ_ (𝟙 a)) (compTensorLeft b h k) = compTensorLeftTwice a b h k := by
  ext
  simp only [Iso.trans_hom, Category.assoc]
  congr 1
  change tensorHom₂ _ _ = tensorHom₂ _ _ ≫ tensorHom₂ _ _
  rw [← HomFunctor.tensorHom₂_comp]
  simp

/-- Two inserted pairs absorb the move of the upper one behind the lower one. -/
abbrev coevTwiceAbsorb (z : M) :
    coevHead c z ≫ coevHead c (tensorObj a (tensorObj b z)) ≫ swapPairTwice a b z ≅
      coevHead c z ≫ coevHead c (tensorObj a (tensorObj b z)) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (coevHeadNat c (coevHead c z)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (coevPairPass c z)

/-- The absorption behind a factor. -/
abbrev coevTwiceAbsorbLeft (x z : M) :
    tensorHom (𝟙 x) (coevHead c z) ≫ tensorHom (𝟙 x) (coevHead c (tensorObj a (tensorObj b z))) ≫
        tensorHom (𝟙 x) (tensorHom (𝟙 a) (swapPair b a b z)) ≫
          tensorHom (𝟙 x) (swapPair a a b (tensorObj b z)) ≅
      tensorHom (𝟙 x) (coevHead c z) ≫
        tensorHom (𝟙 x) (coevHead c (tensorObj a (tensorObj b z))) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (BicatSquare.tensor (BicatSquare.id (𝟙 x)) (coevHeadNat c (coevHead c z))) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (coevPairPassLeft c x z)

/-- The absorption behind a factor is the tensor product with it. -/
theorem coevTwiceAbsorbLeft_eq (x z : M) :
    whiskerLeftIso _ (whiskerLeftIso _
        (compTensorLeft x (tensorHom (𝟙 a) (swapPair b a b z))
          (swapPair a a b (tensorObj b z)))) ≪≫
      comp₃TensorLeft x _ _ _ ≪≫ tensorIso (Iso.refl _) (coevTwiceAbsorb c z) ≪≫
        (compTensorLeft x _ _).symm =
      coevTwiceAbsorbLeft c x z := by
  have h := map_absorption (leftTensoring x)
    (coevHeadNat c (coevHead c z))
    (compTensorLeft a (tensorHom (𝟙 b) (coevHead c z)) (swapPair b a b z) ≪≫
      tensorIso (Iso.refl _) (coevHeadSlide c b z))
    (coevHeadSlide c a (tensorObj b z))
  have he : ∀ {p q r : M} (f : p ⟶ q) (g : q ⟶ r),
      (leftTensoring x).mapComp f g = (compTensorLeft x f g).symm := fun f g => by
    rw [compTensorLeft_eq]; exact (Iso.symm_symm_eq _).symm
  simp only [← compTensorLeft_eq] at h
  simp only [he] at h
  have hT : BicatSquare.tensor (BicatSquare.id (𝟙 x)) (coevHeadNat c (coevHead c z)) =
      compTensorLeft x _ _ ≪≫ tensorIso (Iso.refl _) (coevHeadNat c (coevHead c z)) ≪≫
        (compTensorLeft x _ _).symm := by
    ext
    simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom,
      Iso.trans_inv, Category.assoc, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv]
    congr 1
    rw [← Category.assoc]
    simp only [← Category.assoc]
    congr 1
    erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp [unitors_equal]
  have hC : compTensorLeftTwice x a (tensorHom (𝟙 b) (coevHead c z)) (swapPair b a b z) ≪≫
      tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (coevHeadSlide c b z)) =
      compTensorLeft x _ _ ≪≫ tensorIso (Iso.refl _)
        (compTensorLeft a (tensorHom (𝟙 b) (coevHead c z)) (swapPair b a b z) ≪≫
          tensorIso (Iso.refl _) (coevHeadSlide c b z)) := by
    refine (Iso.trans_assoc _ _ _).trans (congrArg (compTensorLeft x _ _ ≪≫ ·) ?_)
    refine (BicatSquare.tensorIso_trans _ _ _ _).symm.trans ?_
    rw [Iso.refl_trans]
  dsimp only [coevTwiceAbsorbLeft, coevPairPassLeft]
  rw [hT, hC]
  exact h

/-- Two passages of the factors in front commute with the exchange, for all factors. -/
abbrev PassExchanges : Prop :=
  ∀ x y z : M, IsCompatible (BicatSquare.paste (coevPassBehind c x y z) (pairBraidSquare x y a b z))
      (coevPassAbove c x (swapHead x y z))
      (compTensorLeft x (tensorHom (𝟙 y) (coevHead c z)) (swapPair y a b z) ≪≫
        tensorIso (Iso.refl _) (coevHeadSlide c y z))
      (coevHeadSlide c y (tensorObj x z))

/-- A factor passes the absorption. -/
theorem isCompatible_coevTwiceAbsorb (H : PassExchanges c) (x z : M) :
    IsCompatible
      (BicatSquare.paste (coevHeadPass c x z)
        (BicatSquare.paste (coevPassAbove c x (swapPair x a b z)) (swapPairTwicePass x a b z)))
      (BicatSquare.paste (coevHeadPass c x z) (coevPassAbove c x (swapPair x a b z)))
      (coevTwiceAbsorbLeft c x z) (coevTwiceAbsorb c (tensorObj x z)) :=
  (isCompatible_paste_assoc _ _ _).symm.trans
    (((isCompatible_coevHeadNat_pass c x z).pasteRight _).trans
      ((isCompatible_paste_assoc _ _ _).trans
        ((isCompatible_coevPairPass c x z (H x b z) (H x a (tensorObj b z))).pasteLeft _)))

/-- The slide past an inserted pair commutes with a square behind it. -/
theorem coevHeadNat_comp_coevHeadPass (x : M) {z z' : M} (k : z ⟶ z') :
    BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 x)) (coevHeadNat c k))
        (coevHeadPass c x z') =
      BicatSquare.changeSides (λ_ _ ≪≫ (ρ_ _).symm) (swapPairNat (𝟙 x) k a b).symm
        (BicatSquare.comp (coevHeadPass c x z) (coevHeadNat c (tensorHom (𝟙 x) k))) := by
  have h : IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 x)) (coevHeadNat c k))
        (swapPairNat (𝟙 x) k a b))
      (coevHeadNat c (tensorHom (𝟙 x) k)) (coevHeadSlide c x z) (coevHeadSlide c x z') :=
    coevHeadSlide_natural c (𝟙 x) k
  simp only [IsCompatible] at h
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 x)) (coevHeadNat c k) = T at h ⊢
  generalize coevHeadNat c (tensorHom (𝟙 x) k) = R at h ⊢
  simp only [coevHeadPass]
  generalize coevHeadSlide c x z = S at h ⊢
  generalize coevHeadSlide c x z' = S' at h ⊢
  change _ = BicatSquare.changeSides _ (swapPairNat (𝟙 x) k a b).symm _
  generalize swapPairNat (𝟙 x) k a b = N at h ⊢
  ext
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 x) k ◁ S'.inv ⊗≫ (T.hom ▷ swapPair x a b z' ⊗≫
          tensorHom (𝟙 x) (coevHead c z) ◁ N.hom) ⊗≫
          tensorHom (𝟙 x) (coevHead c z) ◁ N.inv ⊗≫ 𝟙 _ := by
      symm
      calc
        _ = 𝟙 _ ⊗≫ tensorHom (𝟙 x) k ◁ S'.inv ⊗≫ T.hom ▷ swapPair x a b z' ⊗≫
              tensorHom (𝟙 x) (coevHead c z) ◁ (N.hom ≫ N.inv) ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 x) k ◁ S'.inv ⊗≫ (T.hom ▷ swapPair x a b z' ⊗≫
          tensorHom (𝟙 x) (coevHead c z) ◁ N.hom ⊗≫
          S.hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom (𝟙 x) k))) ⊗≫
          S.inv ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom (𝟙 x) k)) ⊗≫
          tensorHom (𝟙 x) (coevHead c z) ◁ N.inv ⊗≫ 𝟙 _ := by
      symm
      calc
        _ = 𝟙 _ ⊗≫ tensorHom (𝟙 x) k ◁ S'.inv ⊗≫ T.hom ▷ swapPair x a b z' ⊗≫
              tensorHom (𝟙 x) (coevHead c z) ◁ N.hom ⊗≫
              (S.hom ≫ S.inv) ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom (𝟙 x) k)) ⊗≫
              tensorHom (𝟙 x) (coevHead c z) ◁ N.inv ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 x) k ◁ (S'.inv ≫ S'.hom) ⊗≫ R.hom ⊗≫
          S.inv ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom (𝟙 x) k)) ⊗≫
          tensorHom (𝟙 x) (coevHead c z) ◁ N.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      have h' : tensorHom (𝟙 x) k ◁ S'.inv ≫ ((α_ _ _ _).inv ≫ T.hom ▷ _ ≫ (α_ _ _ _).hom ≫
            tensorHom (𝟙 x) (coevHead c z) ◁ N.hom ≫ (α_ _ _ _).inv) ≫ S.hom ▷ _ = R.hom := by
        rw [← h, whiskerLeft_inv_hom_assoc]
      rw [← h']; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A pair passes an inserted pair. -/
abbrev pairPassSquare (z : M) :
    BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 b) (coevHead c z)))
      (coevHead c (tensorObj a (tensorObj b z)))
      (tensorHom (𝟙 a) (𝟙 (tensorObj b z)) ≫ 𝟙 (tensorObj a (tensorObj b z)))
      (swapPairTwice a b z) :=
  BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevHeadPass c b z))
    (coevHeadPass c a (tensorObj b z))

/-- A pair passes a pair inserted above it. -/
abbrev pairPassAbove (z : M) :=
  BicatSquare.comp
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevPassAbove c b (swapPair b a b z)))
    (coevPassAbove c a (swapPair a a b (tensorObj b z)))

/-- The words of a pair passing two pairs, regrouped. -/
abbrev pairPassRegroup (a b z : M) :
    tensorHom (𝟙 a) (swapPair b a b (tensorObj a (tensorObj b z)) ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 b) (swapPair b a b z))) ≫
        swapPair a a b (tensorObj a (tensorObj b (tensorObj b z))) ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 b) (swapPair a a b (tensorObj b z))) ≅
      swapPairTwice a b (tensorObj a (tensorObj b z)) ≫
        tensorHom (𝟙 a) (tensorHom (𝟙 b) (swapPairTwice a b z)) :=
  whiskerRightIso (compTensorLeft a _ _).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (swapPairNat (𝟙 a) (swapPair b a b z) a b) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (compTensorLeftTwice a b _ _)) ≪≫ (α_ _ _ _).symm

/-- Passing a pair above is passing it and the interchange. -/
theorem pairPassAbove_eq (z : M) :
    pairPassAbove c z =
      BicatSquare.changeSides
        (whiskerRightIso (whiskerRightIso (tensorId a (tensorObj b (tensorObj a (tensorObj b z)))) _
          ≪≫ λ_ _) _ ≪≫ λ_ _)
        (pairPassRegroup a b z).symm
        (BicatSquare.comp (pairPassSquare c (tensorObj a (tensorObj b z)))
          (coevHeadNat c (swapPairTwice a b z))) := by
  have e := coevHeadNat_comp c (tensorHom (𝟙 a) (swapPair b a b z))
    (swapPair a a b (tensorObj b z))
  simp only [pairPassAbove, coevPassAbove, BicatSquare.tensor_id_changeSides,
    BicatSquare.tensor_id_comp, comp_changeSides_right, comp_changeSides_left,
    changeSides_changeSides]
  conv_rhs => simp only [pairPassSquare]
  erw [e]
  rw [comp_changeSides_right]
  rw [← (isNatural_comp_assoc _ _ _).inv_cells.changeSides_eq (p := (α_ _ _ _).symm)
    (q := (α_ _ _ _).symm), ← (isNatural_comp_assoc (BicatSquare.tensor (BicatSquare.id (𝟙 a))
      (coevHeadNat c (swapPair b a b z))) _ _).changeSides_eq (p := α_ _ _ _) (q := α_ _ _ _),
    coevHeadNat_comp_coevHeadPass]
  simp only [comp_changeSides_right, comp_changeSides_left, changeSides_changeSides]
  rw [← (isNatural_comp_assoc (coevHeadPass c a
      (tensorObj b (tensorObj a (tensorObj b z)))) _ _).inv_cells.changeSides_eq
        (p := (α_ _ _ _).symm) (q := (α_ _ _ _).symm)]
  simp only [comp_changeSides_right, changeSides_changeSides]
  rw [← (isNatural_comp_assoc (BicatSquare.tensor (BicatSquare.id (𝟙 a))
      (coevHeadPass c b (tensorObj a (tensorObj b z)))) _
      (BicatSquare.comp (coevHeadNat c (tensorHom (𝟙 a) (swapPair b a b z)))
        (coevHeadNat c (swapPair a a b (tensorObj b z))))).inv_cells.changeSides_eq
      (p := (α_ _ _ _).symm) (q := (α_ _ _ _).symm), changeSides_changeSides,
    compTensorLeft_trans_leftUnitor]
  congr 1
  · exact unitors_regroup _ _ _
  · rw [tensorIso_refl, Iso.trans_refl, tensorComp_tensorIso]
    exact words_regroup _ _ _

/-- A pair passes the moves of a pair behind another. -/
abbrev pairPassWords (a b z : M) :=
  BicatSquare.comp
    (BicatSquare.paste
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (BicatSquare.changeSides
        (exchangeRegroup b a (swapHead b b (tensorObj a (tensorObj b z)))
          (tensorHom (𝟙 b) (swapPair b a b z))).symm
        (exchangeRegroup b a (swapPair b a b (tensorObj b z))
          (tensorHom (𝟙 a) (tensorHom (𝟙 b) (swapHead b b z)))).symm
        (BicatSquare.comp (u := tensorHom (𝟙 b) (tensorHom (𝟙 a) (swapPair b a b z)))
          (f := swapHead b a (tensorObj b (tensorObj a (tensorObj b z))))
          (g := swapHead b a (tensorObj a (tensorObj b (tensorObj b z))))
          (swapHeadNat (𝟙 b) (𝟙 a) (swapPair b a b z)).symm
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pairBraidSquare b b a b z)))))
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (BicatSquare.changeSides (Iso.refl _)
        (α_ _ _ _ ≪≫ whiskerLeftIso (swapPair b a b (tensorObj a (tensorObj b z)))
          (compTensorLeftTwice a b (swapHead b a (tensorObj b z))
            (tensorHom (𝟙 a) (swapHead b b z))))
        (BicatSquare.comp (pairBraidSquare b a a b (tensorObj b z))
          (swapPairNat (𝟙 a) (swapHead b b z) a b)))))
    (swapPairTwicePass a a b (tensorObj b z))

/-- A pair passes the absorption. -/
theorem isCompatible_coevTwiceAbsorb_pair (H : PassExchanges c) (z : M) :
    IsCompatible
      (BicatSquare.paste (pairPassSquare c z)
        (BicatSquare.paste (pairPassAbove c z) (pairPassWords a b z)))
      (BicatSquare.paste (pairPassSquare c z) (pairPassAbove c z))
      (whiskerLeftIso _ (whiskerLeftIso _ (compTensorLeft a _ _)) ≪≫ comp₃TensorLeft a _ _ _ ≪≫
        tensorIso (Iso.refl _) (coevTwiceAbsorbLeft c b z) ≪≫ (compTensorLeft a _ _).symm)
      (coevTwiceAbsorb c (tensorObj a (tensorObj b z))) := by
  simp only [pairPassSquare, pairPassAbove, pairPassWords]
  rw [comp_paste, comp_paste, comp_paste]
  refine IsCompatible.comp (q := coevTwiceAbsorbLeft c a (tensorObj b z)) ?_
    (isCompatible_coevTwiceAbsorb c H a (tensorObj b z))
  rw [← coevTwiceAbsorbLeft_eq c a (tensorObj b z)]
  exact (((isCompatible_compTensorLeft (𝟙 a) _ _).pasteLeft _).pasteLeft _).trans
    ((isCompatible_comp₃TensorLeft (𝟙 a) _ _ _).trans
      (((isCompatible_refl (BicatSquare.id (𝟙 a))).tensor
          (isCompatible_coevTwiceAbsorb c H b z)).trans
        (isCompatible_compTensorLeft (𝟙 a) _ _).symm))

/-- The images of a regrouped absorption. -/
theorem map_absorption_regroup {B : Type u} [Bicategory.{w, v} B] {C : Type u}
    [Bicategory.{w, v} C] (F : Pseudofunctor B C) {p q r s : B} {G₀ : p ⟶ q} {G₁ : q ⟶ r}
    {k K' : r ⟶ s} {W₁ : q ⟶ s} {W W' : p ⟶ s} {G₁' : q ⟶ s} (d : k ≅ K')
    (m₁ : G₁ ≫ K' ≅ W₁) (m₂ : G₀ ≫ W₁ ≅ W') (t : W' ≅ W) (n : G₀ ≫ G₁' ≅ W) :
    whiskerLeftIso (F.map G₀) (whiskerLeftIso (F.map G₁) (F.map₂Iso d).symm) ≪≫
        (whiskerLeftIso (F.map G₀) (F.mapComp G₁ k).symm ≪≫ (F.mapComp G₀ (G₁ ≫ k)).symm) ≪≫
        F.map₂Iso (whiskerLeftIso G₀ (whiskerLeftIso G₁ d) ≪≫
          (whiskerLeftIso G₀ m₁ ≪≫ m₂) ≪≫ t ≪≫ n.symm) ≪≫
        F.mapComp G₀ G₁' =
      whiskerLeftIso (F.map G₀) ((F.mapComp G₁ K').symm ≪≫ F.map₂Iso m₁) ≪≫
        ((F.mapComp G₀ W₁).symm ≪≫ F.map₂Iso m₂) ≪≫ F.map₂Iso t ≪≫
        ((F.mapComp G₀ G₁').symm ≪≫ F.map₂Iso n).symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂Iso_inv,
    Pseudofunctor.map₂_whisker_left, Bicategory.whiskerLeft_comp, Category.assoc,
    Iso.inv_hom_id_assoc]
  simp only [← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc]
  simp

/-- The absorption behind a pair is the tensor product with it. -/
theorem coevTwiceAbsorb_pair_eq (z : M) :
    whiskerLeftIso _ (whiskerLeftIso _ (compTensorLeftTwice a b
        (tensorHom (𝟙 a) (swapPair b a b z)) (swapPair a a b (tensorObj b z))).symm) ≪≫
      (whiskerLeftIso _ (whiskerLeftIso _ (compTensorLeft a _ _)) ≪≫ comp₃TensorLeft a _ _ _ ≪≫
        tensorIso (Iso.refl _) (coevTwiceAbsorbLeft c b z) ≪≫ (compTensorLeft a _ _).symm) =
      whiskerLeftIso _ (compTensorLeftTwice a b (coevHead c (tensorObj a (tensorObj b z)))
          (swapPairTwice a b z)) ≪≫
        compTensorLeftTwice a b (coevHead c z)
          (coevHead c (tensorObj a (tensorObj b z)) ≫ swapPairTwice a b z) ≪≫
        tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (coevTwiceAbsorb c z)) ≪≫
        (compTensorLeftTwice a b (coevHead c z)
          (coevHead c (tensorObj a (tensorObj b z)))).symm := by
  rw [← coevTwiceAbsorbLeft_eq c b z]
  have h := map_absorption_regroup (leftTensoring a)
    (compTensorLeft b (tensorHom (𝟙 a) (swapPair b a b z)) (swapPair a a b (tensorObj b z)))
    (compTensorLeft b (coevHead c (tensorObj a (tensorObj b z))) (swapPairTwice a b z))
    (compTensorLeft b (coevHead c z)
      (coevHead c (tensorObj a (tensorObj b z)) ≫ swapPairTwice a b z))
    (tensorIso (Iso.refl (𝟙 b)) (coevTwiceAbsorb c z))
    (compTensorLeft b (coevHead c z) (coevHead c (tensorObj a (tensorObj b z))))
  have he : ∀ {p q r : M} (f : p ⟶ q) (g : q ⟶ r),
      (leftTensoring a).mapComp f g = (compTensorLeft a f g).symm := fun f g => by
    rw [compTensorLeft_eq]; exact (Iso.symm_symm_eq _).symm
  simp only [← compTensorLeft_eq] at h
  simp only [he] at h
  refine Eq.trans ?_ h
  have hx : ∀ {p q r s : M} {f : p ⟶ q} {g : q ⟶ r} {k l m : r ⟶ s} {n : p ⟶ s} (X : k ≅ l)
      (T : l ≅ m) (R : f ≫ g ≫ l ≅ n),
      whiskerLeftIso f (whiskerLeftIso g (X ≪≫ T).symm) ≪≫
        (whiskerLeftIso f (whiskerLeftIso g X) ≪≫ R) =
      whiskerLeftIso f (whiskerLeftIso g T.symm) ≪≫ R := fun X T R => by ext; simp
  simp only [compTensorLeftTwice]
  exact hx _ _ _

end Canon.SymmetricMonoidalBicategoryData
