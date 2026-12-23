import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Inverts
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PairBlock
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.Slide
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.ExchangeCoev
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Slide

/-!
# A factor passes two inserted pairs

A factor passes an inserted pair by the slide, and a pair inserted above another by the slide and
the interchange. When two factors passing a pair commute with their exchange, the passage
commutes with the cells by which a pair passes another inserted pair: with the interchange of the
two pairs and with the slides of the members of the passing pair.

## Main definitions

* `coevPassAbove`, `coevPassBehind`, `coevPassBehindPair`: passages of a further layer.
* `coevPairPass`, `swapPairTwicePass`: a pair passes another, and a factor passes that.

## Main results

* `isCompatible_coevHeadNat_pass`: a factor passes the interchange of two inserted pairs.
* `isCompatible_coevPairPass`: a factor passes the passage of a pair.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

/-- Two passages commuting with an exchange, read along the slide of the factor in the middle. -/
theorem isCompatible_of_exchange {B : Type u} [Bicategory.{w, v} B] {A A₁ C C₁ D E D₁ Z : B}
    {u : A ⟶ C} {m : A₁ ⟶ C₁} {m' : A₁ ⟶ D} {vv : A₁ ⟶ Z} {μ : A ⟶ E} {ν : A ⟶ D₁}
    {sw : A ⟶ A₁} {sw' : C ⟶ C₁} {t : A₁ ⟶ A₁} {k₁ : C₁ ⟶ D} {k₂ : D ⟶ Z} {t₁ : A ⟶ A}
    {r₁ : C ⟶ E} {r₂ : E ⟶ D₁} {sz : D₁ ⟶ Z} (n : BicatSquare u m sw sw')
    (tX : BicatSquare m m' t k₁) (Xy : BicatSquare m' vv (𝟙 A₁) k₂)
    (sY : BicatSquare u μ t₁ r₁) (Xx : BicatSquare μ ν (𝟙 A) r₂)
    (N : BicatSquare ν vv sw sz) (β : sw' ≫ k₁ ≫ k₂ ≅ (r₁ ≫ r₂) ≫ sz) (i₂ : t ≅ 𝟙 A₁)
    (i₁ : t₁ ≅ 𝟙 A) (S : m' ≫ k₂ ≅ vv) (γ : u ≫ r₁ ≅ μ) (hS : Xy.hom = (λ_ vv).hom ≫ S.inv)
    (hγ : sY.hom = i₁.hom ▷ μ ≫ (λ_ μ).hom ≫ γ.inv)
    (H : IsNatural (BicatSquare.comp n (BicatSquare.comp tX Xy))
      (BicatSquare.comp (BicatSquare.comp sY Xx) N)
      (whiskerLeftIso _ (ρ_ _ ≪≫ i₂) ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
        whiskerRightIso (ρ_ _ ≪≫ i₁).symm _).hom β.hom) :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.changeSides (whiskerLeftIso sw i₂ ≪≫ ρ_ sw) (Iso.refl _)
          (BicatSquare.comp n tX))
        (α_ _ _ _ ≪≫ β ≪≫ α_ _ _ _ :
          BicatSquare r₁ k₂ (sw' ≫ k₁) (r₂ ≫ sz)))
      (BicatSquare.changeSides (λ_ sw) (Iso.refl _) (BicatSquare.comp Xx N)) γ S := by
  simp only [IsNatural] at H
  simp only [IsCompatible]
  dsimp [whiskerLeftIso, whiskerRightIso] at H ⊢
  rw [hS, hγ] at H
  symm
  calc
    _ = 𝟙 _ ⊗≫ sw ◁ (i₂.inv ▷ (m' ≫ k₂) ≫ t ◁ (S.hom ≫ S.inv)) ⊗≫ sw ◁ tX.hom ▷ k₂ ⊗≫
          n.hom ▷ (k₁ ≫ k₂) ⊗≫ u ◁ β.hom ⊗≫ γ.hom ▷ (r₂ ≫ sz) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ sw ◁ (i₂.inv ▷ (m' ≫ k₂) ≫ t ◁ S.hom) ⊗≫
          (((α_ sw (t ≫ 𝟙 A₁) vv).hom ≫
              sw ◁ ((α_ t (𝟙 A₁) vv).hom ≫ t ◁ ((λ_ vv).hom ≫ S.inv) ≫ (α_ t m' k₂).inv ≫
                tX.hom ▷ k₂ ≫ (α_ m k₁ k₂).hom) ≫
              (α_ sw m (k₁ ≫ k₂)).inv ≫ n.hom ▷ (k₁ ≫ k₂) ≫ (α_ u sw' (k₁ ≫ k₂)).hom) ≫
            u ◁ β.hom) ⊗≫
          γ.hom ▷ (r₂ ≫ sz) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ sw ◁ S.hom ⊗≫ sw ◁ (i₂.inv ≫ i₂.hom) ▷ vv ⊗≫
          (i₁.inv ▷ (sw ≫ vv) ≫ t₁ ◁ (N.hom ⊗≫ Xx.hom ▷ sz)) ⊗≫
          i₁.hom ▷ (μ ≫ r₂ ≫ sz) ⊗≫ (γ.inv ≫ γ.hom) ▷ (r₂ ≫ sz) ⊗≫ 𝟙 _ := by
      rw [← H, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ sw ◁ S.hom ⊗≫ N.hom ⊗≫ Xx.hom ▷ sz ⊗≫
          (i₁.inv ≫ i₁.hom) ▷ (μ ≫ r₂ ≫ sz) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id, ← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A passage of one insertion, pasted to one above or behind it, along the interchange. -/
theorem isCompatible_of_interchange {B : Type u} [Bicategory.{w, v} B] {X₀ X₁ X₂ Y₁ Y₂ W : B}
    {E₁ : X₀ ⟶ X₁} {E₂ G : X₁ ⟶ X₂} {e₁ : X₀ ⟶ Y₁} {e₂ g : Y₁ ⟶ Y₂} {σ : X₁ ⟶ Y₁}
    {σ' : X₂ ⟶ W} {τ : W ⟶ Y₂} {ex : X₁ ⟶ W} {G' : Y₁ ⟶ W} {t : Y₁ ⟶ Y₁}
    (P : BicatSquare E₁ e₁ (𝟙 X₀) σ) (S₀ : E₁ ≫ σ ≅ e₁) (hP : P.hom = (λ_ e₁).hom ≫ S₀.inv)
    (P' : BicatSquare E₂ ex (𝟙 X₁) σ') (S₁ : E₂ ≫ σ' ≅ ex) (hP' : P'.hom = (λ_ ex).hom ≫ S₁.inv)
    (Q : BicatSquare ex e₂ σ τ) (N : BicatSquare G G' σ σ') (T : BicatSquare G' g t τ)
    (i : t ≅ 𝟙 Y₁) (Φ : E₁ ≫ E₂ ≅ E₁ ≫ G) (Ψ : e₁ ≫ e₂ ≅ e₁ ≫ g)
    (R : BicatSquare e₁ ex E₁ G')
    (hB : IsCompatible (BicatSquare.paste (v := E₂) (v' := σ') Φ (Iso.symm N)) R S₀ S₁)
    (hA : IsCompatible (BicatSquare.paste P Q)
      (BicatSquare.paste (BicatSquare.changeSides (Iso.refl _) i.symm (BicatSquare.idSides e₁)) T)
      R Ψ) :
    IsCompatible
      (BicatSquare.paste P (BicatSquare.changeSides (λ_ σ) (Iso.refl _) (BicatSquare.comp P' Q)))
      (BicatSquare.paste P
        (BicatSquare.changeSides (whiskerLeftIso σ i ≪≫ ρ_ σ) (Iso.refl _)
          (BicatSquare.comp N T)))
      Φ Ψ := by
  simp only [IsCompatible] at hA hB ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at hA hB ⊢
  have hR : R.hom = E₁ ◁ S₁.inv ≫ (α_ E₁ E₂ σ').inv ≫ Φ.hom ▷ σ' ≫ (α_ E₁ G σ').hom ≫
      E₁ ◁ N.inv ≫ (α_ E₁ σ G').inv ≫ S₀.hom ▷ G' := by
    rw [← cancel_epi (E₁ ◁ S₁.hom), hB]
    simp
  rw [hP] at hA ⊢
  rw [hP']
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 X₀ ◁ Ψ.hom ≫ (α_ (𝟙 X₀) e₁ g).inv ≫
            (𝟙 (𝟙 X₀) ▷ e₁ ≫ ((λ_ e₁).hom ≫ (ρ_ e₁).inv) ≫ e₁ ◁ i.inv) ▷ g ≫
            (α_ e₁ t g).hom ≫ e₁ ◁ T.hom ≫ (α_ e₁ G' τ).inv) ⊗≫
          S₀.inv ▷ (G' ≫ τ) ⊗≫ E₁ ◁ N.hom ▷ τ ⊗≫ 𝟙 _ := by
      symm
      calc
        _ = 𝟙 _ ⊗≫ Ψ.hom ⊗≫ (e₁ ◁ (i.inv ▷ g ⊗≫ T.hom) ≫ S₀.inv ▷ (G' ≫ τ)) ⊗≫
              E₁ ◁ N.hom ▷ τ ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ S₀.inv ▷ e₂ ⊗≫ E₁ ◁ Q.hom ⊗≫ E₁ ◁ S₁.inv ▷ τ ⊗≫ Φ.hom ▷ (σ' ≫ τ) ⊗≫
          E₁ ◁ N.inv ▷ τ ⊗≫ (S₀.hom ≫ S₀.inv) ▷ (G' ≫ τ) ⊗≫ E₁ ◁ N.hom ▷ τ ⊗≫ 𝟙 _ := by
      rw [hA, hR]; bicategory
    _ = 𝟙 _ ⊗≫ S₀.inv ▷ e₂ ⊗≫ E₁ ◁ Q.hom ⊗≫ E₁ ◁ S₁.inv ▷ τ ⊗≫ Φ.hom ▷ (σ' ≫ τ) ⊗≫
          E₁ ◁ (N.inv ≫ N.hom) ▷ τ ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- An identity behind a composite, regrouped. -/
theorem rightUnitor_regroup {B : Type u} [Bicategory.{w, v} B] {p q r : B} (S : p ⟶ q) (T : q ⟶ r)
    {U : r ⟶ r} (i : U ≅ 𝟙 r) :
    (α_ S T U).symm ≪≫ whiskerLeftIso (S ≫ T) i ≪≫ ρ_ (S ≫ T) =
      whiskerLeftIso S (whiskerLeftIso T i ≪≫ ρ_ T) ≪≫ Iso.refl _ := by
  ext; simp

/-- An identity inside a composite, regrouped. -/
theorem leftUnitor_regroup {B : Type u} [Bicategory.{w, v} B] {p q r : B} (S : p ⟶ q) (T : q ⟶ r)
    {U : q ⟶ q} (i : U ≅ 𝟙 q) :
    α_ S U T ≪≫ whiskerLeftIso S (whiskerRightIso i T ≪≫ λ_ T) ≪≫ Iso.refl _ =
      whiskerRightIso (whiskerLeftIso S i ≪≫ ρ_ S) T := by
  ext; simp

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}
  (c : unit ⟶ tensorObj a b)

/-- The braid relation with a pair, as a square. -/
abbrev pairBraidSquare (x y a b z : M) :
    BicatSquare (tensorHom (𝟙 x) (swapPair y a b z)) (swapPair y a b (tensorObj x z))
      (swapHead x y (tensorObj a (tensorObj b z)) ≫ tensorHom (𝟙 y) (swapPair x a b z))
      (swapPair x a b (tensorObj y z) ≫ tensorHom (𝟙 a) (tensorHom (𝟙 b) (swapHead x y z))) :=
  α_ _ _ _ ≪≫ pairBraid x y a b z ≪≫ α_ _ _ _

/-- A factor passes the insertion of a pair behind another factor. -/
abbrev coevPassBehind (x y z : M) :
    BicatSquare (tensorHom (𝟙 x) (tensorHom (𝟙 y) (coevHead c z)))
      (tensorHom (𝟙 y) (coevHead c (tensorObj x z))) (swapHead x y z)
      (swapHead x y (tensorObj a (tensorObj b z)) ≫ tensorHom (𝟙 y) (swapPair x a b z)) :=
  BicatSquare.changeSides (whiskerLeftIso _ (tensorId y (tensorObj x z)) ≪≫ ρ_ _) (Iso.refl _)
    (BicatSquare.comp (u := tensorHom (𝟙 x) (tensorHom (𝟙 y) (coevHead c z)))
      (f := swapHead x y z) (g := swapHead x y (tensorObj a (tensorObj b z)))
      (swapHeadNat (𝟙 x) (𝟙 y) (coevHead c z)).symm
      (BicatSquare.tensor (BicatSquare.id (𝟙 y)) (coevHeadPass c x z)))

/-- A factor passes an inserted pair and what is behind it. -/
abbrev coevPassAbove (x : M) {z z' : M} (h : tensorObj x z ⟶ z') :
    BicatSquare (tensorHom (𝟙 x) (coevHead c z)) (coevHead c z') h
      (swapPair x a b z ≫ tensorHom (𝟙 a) (tensorHom (𝟙 b) h)) :=
  BicatSquare.changeSides (λ_ h) (Iso.refl _)
    (BicatSquare.comp (coevHeadPass c x z) (coevHeadNat c h))

/-- The hom of a square with identity side behind a factor. -/
theorem tensor_coevHeadPass_hom (x y z : M) :
    (BicatSquare.tensor (BicatSquare.id (𝟙 x)) (coevHeadPass c y z)).hom =
      (tensorId x (tensorObj y z)).hom ▷ tensorHom (𝟙 x) (coevHead c (tensorObj y z)) ≫
        (λ_ _).hom ≫ (compTensorLeft x (tensorHom (𝟙 y) (coevHead c z)) (swapPair y a b z) ≪≫
          tensorIso (Iso.refl _) (coevHeadSlide c y z)).inv := by
  have k : tensorHom₂ (λ_ (𝟙 x)).hom (λ_ (coevHead c (tensorObj y z))).hom =
      (tensorComp (𝟙 x) (𝟙 (tensorObj y z)) (𝟙 x) (coevHead c (tensorObj y z))).inv ≫
        (tensorId x (tensorObj y z)).hom ▷ tensorHom (𝟙 x) (coevHead c (tensorObj y z)) ≫
          (λ_ _).hom :=
    tensor.map₂_left_unitor (𝟙 x ×ₘ coevHead c (tensorObj y z) : (x, _) ⟶ (x, _))
  have k' := (Iso.eq_inv_comp _).1 k
  have hP : (coevHeadPass c y z).hom = (λ_ _).hom ≫ (coevHeadSlide c y z).inv := by simp
  change (tensorComp _ _ _ _).hom ≫ tensorHom₂ ((ρ_ (𝟙 x)).hom ≫ (λ_ (𝟙 x)).inv)
      (coevHeadPass c y z).hom ≫ (tensorComp _ _ _ _).inv = _
  rw [hP, HomFunctor.tensorHom₂_comp, Category.assoc, ← unitors_equal, reassoc_of% k']
  simp only [Iso.trans_inv]
  congr 2
  simp
  erw [← tensor.map₂_comp_assoc]
  simp

/-- A factor passes the slide of another. -/
theorem isCompatible_coevHeadSlide_pass (x y z : M)
    (hxy : BicatSquare.IsNatural
      (BicatSquare.comp (u := tensorHom (𝟙 x) (tensorHom (𝟙 y) (coevHead c z)))
        (f := swapHead x y z) (g := swapHead x y (tensorObj a (tensorObj b z)))
        (swapHeadNat (𝟙 x) (𝟙 y) (coevHead c z)).symm
        (secondFirst y (coevHeadPass c x z) (coevHeadPass c y (tensorObj x z))))
      (BicatSquare.comp (secondFirst x (coevHeadPass c y z) (coevHeadPass c x (tensorObj y z)))
        (coevHeadNat c (swapHead x y z)))
      (whiskerLeftIso _ (ρ_ _ ≪≫ tensorId y (tensorObj x z)) ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
        whiskerRightIso (ρ_ _ ≪≫ tensorId x (tensorObj y z)).symm _).hom
      (pairBraid x y a b z).hom) :
    IsCompatible (BicatSquare.paste (coevPassBehind c x y z) (pairBraidSquare x y a b z))
      (coevPassAbove c x (swapHead x y z))
      (compTensorLeft x (tensorHom (𝟙 y) (coevHead c z)) (swapPair y a b z) ≪≫
        tensorIso (Iso.refl _) (coevHeadSlide c y z))
      (coevHeadSlide c y (tensorObj x z)) :=
  isCompatible_of_exchange _ _ _ _ _ _ _ _ _ _ _
    (by simp) (tensor_coevHeadPass_hom c x y z) hxy

/-- A factor passes the insertion of a pair behind another pair. -/
abbrev coevPassBehindPair (x z : M) :
    BicatSquare (tensorHom (𝟙 x) (tensorHom (𝟙 a) (tensorHom (𝟙 b) (coevHead c z))))
      (tensorHom (𝟙 a) (tensorHom (𝟙 b) (coevHead c (tensorObj x z)))) (swapPair x a b z)
      (swapPair x a b (tensorObj a (tensorObj b z)) ≫
        tensorHom (𝟙 a) (tensorHom (𝟙 b) (swapPair x a b z))) :=
  BicatSquare.changeSides
    (whiskerLeftIso _ (tensorIso (Iso.refl _) (tensorId b _) ≪≫ tensorId a _) ≪≫ ρ_ _)
    (Iso.refl _)
    (BicatSquare.comp (u := tensorHom (𝟙 x) (tensorHom (𝟙 a) (tensorHom (𝟙 b) (coevHead c z))))
      (f := swapPair x a b z) (g := swapPair x a b (tensorObj a (tensorObj b z)))
      (swapPairNat (𝟙 x) (coevHead c z) a b).symm
      (BicatSquare.tensor (BicatSquare.id (𝟙 a))
        (BicatSquare.tensor (BicatSquare.id (𝟙 b)) (coevHeadPass c x z))))

/-- A factor passes the interchange of two inserted pairs. -/
theorem isCompatible_coevHeadNat_pass (x z : M) :
    IsCompatible
      (BicatSquare.paste (coevHeadPass c x z) (coevPassAbove c x (swapPair x a b z)))
      (BicatSquare.paste (coevHeadPass c x z) (coevPassBehindPair c x z))
      (BicatSquare.tensor (BicatSquare.id (𝟙 x)) (coevHeadNat c (coevHead c z)))
      (coevHeadNat c (coevHead c (tensorObj x z))) := by
  have hA := isCompatible_coevHeadNat_squares (obj := id) c (coevHeadPass c x z)
  rw [coevHeadNat_id] at hA
  exact isCompatible_of_interchange (coevHeadPass c x z) (coevHeadSlide c x z) (by simp)
    (coevHeadPass c x (tensorObj a (tensorObj b z))) (coevHeadSlide c x _) (by simp) _ _ _ _ _ _ _
    (coevHeadSlide_natural c (𝟙 x) (coevHead c z)) hA

/-- A pair at the head moves behind the pair after it. -/
abbrev swapPairTwice (a b z : M) :
    tensorObj a (tensorObj b (tensorObj a (tensorObj b z))) ⟶
      tensorObj a (tensorObj b (tensorObj a (tensorObj b z))) :=
  tensorHom (𝟙 a) (swapPair b a b z) ≫ swapPair a a b (tensorObj b z)

/-- A pair passes an inserted pair, one factor after the other. -/
abbrev coevPairPass (z : M) :
    tensorHom (𝟙 a) (tensorHom (𝟙 b) (coevHead c z)) ≫ swapPairTwice a b z ≅
      coevHead c (tensorObj a (tensorObj b z)) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (coevHeadSlide c b z)) _ ≪≫
    coevHeadSlide c a (tensorObj b z)

/-- The passage of a pair behind a factor. -/
abbrev coevPairPassLeft (x z : M) :
    tensorHom (𝟙 x) (tensorHom (𝟙 a) (tensorHom (𝟙 b) (coevHead c z))) ≫
        tensorHom (𝟙 x) (tensorHom (𝟙 a) (swapPair b a b z)) ≫
          tensorHom (𝟙 x) (swapPair a a b (tensorObj b z)) ≅
      tensorHom (𝟙 x) (coevHead c (tensorObj a (tensorObj b z))) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (compTensorLeftTwice x a _ _ ≪≫
      tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (coevHeadSlide c b z))) _ ≪≫
    compTensorLeft x _ _ ≪≫ tensorIso (Iso.refl _) (coevHeadSlide c a (tensorObj b z))

/-- A factor passes the moves of a pair behind another. -/
abbrev swapPairTwicePass (x a b z : M) :=
  BicatSquare.paste
    (BicatSquare.changeSides
      (exchangeRegroup x a (swapHead x b (tensorObj a (tensorObj b z)))
        (tensorHom (𝟙 b) (swapPair x a b z))).symm
      (exchangeRegroup x a (swapPair x a b (tensorObj b z))
        (tensorHom (𝟙 a) (tensorHom (𝟙 b) (swapHead x b z)))).symm
      (BicatSquare.comp (u := tensorHom (𝟙 x) (tensorHom (𝟙 a) (swapPair b a b z)))
        (f := swapHead x a (tensorObj b (tensorObj a (tensorObj b z))))
        (g := swapHead x a (tensorObj a (tensorObj b (tensorObj b z))))
        (swapHeadNat (𝟙 x) (𝟙 a) (swapPair b a b z)).symm
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pairBraidSquare x b a b z))))
    (BicatSquare.changeSides (Iso.refl _)
      (α_ _ _ _ ≪≫ whiskerLeftIso (swapPair x a b (tensorObj a (tensorObj b z)))
        (compTensorLeftTwice a b (swapHead x a (tensorObj b z))
          (tensorHom (𝟙 a) (swapHead x b z))))
      (BicatSquare.comp (pairBraidSquare x a a b (tensorObj b z))
        (swapPairNat (𝟙 a) (swapHead x b z) a b)))

/-- The transposed squares of an exchange paste along a changed composite. -/
theorem isCompatible_swapHeadNat_symm_changed (x a : M) {p q r : M} (h : p ⟶ q) (h' : q ⟶ r)
    {k : p ⟶ r} (S : h ≫ h' ≅ k) :
    IsCompatible
      (BicatSquare.paste (u := tensorHom (𝟙 x) (tensorHom (𝟙 a) h))
        (swapHeadNat (𝟙 x) (𝟙 a) h).symm (swapHeadNat (𝟙 x) (𝟙 a) h').symm)
      (swapHeadNat (𝟙 x) (𝟙 a) k).symm
      (compTensorLeftTwice x a h h' ≪≫ tensorIso (Iso.refl _) (tensorIso (Iso.refl _) S))
      (compTensorLeft a _ _ ≪≫
        tensorIso (Iso.refl _) (compTensorLeft x h h' ≪≫ tensorIso (Iso.refl _) S)) := by
  have n := BicatSquare.IsNatural.isCompatible_symm
    (p := tensorIso (Iso.refl (𝟙 x)) (tensorIso (Iso.refl (𝟙 a)) S))
    (q := tensorIso (Iso.refl (𝟙 a)) (tensorIso (Iso.refl (𝟙 x)) S))
    (swapHeadNat_natural (𝟙 (𝟙 x)) (𝟙 (𝟙 a)) S.hom)
  have h₁ := (swapHeadNat_symm_paste x a h h').trans n
  have e : compTensorLeft a (tensorHom (𝟙 x) h) (tensorHom (𝟙 x) h') ≪≫
      tensorIso (Iso.refl _) (compTensorLeft x h h' ≪≫ tensorIso (Iso.refl _) S) =
      compTensorLeftTwice a x h h' ≪≫ tensorIso (Iso.refl _) (tensorIso (Iso.refl _) S) := by
    refine Eq.trans ?_ (Iso.trans_assoc _ _ _).symm
    refine congrArg (compTensorLeft a _ _ ≪≫ ·) ?_
    conv_lhs => rw [← Iso.refl_trans (Iso.refl (𝟙 a))]
    exact BicatSquare.tensorIso_trans _ _ _ _
  rw [e]
  exact h₁

/-- An identity behind a composite under a factor. -/
theorem compTensorLeft_trans_rightUnitor (y : M) {p q : M} (f : p ⟶ q) {h : q ⟶ q} (i : h ≅ 𝟙 q) :
    compTensorLeft y f h ≪≫ tensorIso (Iso.refl _) (whiskerLeftIso f i ≪≫ ρ_ f) =
      whiskerLeftIso (tensorHom (𝟙 y) f) (tensorIso (Iso.refl _) i ≪≫ tensorId y q) ≪≫ ρ_ _ := by
  have hn := HomFunctor.compTensorLeft_natural_right y f i.hom
  have he := compTensorLeft_comp_id y f
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  have hsplit : (tensorIso (Iso.refl (𝟙 y)) (whiskerLeftIso f i ≪≫ ρ_ f)).hom =
      tensorHom₂ (𝟙 (𝟙 y)) (f ◁ i.hom) ≫ tensorHom₂ (𝟙 (𝟙 y)) (ρ_ f).hom := by
    rw [← HomFunctor.tensorHom₂_comp]; simp
  rw [hsplit, ← Category.assoc]
  change (compTensorLeft y f h).hom ≫ tensorHom₂ (𝟙 (𝟙 y)) (f ◁ i.hom) ≫
      tensorHom₂ (𝟙 (𝟙 y)) (ρ_ f).hom =
    tensorHom (𝟙 y) f ◁ tensorHom₂ (𝟙 (𝟙 y)) i.hom ≫
      tensorHom (𝟙 y) f ◁ (tensorId y q).hom ≫ (ρ_ _).hom
  rw [← he, whiskerLeft_hom_inv_assoc, reassoc_of% hn]

/-- An identity in front of a composite under a factor. -/
theorem compTensorLeft_trans_leftUnitor (y : M) {p q : M} (f : p ⟶ q) :
    compTensorLeft y (𝟙 p) f ≪≫ tensorIso (Iso.refl _) (λ_ f) =
      whiskerRightIso (tensorId y p) (tensorHom (𝟙 y) f) ≪≫ λ_ _ := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom]
  rw [← compTensorLeft_id_comp y f, hom_inv_whiskerRight_assoc]
  rfl

/-- Passing behind a pair is passing behind each of its factors. -/
theorem coevPassBehindPair_eq (x z : M) :
    coevPassBehindPair c x z =
      BicatSquare.changeSides (Iso.refl _)
        (exchangeRegroup x a (swapHead x b (tensorObj a (tensorObj b z)))
          (tensorHom (𝟙 b) (swapPair x a b z))).symm
        (BicatSquare.comp (u := tensorHom (𝟙 x) (tensorHom (𝟙 a) (tensorHom (𝟙 b) (coevHead c z))))
          (f := swapHead x a (tensorObj b z))
          (g := swapHead x a (tensorObj b (tensorObj a (tensorObj b z))))
          (swapHeadNat (𝟙 x) (𝟙 a) (tensorHom (𝟙 b) (coevHead c z))).symm
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevPassBehind c x b z))) := by
  have hn : (swapPairNat (𝟙 x) (coevHead c z) a b).symm =
      BicatSquare.comp (u := tensorHom (𝟙 x) (tensorHom (𝟙 a) (tensorHom (𝟙 b) (coevHead c z))))
        (f := swapHead x a (tensorObj b z))
        (g := swapHead x a (tensorObj b (tensorObj a (tensorObj b z))))
        (swapHeadNat (𝟙 x) (𝟙 a) (tensorHom (𝟙 b) (coevHead c z))).symm
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          (swapHeadNat (𝟙 x) (𝟙 b) (coevHead c z)).symm) := by
    simp only [swapPairNat]
    rw [paste_symm, tensor_id_left_symm]
  simp only [coevPassBehindPair, coevPassBehind, hn, BicatSquare.tensor_id_changeSides,
    BicatSquare.tensor_id_comp, comp_changeSides_right, changeSides_changeSides]
  rw [← (isNatural_comp_assoc _ _ _).inv_cells.changeSides_eq (p := (α_ _ _ _).symm)
    (q := (α_ _ _ _).symm), changeSides_changeSides]
  congr 1
  · rw [compTensorLeft_trans_rightUnitor]
    exact rightUnitor_regroup _ _ _
  · rw [tensorIso_refl, Iso.trans_refl]
    simp only [exchangeRegroup]
    ext
    simp

/-- A passage above, behind a factor, is a passage behind it with the square it follows. -/
theorem coevPassAbove_behind (x z : M) :
    BicatSquare.changeSides (Iso.refl _)
        (exchangeRegroup x a (swapPair x a b (tensorObj b z))
          (tensorHom (𝟙 a) (tensorHom (𝟙 b) (swapHead x b z)))).symm
        (BicatSquare.comp (u := tensorHom (𝟙 x) (tensorHom (𝟙 a) (coevHead c (tensorObj b z))))
          (f := swapHead x a (tensorObj b z))
          (g := swapHead x a (tensorObj a (tensorObj b (tensorObj b z))))
          (swapHeadNat (𝟙 x) (𝟙 a) (coevHead c (tensorObj b z))).symm
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevPassAbove c x (swapHead x b z)))) =
      BicatSquare.comp (coevPassBehind c x a (tensorObj b z))
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevHeadNat c (swapHead x b z))) := by
  simp only [coevPassAbove, coevPassBehind, BicatSquare.tensor_id_changeSides,
    BicatSquare.tensor_id_comp, comp_changeSides_right, comp_changeSides_left,
    changeSides_changeSides]
  rw [← (isNatural_comp_assoc _ _ _).changeSides_eq (p := α_ _ _ _) (q := α_ _ _ _),
    changeSides_changeSides]
  congr 1
  · rw [compTensorLeft_trans_leftUnitor]
    exact leftUnitor_regroup _ _ _
  · rw [tensorIso_refl, Iso.trans_refl]
    simp only [exchangeRegroup]
    ext
    simp

/-- Two passages above, one after the other, are one above their composite. -/
theorem coevPassAbove_comp (x z : M) :
    BicatSquare.changeSides (Iso.refl _)
        (α_ _ _ _ ≪≫ whiskerLeftIso (swapPair x a b (tensorObj a (tensorObj b z)))
          (compTensorLeftTwice a b (swapHead x a (tensorObj b z))
            (tensorHom (𝟙 a) (swapHead x b z))))
        (BicatSquare.comp (coevPassAbove c x (swapHead x a (tensorObj b z)))
          (coevHeadNat c (tensorHom (𝟙 a) (swapHead x b z)))) =
      coevPassAbove c x (swapPair x a b z) := by
  have e := coevHeadNat_comp c (swapHead x a (tensorObj b z)) (tensorHom (𝟙 a) (swapHead x b z))
  simp only [coevPassAbove]
  change _ = BicatSquare.changeSides (λ_ _) (Iso.refl _) (BicatSquare.comp _
    (coevHeadNat c (swapHead x a (tensorObj b z) ≫ tensorHom (𝟙 a) (swapHead x b z))))
  rw [e]
  simp only [comp_changeSides_right, comp_changeSides_left, changeSides_changeSides]
  rw [← (isNatural_comp_assoc _ _ _).inv_cells.changeSides_eq (p := (α_ _ _ _).symm)
    (q := (α_ _ _ _).symm), changeSides_changeSides]
  congr 1
  · generalize swapHead x a (tensorObj b z) = S, tensorHom (𝟙 a) (swapHead x b z) = T
    ext
    simp
  · simp only [compTensorLeftTwice]
    generalize swapPair x a b (tensorObj a (tensorObj b z)) = S
    generalize compTensorLeft b (swapHead x a (tensorObj b z))
      (tensorHom (𝟙 a) (swapHead x b z)) = C
    have hC : compTensorLeft a (tensorHom (𝟙 b) (swapHead x a (tensorObj b z)))
          (tensorHom (𝟙 b) (tensorHom (𝟙 a) (swapHead x b z))) ≪≫ tensorIso (Iso.refl _) C =
        tensorComp _ _ _ _ ≪≫ tensorIso (λ_ (𝟙 a)) C := by
      ext
      simp only [Iso.trans_hom, Category.assoc]
      congr 1
      change tensorHom₂ _ _ ≫ tensorHom₂ _ _ = tensorHom₂ _ _
      rw [← HomFunctor.tensorHom₂_comp]
      simp
    rw [hC]
    generalize tensorComp _ _ _ _ ≪≫ tensorIso (λ_ (𝟙 a)) C = K
    ext
    simp

/-- A factor passes the passage of a pair, given the passages of two factors. -/
theorem isCompatible_coevPairPass (x z : M)
    (hb : IsCompatible (BicatSquare.paste (coevPassBehind c x b z) (pairBraidSquare x b a b z))
      (coevPassAbove c x (swapHead x b z))
      (compTensorLeft x (tensorHom (𝟙 b) (coevHead c z)) (swapPair b a b z) ≪≫
        tensorIso (Iso.refl _) (coevHeadSlide c b z))
      (coevHeadSlide c b (tensorObj x z)))
    (ha : IsCompatible
      (BicatSquare.paste (coevPassBehind c x a (tensorObj b z))
        (pairBraidSquare x a a b (tensorObj b z)))
      (coevPassAbove c x (swapHead x a (tensorObj b z)))
      (compTensorLeft x (tensorHom (𝟙 a) (coevHead c (tensorObj b z)))
          (swapPair a a b (tensorObj b z)) ≪≫
        tensorIso (Iso.refl _) (coevHeadSlide c a (tensorObj b z)))
      (coevHeadSlide c a (tensorObj x (tensorObj b z)))) :
    IsCompatible (BicatSquare.paste (coevPassBehindPair c x z) (swapPairTwicePass x a b z))
      (coevPassAbove c x (swapPair x a b z)) (coevPairPassLeft c x z)
      (coevPairPass c (tensorObj x z)) := by
  have k₁ := (isCompatible_swapHeadNat_symm_changed x a (tensorHom (𝟙 b) (coevHead c z))
    (swapPair b a b z) (coevHeadSlide c b z)).comp
    ((isCompatible_compTensorLeft (𝟙 a) (coevPassBehind c x b z)
        (pairBraidSquare x b a b z)).trans
      ((isCompatible_refl (BicatSquare.id (𝟙 a))).tensor hb))
  rw [← comp_paste] at k₁
  have k₁' := k₁.changeSides (Iso.refl _)
    (exchangeRegroup x a (swapPair x a b (tensorObj b z))
      (tensorHom (𝟙 a) (tensorHom (𝟙 b) (swapHead x b z)))).symm
  rw [← paste_changeSides _ (exchangeRegroup x a (swapHead x b (tensorObj a (tensorObj b z)))
      (tensorHom (𝟙 b) (swapPair x a b z))).symm, ← coevPassBehindPair_eq,
    coevPassAbove_behind] at k₁'
  have k₂ := ha.comp (coevHeadSlide_natural c (𝟙 a) (swapHead x b z))
  rw [← comp_paste] at k₂
  have k₂' := k₂.changeSides (Iso.refl _)
    (α_ _ _ _ ≪≫ whiskerLeftIso (swapPair x a b (tensorObj a (tensorObj b z)))
      (compTensorLeftTwice a b (swapHead x a (tensorObj b z))
        (tensorHom (𝟙 a) (swapHead x b z))))
  rw [← paste_changeSides _ (Iso.refl _), changeSides_refl, coevPassAbove_comp] at k₂'
  exact (isCompatible_paste_assoc _ _ _).symm.trans ((k₁'.pasteRight _).trans k₂')

end Canon.SymmetricMonoidalBicategoryData
