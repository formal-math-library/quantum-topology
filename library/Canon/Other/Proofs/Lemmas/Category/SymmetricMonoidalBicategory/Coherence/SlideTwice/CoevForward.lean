import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.Passage
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Coev
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.ExchangeCoev
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.UnitInserted
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.UnitPrism

/-!
# Sliding an exchange past an inserted pair

The commutation of two passages of an inserted pair with an exchange, read without the units
beside their squares, is the agreement forwards of the slides; hence they agree backwards.

## Main results

* `coevSlideTwice_exchange`: two slides past an inserted pair commute with an exchange.
* `slideTwiceCoev`: two letters slide past an inserted pair as their exchange does.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}
  (c : unit ⟶ tensorObj a b)

/-- Slides commute with an exchange when their squares, beside units, do. -/
theorem forward_of_isNatural_units {B : Type u} [Bicategory.{w, v} B] {A A' P P' Q Q' R R' : B}
    {σ : A ⟶ A'} {T : A ⟶ P} {T' : A' ⟶ P'} {σ₂ : P ⟶ P'} {K : A ⟶ Q} {K' : A' ⟶ Q'}
    {S : P ⟶ Q} {S' : P' ⟶ Q'} {U : Q ⟶ R} {U' : Q' ⟶ R'} {c : A ⟶ R} {c' : A' ⟶ R'}
    {V : R ⟶ R'} {I : A ⟶ A} {I' : A' ⟶ A'} (i : I ≅ 𝟙 A) (i' : I' ≅ 𝟙 A')
    (G : T ≫ S ≅ K) (H : K ≫ U ≅ c) (G' : T' ≫ S' ≅ K') (H' : K' ≫ U' ≅ c')
    (N : σ ≫ T' ⟶ T ≫ σ₂) (θ : σ₂ ≫ S' ≫ U' ⟶ (S ≫ U) ≫ V) (ν : σ ≫ c' ⟶ c ≫ V)
    (h : (σ ◁ ((ρ_ I').hom ≫ i'.hom) ≫ (ρ_ σ).hom ≫ (λ_ σ).inv ≫
            (i.inv ≫ (ρ_ I).inv) ▷ σ) ▷ c' ≫
          (α_ _ _ _).hom ≫ (I ≫ 𝟙 A) ◁ ν ≫ (α_ _ _ _).inv ≫
            ((α_ I (𝟙 A) c).hom ≫ I ◁ ((λ_ c).hom ≫ H.inv) ≫ (α_ _ _ _).inv ≫
              (i.hom ▷ K ≫ (λ_ K).hom ≫ G.inv) ▷ U ≫ (α_ T S U).hom) ▷ V ≫ (α_ _ _ _).hom =
        ((α_ _ _ _).hom ≫
          σ ◁ ((α_ I' (𝟙 A') c').hom ≫ I' ◁ ((λ_ c').hom ≫ H'.inv) ≫ (α_ _ _ _).inv ≫
            (i'.hom ▷ K' ≫ (λ_ K').hom ≫ G'.inv) ▷ U' ≫ (α_ T' S' U').hom) ≫
          (α_ _ _ _).inv ≫ N ▷ (S' ≫ U') ≫ (α_ _ _ _).hom) ≫ T ◁ θ) :
    σ ◁ ((α_ T' S' U').inv ≫ G'.hom ▷ U' ≫ H'.hom) ≫ ν =
      (α_ _ _ _).inv ≫ N ▷ (S' ≫ U') ≫ (α_ _ _ _).hom ≫ T ◁ θ ≫ (α_ _ _ _).inv ≫
        ((α_ T S U).inv ≫ G.hom ▷ U ≫ H.hom) ▷ V := by
  have l : (σ ◁ ((ρ_ I').hom ≫ i'.hom) ≫ (ρ_ σ).hom ≫ (λ_ σ).inv ≫
            (i.inv ≫ (ρ_ I).inv) ▷ σ) ▷ c' ≫
          (α_ _ _ _).hom ≫ (I ≫ 𝟙 A) ◁ ν ≫ (α_ _ _ _).inv ≫
            ((α_ I (𝟙 A) c).hom ≫ I ◁ ((λ_ c).hom ≫ H.inv) ≫ (α_ _ _ _).inv ≫
              (i.hom ▷ K ≫ (λ_ K).hom ≫ G.inv) ▷ U ≫ (α_ T S U).hom) ▷ V ≫ (α_ _ _ _).hom =
      ((σ ◁ ((ρ_ I').hom ≫ i'.hom)) ▷ c' ≫ (ρ_ σ).hom ▷ c') ≫
        ν ≫ H.inv ▷ V ≫ G.inv ▷ U ▷ V ≫ (α_ T S U).hom ▷ V ≫ (α_ _ _ _).hom :=
    calc
      _ = 𝟙 _ ⊗≫ σ ◁ i'.hom ▷ c' ⊗≫ (i.inv ▷ (σ ≫ c') ≫ I ◁ ν) ⊗≫
            (I ◁ H.inv ≫ i.hom ▷ (K ≫ U)) ▷ V ⊗≫ G.inv ▷ U ▷ V ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ σ ◁ i'.hom ▷ c' ⊗≫ ν ⊗≫ (i.inv ≫ i.hom) ▷ (c ≫ V) ⊗≫
            H.inv ▷ V ⊗≫ G.inv ▷ U ▷ V ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange i.inv ν, whisker_exchange i.hom H.inv]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  have r : ((α_ _ _ _).hom ≫
          σ ◁ ((α_ I' (𝟙 A') c').hom ≫ I' ◁ ((λ_ c').hom ≫ H'.inv) ≫ (α_ _ _ _).inv ≫
            (i'.hom ▷ K' ≫ (λ_ K').hom ≫ G'.inv) ▷ U' ≫ (α_ T' S' U').hom) ≫
          (α_ _ _ _).inv ≫ N ▷ (S' ≫ U') ≫ (α_ _ _ _).hom) ≫ T ◁ θ =
      ((σ ◁ ((ρ_ I').hom ≫ i'.hom)) ▷ c' ≫ (ρ_ σ).hom ▷ c') ≫
        σ ◁ H'.inv ≫ σ ◁ G'.inv ▷ U' ≫ σ ◁ (α_ T' S' U').hom ≫ (α_ _ _ _).inv ≫
          N ▷ (S' ≫ U') ≫ (α_ _ _ _).hom ≫ T ◁ θ :=
    calc
      _ = 𝟙 _ ⊗≫ σ ◁ (I' ◁ H'.inv ≫ i'.hom ▷ (K' ≫ U')) ⊗≫ σ ◁ G'.inv ▷ U' ⊗≫
            N ▷ (S' ≫ U') ⊗≫ T ◁ θ ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  have e := (cancel_epi _).1 (l.symm.trans (h.trans r))
  have e' : ν = σ ◁ H'.inv ≫ σ ◁ G'.inv ▷ U' ≫ σ ◁ (α_ T' S' U').hom ≫ (α_ _ _ _).inv ≫
      N ▷ (S' ≫ U') ≫ (α_ _ _ _).hom ≫ T ◁ θ ≫ (α_ _ _ _).inv ≫
        ((α_ T S U).inv ≫ G.hom ▷ U ≫ H.hom) ▷ V := by
    rw [← reassoc_of% e]
    simp
  rw [e']
  simp

/-- Slides past an inserted pair commute with an exchange as their passages do. -/
theorem coevSlideTwice_exchange (x y z : M)
    {q : swapHead x y z ≫ tensorHom (𝟙 y) (𝟙 (tensorObj x z)) ≫ 𝟙 (tensorObj y (tensorObj x z)) ≅
      (tensorHom (𝟙 x) (𝟙 (tensorObj y z)) ≫ 𝟙 (tensorObj x (tensorObj y z))) ≫ swapHead x y z}
    (hq : q = whiskerLeftIso _ (ρ_ _ ≪≫ tensorId y (tensorObj x z)) ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
        whiskerRightIso (ρ_ _ ≪≫ tensorId x (tensorObj y z)).symm _)
    (h : BicatSquare.IsNatural
      (BicatSquare.comp (u := tensorHom (𝟙 x) (tensorHom (𝟙 y) (coevHead c z)))
        (f := swapHead x y z) (g := swapHead x y (tensorObj a (tensorObj b z)))
        (swapHeadNat (𝟙 x) (𝟙 y) (coevHead c z)).symm
        (secondFirst y (coevHeadPass c x z) (coevHeadPass c y (tensorObj x z))))
      (BicatSquare.comp (secondFirst x (coevHeadPass c y z) (coevHeadPass c x (tensorObj y z)))
        (coevHeadNat c (swapHead x y z)))
      q.hom (pairBraid x y a b z).hom) :
    whiskerLeftIso _ (coevSlideTwice c y x z) ≪≫ coevHeadNat c (swapHead x y z) =
        (α_ _ _ _).symm ≪≫
          whiskerRightIso (swapHeadNat (𝟙 x) (𝟙 y) (coevHead c z)).symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (pairBraid x y a b z) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (coevSlideTwice c x y z) _ := by
  subst hq
  have hx := tensor_coevHeadPass_hom c y x z
  have hy := tensor_coevHeadPass_hom c x y z
  simp only [secondFirst] at h
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 y)) (coevHeadPass c x z) = Sx at h hx
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 x)) (coevHeadPass c y z) = Sy at h hy
  simp only [coevSlideTwice]
  simp only [BicatSquare.IsNatural] at h
  generalize pairBraid x y a b z = θ at h ⊢
  generalize swapHeadNat (𝟙 x) (𝟙 y) (coevHead c z) = N at h ⊢
  generalize coevHeadNat c (swapHead x y z) = ν at h ⊢
  generalize compTensorLeft y _ _ ≪≫ tensorIso (Iso.refl _) (coevHeadSlide c x z) = Gx at hx ⊢
  generalize compTensorLeft x _ _ ≪≫ tensorIso (Iso.refl _) (coevHeadSlide c y z) = Gy at hy ⊢
  generalize hHy : coevHeadSlide c y (tensorObj x z) = Hy
  generalize hHx : coevHeadSlide c x (tensorObj y z) = Hx
  generalize tensorId y (tensorObj x z) = iy at h hx ⊢
  generalize tensorId x (tensorObj y z) = ix at h hy ⊢
  ext
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  rw [hx, hy, hHx, hHy] at h
  exact forward_of_isNatural_units ix iy Gy Hx Gx Hy N.inv θ.hom ν.hom h

/-- The slide of an exchange past an inserted pair is computed by sliding both letters. -/
theorem slideTwiceCoev {O : Type o} (obj : O → M) {a b : O}
    (c : unit ⟶ tensorObj (obj a) (obj b)) :
    SlideTwiceCoev obj c :=
  slideTwiceCoev_of_forward obj c fun x y z => coevSlideTwice_exchange c x y z rfl
    (coevHeadPass_exchange c x y z (isNatural_unitInserted x y z (swapUnitSquare_exchange x y z)))

end Canon.SymmetricMonoidalBicategoryData
