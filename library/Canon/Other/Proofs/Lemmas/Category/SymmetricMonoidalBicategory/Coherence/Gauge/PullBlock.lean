import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.IsoInv
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BlockExchangeToEnd
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Inverse
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.Factor
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ShiftSquare
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SwapUnitOver

/-!
# A factor pulled through a pair, as an exchange with the product

By (SM6.ii) and (SM7) the hexagonator `S` is the inverse of `R`. So the passage of a factor from
behind a pair to its front, which is inverse to the exchange with the pair, agrees along the
bracketings with `S` tensored with what follows.

## Main definitions

* `chartTriplePullTwo`, `chartTriplePullBlock`: the squares of the two exchanges and of the
  exchange with the product, past a further factor.
* `pullPairBlock`: the passage of a pair as an exchange with its product.

## Main results

* `invertSides_hexagonSquare`: the square on inverse sides of `R` is the square of `S`.
* `swapHeadShift_eq_isoInv`, `pullPairBlock_eq_isoInv`: both cells are those between inverses.
* `isNatural_pullPairBlock`: the passage is `S` past a further factor.
-/

namespace Canon

open CategoryTheory Bicategory BicatSquare

universe w v u

namespace SymmetricMonoidalBicategoryData

open SymmetricMonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The inverse of a pasting on three inverse pairs is the square on inverse sides. -/
theorem hexagon_pasting_inverse {B : Type u} [Bicategory.{w, v} B] {p q r s p₁ p₂ : B}
    {f : p ⟶ q} {f' : q ⟶ p} (εf : f' ≫ f ≅ 𝟙 q) {g : q ⟶ r} {g' : r ⟶ q} (ηg : 𝟙 q ≅ g ≫ g')
    (θg : 𝟙 r ≅ g' ≫ g) {h : r ⟶ s} {h' : s ⟶ r} (ηh : 𝟙 r ≅ h ≫ h') (εh : h' ≫ h ≅ 𝟙 s)
    {k₁ : p ⟶ p₁} {l₁ : p₁ ⟶ p} (u₁ : k₁ ≫ l₁ ≅ 𝟙 p) {k₂ : p₁ ⟶ p₂} {l₂ : p₂ ⟶ p₁}
    (u₂ : k₂ ≫ l₂ ≅ 𝟙 p₁) {k₃ : p₂ ⟶ s} {l₃ : s ⟶ p₂} (u₃ : k₃ ≫ l₃ ≅ 𝟙 p₂)
    (R : f ≫ g ≫ h ≅ k₁ ≫ k₂ ≫ k₃) (zg : ηg.hom ▷ g = 𝟙 _ ⊗≫ g ◁ θg.hom ⊗≫ 𝟙 _)
    (zh : ηh.inv ▷ h ≫ (λ_ h).hom = (α_ h h' h).hom ≫ h ◁ εh.hom ≫ (ρ_ h).hom) :
    𝟙 ((g ≫ h) ≫ l₃ ≫ l₂ ≫ l₁ ≫ f) ⊗≫ εf.inv ▷ (g ≫ h ≫ l₃ ≫ l₂ ≫ l₁ ≫ f) ⊗≫
        f' ◁ R.hom ▷ (l₃ ≫ l₂ ≫ l₁ ≫ f) ⊗≫ f' ◁ k₁ ◁ k₂ ◁ u₃.hom ▷ (l₂ ≫ l₁ ≫ f) ⊗≫
        f' ◁ k₁ ◁ u₂.hom ▷ (l₁ ≫ f) ⊗≫ f' ◁ u₁.hom ▷ f ⊗≫ εf.hom ⊗≫ ηg.hom ⊗≫ 𝟙 (g ≫ g') =
      𝟙 _ ⊗≫ g ◁ h ◁ εh.inv ▷ (l₃ ≫ l₂ ≫ l₁ ≫ f) ⊗≫
        g ◁ h ◁ h' ◁ θg.hom ▷ (h ≫ l₃ ≫ l₂ ≫ l₁ ≫ f) ⊗≫
        g ◁ h ◁ h' ◁ g' ◁ εf.inv ▷ (g ≫ h ≫ l₃ ≫ l₂ ≫ l₁ ≫ f) ⊗≫
        g ◁ h ◁ h' ◁ g' ◁ f' ◁ R.hom ▷ (l₃ ≫ l₂ ≫ l₁ ≫ f) ⊗≫
        g ◁ h ◁ h' ◁ g' ◁ f' ◁ k₁ ◁ k₂ ◁ u₃.hom ▷ (l₂ ≫ l₁ ≫ f) ⊗≫
        g ◁ h ◁ h' ◁ g' ◁ f' ◁ k₁ ◁ u₂.hom ▷ (l₁ ≫ f) ⊗≫
        g ◁ h ◁ h' ◁ g' ◁ f' ◁ u₁.hom ▷ f ⊗≫
        g ◁ h ◁ h' ◁ g' ◁ εf.hom ⊗≫ g ◁ ηh.inv ▷ g' ⊗≫ 𝟙 (g ≫ g') := by
  let W := 𝟙 ((g ≫ h) ≫ l₃ ≫ l₂ ≫ l₁ ≫ f) ⊗≫ εf.inv ▷ (g ≫ h ≫ l₃ ≫ l₂ ≫ l₁ ≫ f) ⊗≫
    f' ◁ R.hom ▷ (l₃ ≫ l₂ ≫ l₁ ≫ f) ⊗≫ f' ◁ k₁ ◁ k₂ ◁ u₃.hom ▷ (l₂ ≫ l₁ ≫ f) ⊗≫
    f' ◁ k₁ ◁ u₂.hom ▷ (l₁ ≫ f) ⊗≫ f' ◁ u₁.hom ▷ f ⊗≫ εf.hom
  let Y : h ≫ l₃ ≫ l₂ ≫ l₁ ≫ f ⟶ g' :=
    𝟙 _ ⊗≫ θg.hom ▷ (h ≫ l₃ ≫ l₂ ≫ l₁ ≫ f) ⊗≫ g' ◁ W ⊗≫ 𝟙 g'
  have zh' : 𝟙 h ⊗≫ h ◁ εh.inv ⊗≫ ηh.inv ▷ h ⊗≫ 𝟙 h = 𝟙 h := by
    calc
      _ = 𝟙 h ⊗≫ h ◁ εh.inv ⊗≫ (ηh.inv ▷ h ≫ (λ_ h).hom) ⊗≫ 𝟙 h := by bicategory
      _ = 𝟙 h ⊗≫ h ◁ (εh.inv ≫ εh.hom) ⊗≫ 𝟙 h := by rw [zh]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  symm
  calc
    _ = 𝟙 _ ⊗≫ g ◁ h ◁ εh.inv ▷ (l₃ ≫ l₂ ≫ l₁ ≫ f) ⊗≫
          g ◁ ((h ≫ h') ◁ Y ≫ ηh.inv ▷ g') ⊗≫ 𝟙 (g ≫ g') := by
      dsimp [Y, W]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ (𝟙 h ⊗≫ h ◁ εh.inv ⊗≫ ηh.inv ▷ h ⊗≫ 𝟙 h) ▷ (l₃ ≫ l₂ ≫ l₁ ≫ f) ⊗≫
          g ◁ Y ⊗≫ 𝟙 (g ≫ g') := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ g ◁ θg.hom ⊗≫ 𝟙 _ : 𝟙 q ≫ g ⟶ (g ≫ g') ≫ g) ▷
            (h ≫ l₃ ≫ l₂ ≫ l₁ ≫ f) ⊗≫ g ◁ g' ◁ W ⊗≫ 𝟙 (g ≫ g') := by
      rw [zh']; dsimp [Y]; bicategory
    _ = 𝟙 _ ⊗≫ (ηg.hom ▷ ((g ≫ h) ≫ l₃ ≫ l₂ ≫ l₁ ≫ f) ≫ (g ≫ g') ◁ W) ⊗≫ 𝟙 (g ≫ g') := by
      rw [← zg]; bicategory
    _ = _ := by rw [← whisker_exchange]; dsimp [W]; bicategory

/-- The hexagonator `S` is the inverse of `R`. -/
theorem invertSides_hexagonSquare (x a b : M) :
    BicatSquare.invertSides (hexagonSquare x a b) (braidingInverse x (tensorObj a b))
        ((swapHeadInverse x a b).comp (WeakInverse.tensorLeft a (braidingInverse x b))) =
      shiftSquare a b x := by
  have h := SymmetricMonoidalBicategory.sm6ii a b x
  simp only [SM6ii] at h
  ext
  refine whiskerLeft_injective_of_iso (braidingInverse x (tensorObj a b)).counit ?_
  simp only [BicatSquare.invertSides, WeakInverse.whiskerLeft_whiskerLeftPreimage]
  simp only [shiftSquare, swapHeadShift, hexagonSquare, hexagonatorShift, h, swapHeadInvolution_eq]
  simp only [hexagonExchange]
  generalize hexagonatorForward x a b = R
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso,
    cancelIso₃]
  have key := hexagon_pasting_inverse (associator x a b).counit (syllepsis x (tensorObj a b))
    (syllepsis (tensorObj a b) x) (associator a b x).unit (associator a b x).counit
    (cancelTensorRight (syllepsis x a).symm b) (associator a x b).unit.symm
    (compTensorLeft a (braiding x b) (braiding b x) ≪≫
      tensorIso (Iso.refl _) (syllepsis x b).symm ≪≫ tensorId a _) R ?_ ?_
  · refine Eq.trans ?_ ((congrArg (fun η => 𝟙 _ ⊗≫ η ⊗≫ 𝟙 (braiding x (tensorObj a b) ≫
      braiding (tensorObj a b) x ≫ 𝟙 _)) key).trans ?_)
    · dsimp [whiskerLeftIso, whiskerRightIso, cancelTensorRight]
      bicategory
    · dsimp [whiskerLeftIso, whiskerRightIso, cancelTensorRight]
      bicategory
  · have h7 := SymmetricMonoidalBicategory.sm7 x (tensorObj a b)
    simp only [SM7] at h7
    calc
      _ = 𝟙 _ ⊗≫ (𝟙 (braiding x (tensorObj a b)) ⊗≫
            (syllepsis x (tensorObj a b)).hom ▷ braiding x (tensorObj a b) ⊗≫
            𝟙 (braiding x (tensorObj a b) ≫ braiding (tensorObj a b) x ≫
              braiding x (tensorObj a b))) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [h7]; bicategory
  · simpa [IsZigzag] using isZigzag_equivalence (associator a b x)

/-- Two pastings of a pentagon and bracketings cancel. -/
theorem pentagon_pasting_cancel {B : Type u} [Bicategory.{w, v} B] {o r s t w' x y z : B}
    {βp : o ⟶ r} {βm : r ⟶ o} (pβ : βp ≫ βm ≅ 𝟙 o)
    {A : r ⟶ s} {A' : s ⟶ r} (pA : A ≫ A' ≅ 𝟙 r) (εA : A' ≫ A ≅ 𝟙 s) {C : s ⟶ t} {C' : t ⟶ s}
    (ηC : 𝟙 s ≅ C ≫ C') (εC : C' ≫ C ≅ 𝟙 t) {Hb : t ⟶ w'} {P : r ⟶ x} {P' : x ⟶ r}
    (ηP : 𝟙 r ≅ P ≫ P') {Q : x ⟶ w'} {Q' : w' ⟶ x} (ηQ : 𝟙 x ≅ Q ≫ Q')
    (π : A ≫ C ≫ Hb ≅ P ≫ Q) {A₂ : o ⟶ y} {A₂' : y ⟶ o} (η₂ : 𝟙 o ≅ A₂ ≫ A₂')
    (ε₂ : A₂' ≫ A₂ ≅ 𝟙 y) {H : y ⟶ z} {H' : z ⟶ y} (ηH : 𝟙 y ≅ H ≫ H') (εH : H' ≫ H ≅ 𝟙 z)
    (zA : IsZigzag pA εA) (zC : IsZigzag ηC.symm εC) (z₂ : IsZigzag η₂.symm ε₂)
    (zH : IsZigzag ηH.symm εH) :
    𝟙 (((βp ≫ A) ≫ A' ≫ βm) ≫ A₂ ≫ H) ⊗≫ βp ◁ A ◁ ηC.hom ▷ (A' ≫ βm ≫ A₂ ≫ H) ⊗≫
        βp ◁ A ◁ C ◁ C' ◁ A' ◁ ηP.hom ▷ (βm ≫ A₂ ≫ H) ⊗≫
        βp ◁ A ◁ C ◁ C' ◁ A' ◁ P ◁ ηQ.hom ▷ (P' ≫ βm ≫ A₂ ≫ H) ⊗≫
        βp ◁ A ◁ C ◁ C' ◁ A' ◁ π.inv ▷ (Q' ≫ P' ≫ βm ≫ A₂ ≫ H) ⊗≫
        βp ◁ A ◁ C ◁ C' ◁ εA.hom ▷ (C ≫ Hb ≫ Q' ≫ P' ≫ βm ≫ A₂ ≫ H) ⊗≫
        βp ◁ A ◁ C ◁ εC.hom ▷ (Hb ≫ Q' ≫ P' ≫ βm ≫ A₂ ≫ H) ⊗≫
        βp ◁ π.hom ▷ (Q' ≫ P' ≫ βm ≫ A₂ ≫ H) ⊗≫
        η₂.hom ▷ (βp ≫ P ≫ Q ≫ Q' ≫ P' ≫ βm ≫ A₂ ≫ H) ⊗≫
        A₂ ◁ ηH.hom ▷ (A₂' ≫ βp ≫ P ≫ Q ≫ Q' ≫ P' ≫ βm ≫ A₂ ≫ H) ⊗≫
        A₂ ◁ H ◁ H' ◁ A₂' ◁ βp ◁ P ◁ ηQ.inv ▷ (P' ≫ βm ≫ A₂ ≫ H) ⊗≫
        A₂ ◁ H ◁ H' ◁ A₂' ◁ βp ◁ ηP.inv ▷ (βm ≫ A₂ ≫ H) ⊗≫
        A₂ ◁ H ◁ H' ◁ A₂' ◁ pβ.hom ▷ (A₂ ≫ H) ⊗≫ A₂ ◁ H ◁ H' ◁ ε₂.hom ▷ H ⊗≫
        A₂ ◁ H ◁ εH.hom ⊗≫ 𝟙 (A₂ ≫ H) =
      𝟙 _ ⊗≫ βp ◁ pA.hom ▷ (βm ≫ A₂ ≫ H) ⊗≫ pβ.hom ▷ (A₂ ≫ H) ⊗≫ 𝟙 _ := by
  have z₂' := z₂.inv_whiskerRight
  have zH' := zH.inv_whiskerRight
  have zC' := zC.inv_whiskerRight
  simp only [Iso.symm_inv] at z₂' zH' zC'
  simp only [IsZigzag] at zA
  let W : βp ≫ P ≫ Q ≫ Q' ≫ P' ≫ βm ≫ A₂ ≫ H ⟶ A₂ ≫ H :=
    𝟙 _ ⊗≫ βp ◁ P ◁ ηQ.inv ▷ (P' ≫ βm ≫ A₂ ≫ H) ⊗≫ βp ◁ ηP.inv ▷ (βm ≫ A₂ ≫ H) ⊗≫
      pβ.hom ▷ (A₂ ≫ H) ⊗≫ 𝟙 (A₂ ≫ H)
  let V : 𝟙 r ⟶ A ≫ C ≫ Hb ≫ Q' ≫ P' :=
    ηP.hom ⊗≫ P ◁ ηQ.hom ▷ P' ⊗≫ π.inv ▷ (Q' ≫ P') ⊗≫ 𝟙 (A ≫ C ≫ Hb ≫ Q' ≫ P')
  let V' : A' ⟶ C ≫ Hb ≫ Q' ≫ P' :=
    𝟙 _ ⊗≫ A' ◁ V ⊗≫ εA.hom ▷ (C ≫ Hb ≫ Q' ≫ P') ⊗≫ 𝟙 (C ≫ Hb ≫ Q' ≫ P')
  calc
    _ = 𝟙 _ ⊗≫ βp ◁ A ◁ ((ηC.hom ▷ A' ≫ (C ≫ C') ◁ V') ⊗≫
            C ◁ εC.hom ▷ (Hb ≫ Q' ≫ P') ⊗≫ 𝟙 (C ≫ Hb ≫ Q' ≫ P')) ▷ (βm ≫ A₂ ≫ H) ⊗≫
          βp ◁ π.hom ▷ (Q' ≫ P' ≫ βm ≫ A₂ ≫ H) ⊗≫
          (η₂.hom ▷ (βp ≫ P ≫ Q ≫ Q' ≫ P' ≫ βm ≫ A₂ ≫ H) ≫
            (A₂ ≫ A₂') ◁ W) ⊗≫ A₂ ◁ (ηH.hom ▷ ((A₂' ≫ A₂) ≫ H) ≫ (H ≫ H') ◁ ε₂.hom ▷ H) ⊗≫
          A₂ ◁ H ◁ εH.hom ⊗≫ 𝟙 (A₂ ≫ H) := by
      dsimp [V', V, W]
      calc
        _ = 𝟙 _ ⊗≫ βp ◁ A ◁ ηC.hom ▷ (A' ≫ βm ≫ A₂ ≫ H) ⊗≫
              βp ◁ A ◁ C ◁ C' ◁ A' ◁ ηP.hom ▷ (βm ≫ A₂ ≫ H) ⊗≫
              βp ◁ A ◁ C ◁ C' ◁ A' ◁ P ◁ ηQ.hom ▷ (P' ≫ βm ≫ A₂ ≫ H) ⊗≫
              βp ◁ A ◁ C ◁ C' ◁ A' ◁ π.inv ▷ (Q' ≫ P' ≫ βm ≫ A₂ ≫ H) ⊗≫
              βp ◁ A ◁ C ◁ C' ◁ εA.hom ▷ (C ≫ Hb ≫ Q' ≫ P' ≫ βm ≫ A₂ ≫ H) ⊗≫
              βp ◁ A ◁ C ◁ εC.hom ▷ (Hb ≫ Q' ≫ P' ≫ βm ≫ A₂ ≫ H) ⊗≫
              βp ◁ π.hom ▷ (Q' ≫ P' ≫ βm ≫ A₂ ≫ H) ⊗≫
              η₂.hom ▷ (βp ≫ P ≫ Q ≫ Q' ≫ P' ≫ βm ≫ A₂ ≫ H) ⊗≫
              A₂ ◁ (ηH.hom ▷ (A₂' ≫ βp ≫ P ≫ Q ≫ Q' ≫ P' ≫ βm ≫ A₂ ≫ H) ≫
                (H ≫ H') ◁ A₂' ◁ W) ⊗≫
              A₂ ◁ H ◁ H' ◁ ε₂.hom ▷ H ⊗≫ A₂ ◁ H ◁ εH.hom ⊗≫ 𝟙 (A₂ ≫ H) := by
          dsimp [W]; bicategory
        _ = _ := by rw [← whisker_exchange]; dsimp [W]; bicategory
    _ = 𝟙 _ ⊗≫ βp ◁ A ◁ V' ▷ (βm ≫ A₂ ≫ H) ⊗≫
          βp ◁ A ◁ (𝟙 C ⊗≫ ηC.hom ▷ C ⊗≫ C ◁ εC.hom ⊗≫ 𝟙 C) ▷
            (Hb ≫ Q' ≫ P' ≫ βm ≫ A₂ ≫ H) ⊗≫
          βp ◁ π.hom ▷ (Q' ≫ P' ≫ βm ≫ A₂ ≫ H) ⊗≫ W ⊗≫
          (𝟙 A₂ ⊗≫ η₂.hom ▷ A₂ ⊗≫ A₂ ◁ ε₂.hom ⊗≫ 𝟙 A₂) ▷ H ⊗≫
          A₂ ◁ (𝟙 H ⊗≫ ηH.hom ▷ H ⊗≫ H ◁ εH.hom ⊗≫ 𝟙 H) ⊗≫ 𝟙 (A₂ ≫ H) := by
      rw [← whisker_exchange, ← whisker_exchange, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ βp ◁ ((A ≫ A') ◁ V ⊗≫
            ((α_ A A' A).hom ≫ A ◁ εA.hom ≫ (ρ_ A).hom) ▷ (C ≫ Hb ≫ Q' ≫ P') ⊗≫
            π.hom ▷ (Q' ≫ P') ⊗≫ 𝟙 (P ≫ Q ≫ Q' ≫ P')) ▷ (βm ≫ A₂ ≫ H) ⊗≫ W ⊗≫
          𝟙 (A₂ ≫ H) := by
      rw [zC', z₂', zH']; dsimp [V']; bicategory
    _ = 𝟙 _ ⊗≫ βp ◁ (((A ≫ A') ◁ V ≫ pA.hom ▷ (A ≫ C ≫ Hb ≫ Q' ≫ P')) ⊗≫
            π.hom ▷ (Q' ≫ P') ⊗≫ 𝟙 (P ≫ Q ≫ Q' ≫ P')) ▷ (βm ≫ A₂ ≫ H) ⊗≫ W ⊗≫
          𝟙 (A₂ ≫ H) := by
      rw [← zA]; bicategory
    _ = 𝟙 _ ⊗≫ βp ◁ pA.hom ▷ (βm ≫ A₂ ≫ H) ⊗≫
          βp ◁ ηP.hom ▷ (βm ≫ A₂ ≫ H) ⊗≫ βp ◁ P ◁ ηQ.hom ▷ (P' ≫ βm ≫ A₂ ≫ H) ⊗≫
          βp ◁ (π.inv ≫ π.hom) ▷ (Q' ≫ P' ≫ βm ≫ A₂ ≫ H) ⊗≫ W ⊗≫ 𝟙 (A₂ ≫ H) := by
      rw [whisker_exchange]; dsimp [V]; bicategory
    _ = 𝟙 _ ⊗≫ βp ◁ pA.hom ▷ (βm ≫ A₂ ≫ H) ⊗≫ βp ◁ ηP.hom ▷ (βm ≫ A₂ ≫ H) ⊗≫
          βp ◁ P ◁ (ηQ.hom ≫ ηQ.inv) ▷ (P' ≫ βm ≫ A₂ ≫ H) ⊗≫
          βp ◁ ηP.inv ▷ (βm ≫ A₂ ≫ H) ⊗≫ pβ.hom ▷ (A₂ ≫ H) ⊗≫ 𝟙 (A₂ ≫ H) := by
      rw [Iso.inv_hom_id]; dsimp [W]; bicategory
    _ = 𝟙 _ ⊗≫ βp ◁ pA.hom ▷ (βm ≫ A₂ ≫ H) ⊗≫
          βp ◁ (ηP.hom ≫ ηP.inv) ▷ (βm ≫ A₂ ≫ H) ⊗≫ pβ.hom ▷ (A₂ ≫ H) ⊗≫ 𝟙 (A₂ ≫ H) := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The square of a factor moved to the front of a pair, past a further factor. -/
def chartTriplePullTwo (a b c d : M) :
    BicatSquare (chartTriple a b c d) (chartTriple c a b d)
      (tensorHom (tensorHom (𝟙 a) (braiding b c) ≫ swapHead a c b) (𝟙 d)) (pullPair c a b d) :=
  BicatSquare.changeSides (compTensorRight _ _ d) (Iso.refl _)
    ((chartTripleTail a b c d).comp (chartTripleHead a c b d))

/-- The square of the product of the pair moved behind the factor, past a further factor. -/
def chartTriplePullBlock (a b c d : M) :
    BicatSquare (chartTriple a b c d) (chartTriple c a b d)
      (tensorHom ((associator a b c).inv ≫ braiding (tensorObj a b) c) (𝟙 d))
      ((associator a b (tensorObj c d)).inv ≫ swapHead (tensorObj a b) c d ≫
        tensorHom (𝟙 c) (associator a b d).hom) :=
  whiskerRightIso (compTensorRight _ _ d).symm _ ≪⊗≫
    whiskerRightIso (associator a (tensorObj b c) d).unit
      (tensorHom (associator a b c).inv (𝟙 d) ≫
        tensorHom (braiding (tensorObj a b) c) (𝟙 d) ≫ chartTriple c a b d) ≪⊗≫
    whiskerLeftIso ((associator a (tensorObj b c) d).hom ≫ (associator a (tensorObj b c) d).inv ≫
        tensorHom (associator a b c).inv (𝟙 d))
      (whiskerRightIso (associator (tensorObj a b) c d).unit
        (tensorHom (braiding (tensorObj a b) c) (𝟙 d) ≫ chartTriple c a b d)) ≪⊗≫
    whiskerLeftIso (associator a (tensorObj b c) d).hom
      (whiskerRightIso (pentagonatorMixed a b c d) (swapHead (tensorObj a b) c d ≫
        tensorHom (𝟙 c) (associator a b d).hom)) ≪⊗≫ Iso.refl _

/-- The passage of a pair as an exchange with its product. -/
def pullPairBlock (a b c d : M) :
    pullPair c a b d ≅ (associator a b (tensorObj c d)).inv ≫ swapHead (tensorObj a b) c d ≫
        tensorHom (𝟙 c) (associator a b d).hom :=
  (λ_ _).symm ≪≫ whiskerRightIso (associator a b (tensorObj c d)).counit.symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (associator a b (tensorObj c d)).inv (blockPull c a b d)

/-- The exchange with a pair, followed by the bracketing, has the opposite exchange as inverse. -/
abbrev blockExchangeInverse (c a b d : M) :
    WeakInverse (tensorHom (𝟙 c) (associator a b d).inv ≫ swapHead c (tensorObj a b) d ≫
        (associator a b (tensorObj c d)).hom)
      ((associator a b (tensorObj c d)).inv ≫ swapHead (tensorObj a b) c d ≫
        tensorHom (𝟙 c) (associator a b d).hom) :=
  let i := WeakInverse.tensorLeft c (.ofEquivalence (associator a b d))
  (⟨i.counit.symm, i.unit.symm⟩ : WeakInverse (tensorHom (𝟙 c) (associator a b d).inv)
      (tensorHom (𝟙 c) (associator a b d).hom)).comp₃
    (swapHeadInverse c (tensorObj a b) d) (.ofEquivalence (associator a b (tensorObj c d)))

/-- Tensoring an inverse on the left keeps the triangle identity. -/
theorem isZigzag_weakInverseTensorLeft (x : M) {a b : M} {f : a ⟶ b} {g : b ⟶ a}
    {i : WeakInverse f g} (h : IsZigzag i.unit.symm i.counit) :
    IsZigzag (WeakInverse.tensorLeft x i).unit.symm (WeakInverse.tensorLeft x i).counit := by
  let F := SymmetricMonoidalHomomorphism.leftTensoring x
  have h' := IsZigzag.map F h
  rw [leftTensoring_mapId, leftTensoring_mapId] at h'
  have e₁ : (WeakInverse.tensorLeft x i).unit.symm =
      (F.mapComp f g).symm ≪≫ F.map₂Iso i.unit.symm ≪≫ tensorId x a := by
    ext
    simp only [Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc,
      SymmetricMonoidalHomomorphism.compTensorLeft_eq]
    rfl
  have e₂ : (WeakInverse.tensorLeft x i).counit =
      (F.mapComp g f).symm ≪≫ F.map₂Iso i.counit ≪≫ tensorId x b := by
    ext
    simp only [SymmetricMonoidalHomomorphism.compTensorLeft_eq]
    rfl
  rw [e₁, e₂]
  exact h'

/-- Two exchanges with a pair satisfy the triangle identity. -/
theorem isZigzag_swapPairInverse (x a b z : M) :
    IsZigzag (swapPairInverse x a b z).unit.symm (swapPairInverse x a b z).counit :=
  isZigzag_comp (isZigzag_swapHeadInvolution x a (tensorObj b z))
    (isZigzag_weakInverseTensorLeft a (i := swapHeadInverse x b z)
      (isZigzag_swapHeadInvolution x b z))

/-- An exchange and a braiding have the opposite braiding and exchange as inverse. -/
abbrev pullInverse (c a b : M) :
    WeakInverse (swapHead c a b ≫ tensorHom (𝟙 a) (braiding c b))
      (tensorHom (𝟙 a) (braiding b c) ≫ swapHead a c b) :=
  (swapHeadInverse c a b).comp (WeakInverse.tensorLeft a (braidingInverse c b))

/-- The hexagonator `S` comes from `R` between the inverses. -/
theorem swapHeadShift_eq_isoInv (a b c : M) :
    swapHeadShift a b c = WeakInverse.isoInv (pullInverse c a b)
      ((braidingInverse c (tensorObj a b)).comp (.ofEquivalence (associator a b c)))
      (hexagonExchange c a b) := by
  refine Eq.trans ?_ (WeakInverse.isoInv_comp (braidingInverse c (tensorObj a b))
    (pullInverse c a b)
    (.ofEquivalence (associator a b c)) (hexagonExchange c a b)
    (isZigzag_comp (isZigzag_swapHeadInvolution c a b)
      (isZigzag_weakInverseTensorLeft a (i := braidingInverse c b) (isZigzag_syllepsis c b)))
    (isZigzag_equivalence_inv _)).symm
  erw [invertSides_hexagonSquare c a b]
  have z := isZigzag_equivalence_inv (associator a b c)
  simp only [IsZigzag, Iso.symm_hom] at z
  ext
  simp only [shiftSquare]
  generalize swapHeadShift a b c = σ
  dsimp [whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((associator a b c).counit.inv ▷ (tensorHom (𝟙 a) (braiding b c) ≫
          swapHead a c b) ≫ _ ◁ σ.hom) ⊗≫ (associator a b c).inv ◁ (associator a b c).unit.inv ▷
          braiding (tensorObj a b) c ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ σ.hom ⊗≫ (associator a b c).counit.inv ▷ (associator a b c).inv ▷
          braiding (tensorObj a b) c ⊗≫
          ((α_ _ _ _).hom ≫ (associator a b c).inv ◁ (associator a b c).unit.inv ≫
            (ρ_ _).hom) ▷ braiding (tensorObj a b) c ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ σ.hom ⊗≫ ((associator a b c).counit.inv ≫ (associator a b c).counit.hom) ▷
          (associator a b c).inv ▷ braiding (tensorObj a b) c ⊗≫ 𝟙 _ := by rw [← z]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The passage of a pair comes from the exchange with a pair between the inverses. -/
theorem pullPairBlock_eq_isoInv (a b c d : M) :
    pullPairBlock a b c d = WeakInverse.isoInv (swapPairInverse c a b d)
      (blockExchangeInverse c a b d) (blockExchange c a b d) := by
  refine Eq.trans ?_ (WeakInverse.isoInv_comp₃ (swapHeadInverse c (tensorObj a b) d)
    (swapPairInverse c a b d) (WeakInverse.tensorLeft c (.ofEquivalence (associator a b d)))
    (.ofEquivalence (associator a b (tensorObj c d))) (blockExchange c a b d)
    (isZigzag_swapPairInverse c a b d) (isZigzag_tensorLeft c (associator a b d))
    (isZigzag_equivalence_inv _)).symm
  refine congrArg (fun s => (λ_ _).symm ≪≫
    whiskerRightIso (associator a b (tensorObj c d)).counit.symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (invertSides s (swapHeadInverse c (tensorObj a b) d)
      (swapPairInverse c a b d))) ?_
  ext
  simp only [pairInsertSquare]
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  bicategory

/-- Tensoring on the right keeps the 2-cell between inverses. -/
theorem isoInv_tensorRight {a b : M} {f g : a ⟶ b} {f' g' : b ⟶ a} (i : WeakInverse f f')
    (j : WeakInverse g g') (p : f ≅ g) (x : M) :
    WeakInverse.isoInv (i.tensorRight x) (j.tensorRight x) (tensorIso p (Iso.refl (𝟙 x))) =
      tensorIso (WeakInverse.isoInv i j p) (Iso.refl (𝟙 x)) := by
  let F := SymmetricMonoidalHomomorphism.rightTensoring x
  have e : ∀ {f : a ⟶ b} {g : b ⟶ a} (i : WeakInverse f g), i.tensorRight x = i.map F := by
    intro f g i
    simp only [WeakInverse.tensorRight, WeakInverse.map, rightTensoring_mapId, F,
      SymmetricMonoidalHomomorphism.compTensorRight_eq]
    rfl
  rw [e i, e j]
  exact WeakInverse.isoInv_map F i j p

/-- Two cancellations tensored on the right. -/
theorem cancelTensorRight_cancelIso₂ {a b c : M} {e₁ : a ⟶ b} {e₂ : b ⟶ c} {f₂ : c ⟶ b}
    {f₁ : b ⟶ a} (p₁ : e₁ ≫ f₁ ≅ 𝟙 a) (p₂ : e₂ ≫ f₂ ≅ 𝟙 b) (x : M) :
    ((compTensorRight e₁ e₂ x).hom ▷ _ ≫ _ ◁ (compTensorRight f₂ f₁ x).hom) ≫
        (cancelTensorRight (cancelIso₂ p₁ p₂) x).hom =
      (cancelIso₂ (cancelTensorRight p₁ x) (cancelTensorRight p₂ x)).hom := by
  let F := SymmetricMonoidalHomomorphism.rightTensoring x
  simp only [cancelTensorRight, ← rightTensoring_mapId,
    SymmetricMonoidalHomomorphism.compTensorRight_eq]
  exact map_cancelIso₂ F p₁ p₂

/-- A factor moved to the front of a pair and back is the counit of the exchanges. -/
theorem isNatural_chartTriplePullTwo_comp (a b c d : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (chartTriplePullTwo a b c d) (chartTripleTwoExchanges c a b d))
      (BicatSquare.idSides (chartTriple a b c d))
      ((pullInverse c a b).tensorRight d).counit.hom (swapPairInverse c a b d).counit.hom := by
  have k := isNatural_cancelIso₂ (chartTripleTail_involution a b c d)
    (chartTripleHead_involution a c b d)
  simp only [chartTriplePullTwo, chartTripleTwoExchanges]
  rw [BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides_right,
    BicatSquare.changeSides_changeSides]
  convert (BicatSquare.isNatural_changeSides _ _ _).inv_cells.trans k using 1
  · rw [← cancelTensorRight_cancelIso₂, Iso.eq_inv_comp, Iso.trans_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, whisker_exchange]
  · simp

/-- The exchange of the product past a further factor and back is the unit of the exchanges. -/
theorem isNatural_chartTripleBlock_comp (a b c d : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (chartTripleBlock c a b d) (chartTriplePullBlock a b c d))
      (BicatSquare.idSides (chartTriple c a b d))
      (((braidingInverse c (tensorObj a b)).comp
        (.ofEquivalence (associator a b c))).tensorRight d).unit.inv
      (blockExchangeInverse c a b d).unit.inv := by
  let cT := compTensorRight (braiding c (tensorObj a b)) (associator a b c).hom d
  let cT' := compTensorRight (associator a b c).inv (braiding (tensorObj a b) c) d
  let pβ := cancelTensorRight (syllepsis c (tensorObj a b)).symm d
  let pA := cancelTensorRight (associator a b c).unit.symm d
  have hX : (((braidingInverse c (tensorObj a b)).comp
        (.ofEquivalence (associator a b c))).tensorRight d).unit.inv =
      (_ ◁ cT'.inv ≫ cT.inv ▷ _) ≫ (cancelIso₂ pβ pA).hom := by
    rw [← cancelTensorRight_cancelIso₂]
    simp only [cT, cT', Category.assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]
    rw [show cancelIso₂ (syllepsis c (tensorObj a b)).symm (associator a b c).unit.symm =
      ((braidingInverse c (tensorObj a b)).comp
        (WeakInverse.ofEquivalence (associator a b c))).unit.symm by ext; simp]
    simp only [cancelTensorRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom,
      Category.assoc]
    rfl
  have key := pentagon_pasting_cancel pβ pA (cancelTensorRight (associator a b c).counit d)
    (associator a (tensorObj b c) d).unit (associator a (tensorObj b c) d).counit
    (associator (tensorObj a b) c d).unit (associator a b (tensorObj c d)).unit
    (pentagonator a b c d) (associator c (tensorObj a b) d).unit
    (associator c (tensorObj a b) d).counit
    (WeakInverse.tensorLeft c (.ofEquivalence (associator a b d))).unit
    (WeakInverse.tensorLeft c (.ofEquivalence (associator a b d))).counit
    (isZigzag_cancelTensorRight (isZigzag_equivalence (associator a b c)) d)
    (isZigzag_equivalence _) (isZigzag_equivalence _) (isZigzag_tensorLeft c (associator a b d))
  rw [hX]
  simp only [BicatSquare.IsNatural]
  refine Eq.trans ?_ ((congrArg
    (fun η => (_ ◁ cT'.inv ≫ cT.inv ▷ _) ▷ chartTriple c a b d ≫ η ≫ (ρ_ _).inv) key.symm).trans ?_)
  · clear_value pβ pA cT cT'
    dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
    bicategory
  · simp only [chartTripleBlock, chartTriplePullBlock, pentagonatorMixed,
      swapHeadInvolution_eq, cT, cT', pβ]
    generalize compTensorRight (braiding c (tensorObj a b)) (associator a b c).hom d = e
    generalize compTensorRight (associator a b c).inv (braiding (tensorObj a b) c) d = e'
    let T := chartTriple c a b d
    let X := tensorHom (braiding (tensorObj a b) c) (𝟙 d)
    let B₁ := associator a (tensorObj b c) d
    let P₁ := associator (tensorObj a b) c d
    let Q₁ := associator a b (tensorObj c d)
    let H₁ := tensorHom (𝟙 a) (associator b c d).hom
    let A₁ := tensorHom (associator a b c).inv (𝟙 d)
    let R : (A₁ ≫ X) ≫ T ⟶ B₁.hom ≫ H₁ ≫ Q₁.inv ≫ P₁.inv ≫ X ≫ T :=
      𝟙 _ ⊗≫ B₁.unit.hom ▷ (A₁ ≫ X ≫ T) ⊗≫
        B₁.hom ◁ B₁.inv ◁ A₁ ◁ P₁.unit.hom ▷ (X ≫ T) ⊗≫
        B₁.hom ◁ B₁.inv ◁ A₁ ◁ P₁.hom ◁ Q₁.unit.hom ▷ (P₁.inv ≫ X ≫ T) ⊗≫
        B₁.hom ◁ B₁.inv ◁ A₁ ◁ (pentagonator a b c d).inv ▷ (Q₁.inv ≫ P₁.inv ≫ X ≫ T) ⊗≫
        B₁.hom ◁ B₁.inv ◁ (cancelTensorRight (associator a b c).counit d).hom ▷
          (B₁.hom ≫ H₁ ≫ Q₁.inv ≫ P₁.inv ≫ X ≫ T) ⊗≫
        B₁.hom ◁ B₁.counit.hom ▷ (H₁ ≫ Q₁.inv ≫ P₁.inv ≫ X ≫ T) ⊗≫ 𝟙 _
    let f₀ := tensorHom (braiding c (tensorObj a b)) (𝟙 d)
    let A₂ := associator c (tensorObj a b) d
    let H := WeakInverse.tensorLeft c (.ofEquivalence (associator a b d))
    calc
      _ = 𝟙 _ ⊗≫ tensorHom (braiding c (tensorObj a b) ≫ (associator a b c).hom) (𝟙 d) ◁
            e'.inv ▷ T ⊗≫ (e.inv ▷ ((A₁ ≫ X) ≫ T) ≫
            (f₀ ≫ tensorHom (associator a b c).hom (𝟙 d)) ◁ R) ⊗≫
          f₀ ◁ (pentagonator a b c d).hom ▷ (Q₁.inv ≫ P₁.inv ≫ X ≫ T) ⊗≫
          A₂.unit.hom ▷ (f₀ ≫ P₁.hom ≫ Q₁.hom ≫ Q₁.inv ≫ P₁.inv ≫ X ≫ T) ⊗≫
          A₂.hom ◁ H.unit.hom ▷ (A₂.inv ≫ f₀ ≫ P₁.hom ≫ Q₁.hom ≫ Q₁.inv ≫ P₁.inv ≫ X ≫ T) ⊗≫
          T ◁ tensorHom (𝟙 c) (associator a b d).inv ◁ A₂.inv ◁ f₀ ◁ P₁.hom ◁
            Q₁.unit.inv ▷ (P₁.inv ≫ X ≫ T) ⊗≫
          T ◁ tensorHom (𝟙 c) (associator a b d).inv ◁ A₂.inv ◁ f₀ ◁ P₁.unit.inv ▷ (X ≫ T) ⊗≫
          T ◁ tensorHom (𝟙 c) (associator a b d).inv ◁ A₂.inv ◁
            (cancelTensorRight (syllepsis c (tensorObj a b)).symm d).hom ▷ T ⊗≫
          T ◁ tensorHom (𝟙 c) (associator a b d).inv ◁ A₂.counit.hom ▷
            tensorHom (𝟙 c) (associator a b d).hom ⊗≫
          T ◁ H.counit.hom ⊗≫ 𝟙 _ := by
        dsimp [T, X, B₁, P₁, Q₁, H₁, A₁, R, f₀, A₂, H]
        bicategory
      _ = _ := by
        rw [← whisker_exchange]
        dsimp [T, X, B₁, P₁, Q₁, H₁, A₁, R, f₀, A₂, H, whiskerLeftIso, whiskerRightIso,
          bicategoricalIsoComp, cancelIso₃, BicategoricalCoherence.iso]
        bicategory

/-- Moving a factor to the front of a pair is the hexagonator `S` past a further factor. -/
theorem isNatural_pullPairBlock (a b c d : M) :
    BicatSquare.IsNatural (chartTriplePullTwo a b c d) (chartTriplePullBlock a b c d)
      (tensorHom₂ (swapHeadShift a b c).hom (𝟙 (𝟙 d))) (pullPairBlock a b c d).hom := by
  have hp := (isNatural_blockExchange c a b d).isCompatible_symm
    (p := tensorIso (hexagonExchange c a b) (Iso.refl (𝟙 d))) (q := blockExchange c a b d)
  have hi := (isNatural_chartTriplePullTwo_comp a b c d).isCompatible_symm
  have hj := ((isNatural_chartTripleBlock_comp a b c d).isCompatible_symm
    (p := (((braidingInverse c (tensorObj a b)).comp
      (.ofEquivalence (associator a b c))).tensorRight d).unit.symm)
    (q := (blockExchangeInverse c a b d).unit.symm)).symm
  rw [BicatSquare.comp_symm] at hi hj
  have e : ∀ {x y : M} (u : x ⟶ y), (BicatSquare.idSides u).symm = BicatSquare.id u :=
    fun u => by ext; simp
  erw [e] at hi hj
  have h := isCompatible_isoInv hp hi hj
  rw [isoInv_tensorRight, ← swapHeadShift_eq_isoInv, ← pullPairBlock_eq_isoInv] at h
  exact isNatural_of_isCompatible_symm h

end SymmetricMonoidalBicategoryData

end Canon
