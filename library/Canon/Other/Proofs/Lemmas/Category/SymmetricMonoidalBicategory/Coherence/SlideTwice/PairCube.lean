import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Laws
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairPrism

/-!
# Two exchanges with a pair against the exchange of the two factors

Pushed to the right end, the prism formed by exchanging two factors with each other and with a
pair is the pentagonator's prism between five factors, so the prism itself commutes.

## Main results

* `isNatural_pairExchange`: the prism commutes.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u

namespace BicatSquare

variable {B : Type u} [Bicategory.{w, v} B] {a a' b b' c c' : B}

/-- The second factor of a pasting cancels from naturality. -/
theorem IsNatural.of_paste_right {u : a ⟶ b} {v : a' ⟶ b'} {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'}
    {u' : b ⟶ c} {v' : b' ⟶ c'} {h h₁ : c ⟶ c'} {s : BicatSquare u v f g}
    {s₁ : BicatSquare u v f₁ g₁} {t : BicatSquare u' v' g h} {t₁ : BicatSquare u' v' g₁ h₁}
    {p : f ⟶ f₁} {q : g ⟶ g₁} {r : h ⟶ h₁} {v₀ : c' ⟶ b'} (i : v' ≫ v₀ ≅ 𝟙 b')
    (ht : IsNatural t t₁ q r)
    (hp : IsNatural (BicatSquare.paste s t) (BicatSquare.paste s₁ t₁) p r) :
    IsNatural s s₁ p q := by
  simp only [IsNatural] at ht hp ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at hp
  refine whiskerRight_injective_of_iso i ?_
  rw [← cancel_mono ((α_ u g₁ v').hom ≫ u ◁ t₁.hom ≫ (α_ u u' h₁).inv),
    ← cancel_epi (α_ f v v').inv]
  calc
    _ = p ▷ (v ≫ v') ≫ (α_ f₁ v v').inv ≫ s₁.hom ▷ v' ≫ (α_ u g₁ v').hom ≫ u ◁ t₁.hom ≫
          (α_ u u' h₁).inv := by bicategory
    _ = 𝟙 _ ⊗≫ s.hom ▷ v' ⊗≫ u ◁ (t.hom ≫ u' ◁ r) ⊗≫ 𝟙 _ := by rw [hp]; bicategory
    _ = _ := by rw [← ht]; bicategory

end BicatSquare

namespace SymmetricMonoidalBicategoryData

open CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The braiding squares behind a fixed factor respect composites. -/
theorem isNatural_braidingNat_comp (x : M) {p q r : M} (f : p ⟶ q) (f' : q ⟶ r) :
    BicatSquare.IsNatural
      (BicatSquare.comp (braidingNat (𝟙 x) f) (braidingNat (𝟙 x) f'))
      (braidingNat (𝟙 x) (f ≫ f')) (compTensorLeft x f f').hom
      (compTensorRight f f' x).hom := by
  convert (BicatSquare.isNatural_changeSides _ (Iso.refl _) (compTensorRight f f' x)).trans
    (SwapWord.braidingNat_id_comp f f') using 1
  · simp
  · simp [HomFunctor.tensorHom₂_id]

/-- The slide of a second factor past a pair, behind a first factor. -/
abbrev pairSlideCell (x y a b z : M) :
    tensorHom (𝟙 x) (tensorHom (𝟙 y) (associator a b z).hom) ≫
        tensorHom (𝟙 x) (swapHead y a (tensorObj b z)) ≫
          tensorHom (𝟙 x) (tensorHom (𝟙 a) (swapHead y b z)) ≅
      tensorHom (𝟙 x) (swapHead y (tensorObj a b) z) ≫
        tensorHom (𝟙 x) (associator a b (tensorObj y z)).hom :=
  whiskerLeftIso _ (compTensorLeft x _ _) ≪≫ compTensorLeft x _ _ ≪≫
    tensorIso (Iso.refl (𝟙 x)) (swapPairForward y a b z) ≪≫ (compTensorLeft x _ _).symm

/-- Exchanging two factors commutes with exchanging both with a pair. -/
theorem isNatural_pairExchange (x y a b z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (pairFirst x y a b z)
        (BicatSquare.comp (pairExchangeHead x y a b z) (pairExchangeTail x y a b z)))
      (BicatSquare.comp (braidFace x y (tensorObj a b) z) (pairSecond x y a b z))
      (pairSlideCell x y a b z).hom (swapPairForward y a b (tensorObj x z)).hom := by
  have hL := (isCompatible_pairFirst_hex x y a b z).comp
    ((isCompatible_pairExchangeHead_hex x y a b z).comp
      (isCompatible_pairExchangeTail_hex x y a b z))
  have hR := (isCompatible_braidFace_hex x y (tensorObj a b) z).comp
    (isCompatible_pairSecond_hex x y a b z)
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste, ← BicatSquare.comp_paste,
    ← BicatSquare.comp_paste] at hL
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at hR
  have hβ := ((((BicatSquare.isNatural_refl
        (braidingNat (𝟙 x) (tensorHom (𝟙 y) (associator a b z).hom))).comp
      (isNatural_braidingNat_comp x (swapHead y a (tensorObj b z))
        (tensorHom (𝟙 a) (swapHead y b z)))).trans
      (isNatural_braidingNat_comp x _ _)).trans
    (isTransformation.braidingNat_natural (𝟙 (𝟙 x)) (swapPairForward y a b z).hom)).trans
    (BicatSquare.IsNatural.inv_cells
      (isNatural_braidingNat_comp x (swapHead y (tensorObj a b) z)
        (associator a b (tensorObj y z)).hom))
  have hC := ((BicatSquare.isNatural_refl
      (Iso.symm (furtherFaceTail y a b z x) :
        BicatSquare (chartTriple y (tensorObj a b) z x) (furtherChart y a b z x)
          (tensorHom (tensorHom (𝟙 y) (associator a b z).hom) (𝟙 x))
          (tensorHom (𝟙 y) (associator a b (tensorObj z x)).hom))).comp
      (BicatSquare.isNatural_changeSides
        (BicatSquare.comp (furtherHead y a b z x).symm (furtherTail a y b z x).symm)
        (compTensorRight _ _ x) (Iso.refl _))).trans
    (isNatural_swapPairForward_further y a b z x)
  have h : BicatSquare.IsNatural
      (BicatSquare.paste
        (BicatSquare.comp (pairFirst x y a b z)
          (BicatSquare.comp (pairExchangeHead x y a b z) (pairExchangeTail x y a b z))) _)
      (BicatSquare.paste
        (BicatSquare.comp (braidFace x y (tensorObj a b) z) (pairSecond x y a b z)) _)
      (pairSlideCell x y a b z).hom (swapPairForward y a b (tensorObj z x)).hom :=
    BicatSquare.IsNatural.congr hL.symm hR.symm (by
      let q : tensorHom (tensorHom (𝟙 y) (associator a b z).hom) (𝟙 x) ≫
            tensorHom (swapHead y a (tensorObj b z)) (𝟙 x) ≫
              tensorHom (tensorHom (𝟙 a) (swapHead y b z)) (𝟙 x) ≅
          tensorHom (swapHead y (tensorObj a b) z) (𝟙 x) ≫
            tensorHom (associator a b (tensorObj y z)).hom (𝟙 x) :=
        whiskerLeftIso _ (compTensorRight _ _ x) ≪≫ compTensorRight _ _ x ≪≫
          tensorIso (swapPairForward y a b z) (Iso.refl (𝟙 x)) ≪≫ (compTensorRight _ _ x).symm
      refine BicatSquare.IsNatural.paste (q := q.hom) ?_ ?_
      · convert hβ using 1
        · simp
        · simp [q]
      · convert hC using 1
        · simp [q]
        · simp)
  exact BicatSquare.IsNatural.of_paste_right
    (WeakInverse.tensorLeft a
      (WeakInverse.tensorLeft b (WeakInverse.tensorLeft y (braidingInverse x z)))).unit.symm
    (isNatural_swapPairForward_last y a b (braiding x z)) h

end SymmetricMonoidalBicategoryData

end Canon
