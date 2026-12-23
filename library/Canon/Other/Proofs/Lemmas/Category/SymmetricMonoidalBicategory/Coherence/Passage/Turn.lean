import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidToEnd
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Pairs
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairPrism

/-!
# A factor passes the exchange within a pair

The passage of an exchange within a pair, by the braid relation, agrees with the passage of its
braiding along the square of the exchange on the associators, also with a further factor behind.

## Main results

* `isNatural_passMap_forward`: the agreement at a pair.
* `isNatural_passFirst_pairSecond`: the agreement with a further factor behind the pair.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The passage of a braiding agrees with the braid relation along the square of the exchange. -/
theorem isNatural_passMap_forward (x a b z : M) :
    IsNatural (passComp (passMap (braiding a b) x z) (swapPairForward x b a z))
      (passComp (swapPairForward x a b z) (braidFace x a b z))
      (tensorHom₂ (𝟙 (𝟙 x)) (exchangeSquare a b z).hom)
      (exchangeSquare a b (tensorObj x z)).hom := by
  have hK := (isCompatible_paste_mate_tensorLeft (𝟙 x) (exchangeSquare a b z)).symm
  have hB : IsCompatible (braidFace x a b z)
      (paste (BicatSquare.tensor (BicatSquare.id (𝟙 x)) (exchangeSquare a b z).mate)
        (paste (slideNat x a b z) (exchangeSquare a b (tensorObj x z))))
      (blockExchange x a b z) (blockExchange x b a z) := by
    have h := isCompatible_braidFace x a b z
    simpa only [blockSlide, Iso.symm_symm_eq] using h
  have h := conjForward_natural hB hK
  rw [← swapPairForward_eq_conjForward, ← swapPairForward_eq_conjForward] at h
  rw [show slideNat x a b z = passMap (braiding a b) x z from (passMap_eq _ x z).symm] at h
  refine h.changeSides ?_ (by simp)
  generalize exchangeSquare a b z = E
  simp
  erw [← tensor.map₂_comp, ← tensor.map₂_comp]
  simp

/-- The exchange behind a pair agrees on both sides of the exchange within the pair. -/
theorem isNatural_exchangeSquare_behind (a b : M) {p q : M} (s : p ⟶ q) :
    IsNatural (u := tensorHom (𝟙 (tensorObj a b)) s)
      (v := tensorHom (𝟙 b) (tensorHom (𝟙 a) s))
      (comp (Iso.symm (elbowExchangeSquare (braiding a b) s)) (associatorNatThird b a s).symm)
      (comp (u := tensorHom (𝟙 (tensorObj a b)) s) (associatorNatThird a b s).symm
        (Iso.symm (swapHeadNat (𝟙 a) (𝟙 b) s)))
      (exchangeSquare a b p).hom (exchangeSquare a b q).hom := by
  have k := (isCompatible_exchangeSquare (𝟙 a) (𝟙 b) s).isNatural_symm
  rw [paste_symm, paste_symm] at k
  have hA := fun a b : M => (isNatural_changeSides (associatorNat (𝟙 a) (𝟙 b) s)
    (tensorIso (tensorId a b) (Iso.refl s)) (Iso.refl _)).isCompatible_symm
      (p := tensorIso (tensorId a b) (Iso.refl s)) (q := Iso.refl _)
  have hb := ((isNatural_changeSides (idSides (braiding a b)) (tensorId a b).symm
    (tensorId b a).symm).isCompatible_symm (p := (tensorId a b).symm)
      (q := (tensorId b a).symm)).symm.tensor (isCompatible_refl (idSides s))
  rw [← isTransformation.braidingNat_id'] at hb
  rw [elbowExchangeSquare, tensor_symm]
  have e : ∀ a b : M, changeSides (tensorIso (tensorId a b) (Iso.refl s)) (Iso.refl _)
      (associatorNat (𝟙 a) (𝟙 b) s) = associatorNatThird a b s := fun a b => by
    ext
    simp
  simp only [e] at hA
  refine k.congr (P := tensorIso (tensorId a b) (Iso.refl s)) (Q := Iso.refl _) ?_ ?_
  · rw [tensor_symm]
    exact hb.comp (hA b a)
  · exact (hA a b).comp (isCompatible_refl (swapHeadNat (𝟙 a) (𝟙 b) s).symm)

/-- The passage of a braiding on the first member of a pair agrees with the braid relation. -/
theorem isNatural_passFirst_pairSecond (x a b c z : M) :
    IsNatural (passComp (passFirst (braiding a b) x c z) (pairSecond x c b a z))
      (passComp (pairSecond x c a b z) (pairExchangeHead x a b c z))
      (tensorHom₂ (𝟙 (𝟙 x)) (exchangeSquare a b (tensorObj c z)).hom)
      (exchangeSquare a b (tensorObj c (tensorObj x z))).hom := by
  have h := ((isNatural_passMap_forward x a b (tensorObj c z)).passPaste
    (isNatural_exchangeSquare_behind a b (swapHead x c z))).changeEnds
      (Iso.refl _) (exchangeRegroup x b _ _)
  have e : passFirst (braiding a b) x c z = changeEnds (Iso.refl _) (Iso.refl _)
      (passFirst (braiding a b) x c z) := by
    ext
    simp
  simp only [pairSecond, pairExchangeHead]
  rw [e, passComp_changeEnds, passComp_changeEnds]
  exact h

end Canon.SymmetricMonoidalBicategoryData
