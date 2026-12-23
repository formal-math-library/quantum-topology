import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairCube

/-!
# Exchanging two factors past a pair

The braid relation of two factors with the members of a pair, one after the other, agrees with the
braid relation with their product along the bracketings of the pair.

## Main definitions

* `pairBraid`: two factors exchanged with each other and with a pair, in the two orders.

## Main results

* `isNatural_pairBraid`: it agrees with the braid relation with the product of the pair.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The braid relation of two factors with a pair, one member after the other. -/
abbrev pairBraid (x y a b z : M) :
    swapHead x y (tensorObj a (tensorObj b z)) ≫
        tensorHom (𝟙 y) (swapPair x a b z) ≫ swapPair y a b (tensorObj x z) ≅
      (tensorHom (𝟙 x) (swapPair y a b z) ≫ swapPair x a b (tensorObj y z)) ≫
        tensorHom (𝟙 a) (tensorHom (𝟙 b) (swapHead x y z)) :=
  (α_ _ _ _).symm ≪≫
    Iso.symm (BicatSquare.comp (pairExchangeHead x y a b z) (pairExchangeTail x y a b z)) ≪≫
    whiskerRightIso (compTensorLeft x _ _) _ ≪≫
    whiskerLeftIso _ (exchangeRegroup x a _ _).symm ≪≫ (α_ _ _ _).symm

/-- The braid relation with a pair is the braid relation with its product. -/
theorem isNatural_pairBraid (x y a b z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (u := tensorHom (𝟙 x) (tensorHom (𝟙 y) (associator a b z).hom))
        (f := swapHead x y (tensorObj (tensorObj a b) z))
        (g := swapHead x y (tensorObj a (tensorObj b z)))
        (swapHeadNat (𝟙 x) (𝟙 y) (associator a b z).hom).symm
        (secondFirst y (h := tensorHom (𝟙 x) (associator a b z).hom)
          (k := (associator a b (tensorObj x z)).hom) (swapPairForward x a b z).symm
          (swapPairForward y a b (tensorObj x z)).symm))
      (BicatSquare.comp
        (secondFirst x (h := tensorHom (𝟙 y) (associator a b z).hom)
          (k := (associator a b (tensorObj y z)).hom)
          (swapPairForward y a b z).symm (swapPairForward x a b (tensorObj y z)).symm)
        (associatorNatThird a b (swapHead x y z)))
      (swapHeadBraid x y (tensorObj a b) z ≪≫ (α_ _ _ _).symm).hom (pairBraid x y a b z).hom := by
  have e : pairSlideCell x y a b z =
      whiskerLeftIso _ (compTensorLeft x _ _) ≪≫
        BicatSquare.tensor (BicatSquare.id (𝟙 x)) (swapPairForward y a b z) := by
    simp only [pairSlideCell]
    generalize swapPairForward y a b z = S
    ext; simp
    erw [← reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _),
      ← reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _)]
    simp
  have h := isNatural_pairExchange x y a b z
  rw [e] at h
  simp only [secondFirst]
  rw [← tensor_id_left_symm, ← tensor_id_left_symm]
  simp only [BicatSquare.IsNatural, pairBraid, pairFirst, pairSecond, braidFace] at h ⊢
  generalize BicatSquare.comp (pairExchangeHead x y a b z) (pairExchangeTail x y a b z) = Φ at h ⊢
  generalize swapHeadNat (𝟙 x) (𝟙 y) (associator a b z).hom = n at h ⊢
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 y)) (swapPairForward x a b z) = s₂ at h ⊢
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 x)) (swapPairForward y a b z) = r₁ at h ⊢
  generalize swapPairForward y a b (tensorObj x z) = s₃ at h ⊢
  generalize swapPairForward x a b (tensorObj y z) = r₂ at h ⊢
  generalize associatorNatThird a b (swapHead x y z) = r₃ at h ⊢
  generalize swapHeadBraid x y (tensorObj a b) z = β at h ⊢
  generalize exchangeRegroup x a (swapHead x b (tensorObj y z))
    (tensorHom (𝟙 b) (swapHead x y z)) = K₂ at h ⊢
  generalize compTensorLeft x (swapHead y a (tensorObj b z))
    (tensorHom (𝟙 a) (swapHead y b z)) = K₁ at h ⊢
  let V := swapHead x a (tensorObj b (tensorObj y z)) ≫
    tensorHom (𝟙 a) (swapPair x b y z)
  have h' := congrArg Iso.inv (Iso.ext (α := whiskerRightIso (whiskerLeftIso _ K₁ ≪≫ r₁) V ≪≫ _)
    (β := _ ≪≫ whiskerLeftIso _ s₃) h)
  dsimp [whiskerLeftIso, whiskerRightIso, V] at h' ⊢
  let u := tensorHom (𝟙 x) (tensorHom (𝟙 y) (associator a b z).hom)
  let S := tensorHom (𝟙 x) (swapHead y (tensorObj a b) z)
  let W := (swapHead x a (tensorObj b (tensorObj y z)) ≫
    tensorHom (𝟙 a) (swapHead x b (tensorObj y z))) ≫
      tensorHom (𝟙 a) (tensorHom (𝟙 b) (swapHead x y z))
  let T := S ◁ (swapHead x (tensorObj a b) (tensorObj y z) ◁ r₃.hom ⊗≫
    r₂.inv ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) (swapHead x y z)))
  let B := β.hom ▷ (associator a b (tensorObj y (tensorObj x z))).hom
  calc
    _ = 𝟙 _ ⊗≫ B ⊗≫ T ⊗≫
          (r₁.inv ▷ W ≫ (u ≫ tensorHom (𝟙 x) (swapPair y a b z)) ◁ (K₂.hom ≫ K₂.inv)) ⊗≫
          𝟙 _ := by
      rw [Iso.hom_inv_id]; dsimp only [B, T, S, W, u]; bicategory
    _ = 𝟙 _ ⊗≫ B ⊗≫ T ⊗≫
          ((S ≫ tensorHom (𝟙 x) (associator a b (tensorObj y z)).hom) ◁ K₂.hom ≫ r₁.inv ▷ V) ⊗≫
          u ◁ (K₁.inv ≫ K₁.hom) ▷ V ⊗≫
          (u ≫ tensorHom (𝟙 x) (swapPair y a b z)) ◁ K₂.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, whisker_exchange]; dsimp only [B, T, S, W, V, u]; bicategory
    _ = _ := by
      refine Eq.trans ?_ ((congrArg (fun t => 𝟙 _ ⊗≫ t ⊗≫ u ◁ K₁.hom ▷ V ⊗≫
        (u ≫ tensorHom (𝟙 x) (swapPair y a b z)) ◁ K₂.inv ⊗≫ 𝟙 _) h').trans ?_)
      all_goals
        dsimp only [B, T, S, W, V, u]
        bicategory

end Canon.SymmetricMonoidalBicategoryData
