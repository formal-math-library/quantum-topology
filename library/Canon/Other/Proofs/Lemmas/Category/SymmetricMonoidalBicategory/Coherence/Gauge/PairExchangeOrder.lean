import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.BlockOrder
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PairExchangeLast
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PullRightUnit
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.ExchangeCoev

/-!
# The two orders of exchanging two pairs, with the unit for their tail

The exchange of two products of two factors splits into exchanges of the factors, the left product
first or the right one. Behind the right unitors both are the braiding of the products split in
either order, so with the unit for the tail they agree up to a slide.

## Main definitions

* `splitLeftFirst`, `splitRightFirst`: the two splittings.
* `pairsSlide`: their words differ by a slide.

## Main results

* `isNatural_pairSplit_order`: the two splittings agree.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The exchange of two pairs, the left pair split first. -/
abbrev splitLeftFirst (a b c d z : M) :=
  BicatSquare.comp (blockPull (tensorObj c d) a b z)
    (BicatSquare.paste
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pairInsertSquare b c d z))
      (pairInsertSquare a c d (tensorObj b z)))

/-- The exchange of two pairs, the right pair split first. -/
abbrev splitRightFirst (a b c d z : M) :=
  BicatSquare.comp (pairInsertSquare (tensorObj a b) c d z)
    (BicatSquare.paste (blockPull c a b (tensorObj d z))
      (BicatSquare.tensor (BicatSquare.id (𝟙 c)) (blockPull d a b z)))

/-- The two orders of splitting differ by a slide. -/
def pairsSlide (a b c d z : M) :
    tensorHom (𝟙 a) (swapPair b c d z) ≫ swapPair a c d (tensorObj b z) ≅
      pullPair c a b (tensorObj d z) ≫ tensorHom (𝟙 c) (pullPair d a b z) :=
  whiskerRightIso (compTensorLeft a (swapHead b c (tensorObj d z))
      (tensorHom (𝟙 c) (swapHead b d z))).symm _ ≪⊗≫
    whiskerLeftIso (tensorHom (𝟙 a) (swapHead b c (tensorObj d z)))
      (whiskerRightIso (swapHeadNat (𝟙 a) (𝟙 c) (swapHead b d z))
        (tensorHom (𝟙 c) (swapHead a d (tensorObj b z)))) ≪⊗≫
    whiskerLeftIso (tensorHom (𝟙 a) (swapHead b c (tensorObj d z)) ≫
        swapHead a c (tensorObj b (tensorObj d z)))
      (compTensorLeft c (tensorHom (𝟙 a) (swapHead b d z)) (swapHead a d (tensorObj b z))) ≪⊗≫
    Iso.refl _

/-- The exchange with a pair, with the right pair split first, behind the right unitors. -/
theorem isNatural_splitRight_rightUnit (a b c d : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (swapPairRightUnit (tensorObj a b) c d)
        (BicatSquare.paste (blockPull c a b (tensorObj d unit))
          (BicatSquare.tensor (BicatSquare.id (𝟙 c)) (blockPull d a b unit))))
      (BicatSquare.comp
        (BicatSquare.paste (blockPull c a b d)
          (BicatSquare.tensor (BicatSquare.id (𝟙 c)) (shiftSquare a b d)))
        (BicatSquare.paste (pullPairNat (𝟙 c) (rightUnitor d).hom a b)
          (BicatSquare.tensor (BicatSquare.id (𝟙 c)) (pullPairRightUnit d a b))))
      (associatorNatThird a b (tensorHom (𝟙 c) (rightUnitor d).hom)).hom
      (compTensorLeft c _ _ ≪≫ tensorIso (Iso.refl _)
        (compTensorLeft d _ _ ≪≫ tensorIso (Iso.refl _) (rightUnit a b).symm ≪≫ (λ_ _).symm) ≪≫
          (compTensorLeft c _ _).symm).hom := by
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste]
  exact (isNatural_blockPull_last c a b (rightUnitor d).hom).paste
    (isNatural_tensor_id_composites c (isNatural_blockPull_rightUnit d a b))

/-- The exchange with a pair, with the left pair split first, behind the right unitors. -/
theorem isNatural_splitLeft_rightUnit (a b c d : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (pullPairRightUnit (tensorObj c d) a b)
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pairInsertSquare b c d unit))
          (pairInsertSquare a c d (tensorObj b unit))))
      (BicatSquare.comp (exchangesBlock a b c d)
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapPairRightUnit b c d))
          (swapPairNat (𝟙 a) (rightUnitor b).hom c d)))
      (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _)
        (compTensorLeft b _ _ ≪≫ tensorIso (Iso.refl _) (rightUnit c d).symm ≪≫ (λ_ _).symm) ≪≫
          (compTensorLeft a _ _).symm).hom
      (associatorNatThird c d (tensorHom (𝟙 a) (rightUnitor b).hom)).hom := by
  rw [show exchangesBlock a b c d =
    BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (hexagonSquare b c d))
      (pairInsertSquare a c d b) by rw [pairInsertSquare_eq],
    ← BicatSquare.comp_paste, ← BicatSquare.comp_paste]
  exact (isNatural_tensor_id_composites a (isNatural_pairInsertSquare_rightUnit b c d)).paste
    (isNatural_pairInsertSquare_last a c d (rightUnitor b).hom)

/-- The two orders of the exchanges are compatible with the right unitors. -/
theorem isCompatible_order_rightUnit (a b c d : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (pullPairNat (𝟙 c) (rightUnitor d).hom a b)
        (BicatSquare.tensor (BicatSquare.id (𝟙 c)) (pullPairRightUnit d a b)))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapPairRightUnit b c d))
        (swapPairNat (𝟙 a) (rightUnitor b).hom c d))
      (pullExchangesIso a b c d) (pairsSlide a b c d unit).symm := by
  let A := BicatSquare.id (𝟙 a)
  let C := BicatSquare.id (𝟙 c)
  let N := swapHeadNat (𝟙 b) (𝟙 c) (rightUnitor d).hom
  let N₁ := swapHeadNat (𝟙 a) (𝟙 c) (tensorHom (𝟙 b) (rightUnitor d).hom)
  let N₂ := swapHeadNat (𝟙 a) (𝟙 d) (rightUnitor b).hom
  let U := swapHeadRightUnit b d
  have h₁ := BicatSquare.isCompatible_paste_assoc (BicatSquare.tensor A N) N₁
    (BicatSquare.tensor C (BicatSquare.paste (BicatSquare.tensor A U) N₂))
  have h₂ := (((isCompatible_compTensorLeft (𝟙 c) (BicatSquare.tensor A U) N₂).symm).pasteLeft
    N₁).pasteLeft (BicatSquare.tensor A N)
  have h₃ := ((BicatSquare.isCompatible_paste_assoc N₁
    (BicatSquare.tensor C (BicatSquare.tensor A U)) (BicatSquare.tensor C N₂)).symm.trans
    (((isCompatible_swapHeadNat_squares A C U).symm.pasteRight (BicatSquare.tensor C N₂)).trans
      (BicatSquare.isCompatible_paste_assoc (BicatSquare.tensor A (BicatSquare.tensor C U))
        (swapHeadNat (𝟙 a) (𝟙 c) (tensorHom (𝟙 d) (rightUnitor b).hom))
        (BicatSquare.tensor C N₂)))).pasteLeft (BicatSquare.tensor A N)
  have h₄ := (BicatSquare.isCompatible_paste_assoc (BicatSquare.tensor A N)
    (BicatSquare.tensor A (BicatSquare.tensor C U))
    (swapPairNat (𝟙 a) (rightUnitor b).hom c d)).symm.trans
    ((isCompatible_compTensorLeft (𝟙 a) N (BicatSquare.tensor C U)).pasteRight
      (swapPairNat (𝟙 a) (rightUnitor b).hom c d))
  convert h₁.trans (h₂.trans (h₃.trans h₄)) using 1
  all_goals
    simp only [pullExchangesIso, pairsSlide]
    ext
    dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
    bicategory

/-- With the unit for the tail, the two orders of splitting agree. -/
theorem isNatural_pairSplit_order (a b c d : M) :
    BicatSquare.IsNatural (splitRightFirst a b c d unit)
      (whiskerLeftIso _ (pairsSlide a b c d unit).symm ≪≫ splitLeftFirst a b c d unit)
      (associatorNatThird a b (associator c d unit).hom).hom
      (associatorNatThird c d (associator a b unit).hom).inv := by
  let S := tensorObj a b
  let T := tensorObj c d
  let U₀ := swapHeadRightUnit S T
  have hP := isNatural_pairInsertSquare_rightUnit S c d
  have hA := isNatural_blockPull_rightUnit T a b
  have hR := ((BicatSquare.IsNatural.inv_cells (p := α_ _ _ _) (q := α_ _ _ _)
      (BicatSquare.isNatural_comp_assoc U₀ (pairInsertSquare S c d unit) _)).trans
    ((hP.comp (BicatSquare.isNatural_refl _)).trans
      ((BicatSquare.isNatural_comp_assoc (hexagonSquare S c d) _ _).trans
        (((BicatSquare.isNatural_refl (hexagonSquare S c d)).comp
          (isNatural_splitRight_rightUnit a b c d)).trans
          (BicatSquare.IsNatural.inv_cells (p := α_ _ _ _) (q := α_ _ _ _)
            (BicatSquare.isNatural_comp_assoc (hexagonSquare S c d) _ _))))))
  have hL := ((BicatSquare.IsNatural.inv_cells (p := α_ _ _ _) (q := α_ _ _ _)
      (BicatSquare.isNatural_comp_assoc U₀ (blockPull T a b unit) _)).trans
    ((hA.comp (BicatSquare.isNatural_refl _)).trans
      ((BicatSquare.isNatural_comp_assoc (shiftSquare a b T) _ _).trans
        (((BicatSquare.isNatural_refl (shiftSquare a b T)).comp
          (isNatural_splitLeft_rightUnit a b c d)).trans
          (BicatSquare.IsNatural.inv_cells (p := α_ _ _ _) (q := α_ _ _ _)
            (BicatSquare.isNatural_comp_assoc (shiftSquare a b T) _ _))))))
  have hE := ((BicatSquare.isCompatible_refl (hexagonSquare S c d)).comp
    (BicatSquare.isCompatible_changeEnds (Iso.refl _) (pullExchangesIso a b c d)
      (BicatSquare.paste (blockPull c a b d)
        (BicatSquare.tensor (BicatSquare.id (𝟙 c)) (shiftSquare a b d))))).comp
    (isCompatible_order_rightUnit a b c d)
  let Q := (pairsSlide a b c d unit).symm
  have hR₁ := hR.congr ((BicatSquare.isCompatible_refl U₀).comp
    (BicatSquare.isCompatible_changeEnds (Iso.refl _) Q (splitRightFirst a b c d unit))) hE
  have hB := (isNatural_blockOrder a b c d).comp (BicatSquare.isNatural_refl
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapPairRightUnit b c d))
      (swapPairNat (𝟙 a) (rightUnitor b).hom c d)))
  have k : BicatSquare.IsNatural
      (BicatSquare.comp U₀ (BicatSquare.changeEnds (Iso.refl _) Q (splitRightFirst a b c d unit)))
      (BicatSquare.comp U₀ (splitLeftFirst a b c d unit))
      (tensorHom (𝟙 S) (rightUnitor T).hom ◁
        (associatorNatThird a b (associator c d unit).hom).hom)
      (tensorHom (𝟙 T) (rightUnitor S).hom ◁
        (associatorNatThird c d (associator a b unit).hom).inv) := by
    refine BicatSquare.IsNatural.cancel_right ?_ hL
    convert hR₁.trans hB using 1
    · have key := associatorNatThird_replace a b (rightUnitor T).hom (associator c d unit).hom
        (rightUnit c d).symm
      simp only [blockOrderSides]
      generalize associatorNatThird a b (rightUnitor T).hom = N₁,
        associatorNatThird a b (associator c d unit).hom = N₂,
        associatorNatThird a b (tensorHom (𝟙 c) (rightUnitor d).hom) = N at key ⊢
      generalize compTensorLeft S (rightUnitor (tensor.obj (c, d))).hom
        (associator c d unit).hom = Cs at key ⊢
      generalize compTensorLeft a (tensorHom (𝟙 b) (rightUnitor (tensor.obj (c, d))).hom)
        (tensorHom (𝟙 b) (associator c d unit).hom) = Ca at key ⊢
      generalize compTensorLeft a (𝟙 (tensorObj b (tensor.obj (c, d))))
        (tensorHom (𝟙 b) (tensor.map (𝟙 c ×ₘ (rightUnitor d).hom))) = Ci at key ⊢
      generalize compTensorLeft b (rightUnitor (tensor.obj (c, d))).hom
        (associator c d unit).hom = Cb at key ⊢
      refine Eq.trans ?_ (Eq.trans (congrArg (fun t => 𝟙 _ ⊗≫ t ⊗≫ 𝟙 _) key.symm) ?_) <;>
        (dsimp [whiskerLeftIso, whiskerRightIso]; bicategory)
    · have key := associatorNatThird_replace c d (rightUnitor S).hom (associator a b unit).hom
        (rightUnit a b).symm
      simp only [blockOrderEnds]
      generalize associatorNatThird c d (rightUnitor S).hom = N₁,
        associatorNatThird c d (associator a b unit).hom = N₂,
        associatorNatThird c d (tensorHom (𝟙 a) (rightUnitor b).hom) = N at key ⊢
      generalize compTensorLeft T (rightUnitor (tensor.obj (a, b))).hom
        (associator a b unit).hom = Cs at key ⊢
      generalize compTensorLeft c (tensorHom (𝟙 d) (rightUnitor (tensor.obj (a, b))).hom)
        (tensorHom (𝟙 d) (associator a b unit).hom) = Ca at key ⊢
      generalize compTensorLeft c (𝟙 (tensorObj d (tensor.obj (a, b))))
        (tensorHom (𝟙 d) (tensor.map (𝟙 a ×ₘ (rightUnitor b).hom))) = Ci at key ⊢
      generalize compTensorLeft d (rightUnitor (tensor.obj (a, b))).hom
        (associator a b unit).hom = Cd at key ⊢
      dsimp [whiskerLeftIso, whiskerRightIso] at key ⊢
      generalize tensorId c (tensorObj d (tensorObj a b)) = I at key ⊢
      refine Eq.trans ?_ (Eq.trans (congrArg (fun t => 𝟙 _ ⊗≫
        tensorHom (𝟙 T) (rightUnitor S).hom ◁ N₂.inv ⊗≫ t ⊗≫
        (associator c d (tensorObj a b)).hom ◁ I.hom ▷
          tensorHom (𝟙 c) (tensorHom (𝟙 d) (tensorHom (𝟙 a) (rightUnitor b).hom)) ⊗≫
        𝟙 _) key) ?_)
      · calc
          _ = 𝟙 _ ⊗≫ tensorHom (𝟙 T) (rightUnitor S).hom ◁ N₂.inv ⊗≫
                (Cs.hom ≫ tensor.map₂ (𝟙 (𝟙 T) ×ₘ (rightUnit a b).inv)) ▷
                  (associator c d (tensorObj a (tensorObj b unit))).hom ⊗≫ N.hom ⊗≫
                (associator c d (tensorObj a b)).hom ◁ (I.inv ≫ I.hom) ▷
                  tensorHom (𝟙 c) (tensorHom (𝟙 d) (tensorHom (𝟙 a) (rightUnitor b).hom)) ⊗≫
                𝟙 _ := by
            rw [Iso.inv_hom_id]; bicategory
          _ = _ := by dsimp; bicategory
      · calc
          _ = 𝟙 _ ⊗≫ tensorHom (𝟙 T) (rightUnitor S).hom ◁ (N₂.inv ≫ N₂.hom) ⊗≫
                N₁.hom ▷ tensorHom (𝟙 c) (tensorHom (𝟙 d) (associator a b unit).hom) ⊗≫
                (associator c d (tensorObj a b)).hom ◁ (Ca.hom ≫ tensor.map₂ (𝟙 (𝟙 c) ×ₘ
                  (Cd.hom ≫ tensor.map₂ (𝟙 (𝟙 d) ×ₘ (rightUnit a b).inv) ≫ (λ_ _).inv)) ≫
                  Ci.inv ≫ I.hom ▷ _) ⊗≫ 𝟙 _ := by dsimp; bicategory
          _ = _ := by rw [Iso.inv_hom_id]; bicategory
  have h := k.of_comp_left
    (WeakInverse.tensorLeft S (.ofEquivalence (rightUnitor T))).counit
  have h' := h.congr
    (BicatSquare.isCompatible_changeEnds (Iso.refl _) Q _).symm
    (BicatSquare.isCompatible_changeEnds (Iso.refl _) Q.symm _)
  convert h' using 1
  ext
  simp [Q]

end Canon.SymmetricMonoidalBicategoryData
