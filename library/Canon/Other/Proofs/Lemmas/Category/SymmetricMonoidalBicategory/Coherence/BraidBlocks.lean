import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BlockExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidTransport

/-!
# The braid relation through exchanges with a pair

The braid relation between exchanges replaces two exchanges of a factor with the members of a pair
by one exchange with their product, slides this past the exchange within the pair and splits it
again. The slide is read on the bracketings from the naturality of the braiding.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {a a' b b' c c' : M} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c')

/-- The square of an exchange on the associators. -/
abbrev exchangeSquare (a b c : M) :
    BicatSquare (associator a b c).hom (associator b a c).hom (tensorHom (braiding a b) (𝟙 c))
      (swapHead a b c) :=
  (λ_ _).symm ≪≫ whiskerRightIso (associator a b c).unit _ ≪≫ α_ _ _ _

/-- The square of an exchange on the associators is natural in the three factors. -/
theorem isCompatible_exchangeSquare :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (braidingNat f g) (BicatSquare.id h))
        (associatorNat g f h))
      (BicatSquare.paste (associatorNat f g h) (swapHeadNat f g h))
      (exchangeSquare a b c) (exchangeSquare a' b' c') := by
  let R := BicatSquare.paste (BicatSquare.tensor (braidingNat f g) (BicatSquare.id h))
    (associatorNat g f h)
  exact (BicatSquare.isCompatible_id_paste R).symm.trans
    (((BicatSquare.isCompatible_paste_mate (associatorNat f g h)).symm.pasteRight R).trans
      (BicatSquare.isCompatible_paste_assoc (associatorNat f g h) (associatorInvNat f g h) R))

variable (a b c) (d : M)

/-- The square of an exchange with a pair, on the bracketings. -/
abbrev blockSquare :
    BicatSquare (chartTriple a b c d) (associator (tensorObj b c) a d).hom
      (tensorHom (braiding a (tensorObj b c)) (𝟙 d))
      (tensorHom (𝟙 a) (associator b c d).inv ≫ swapHead a (tensorObj b c) d) :=
  exchangeSquare a (tensorObj b c) d ≪≫
    whiskerLeftIso _ ((λ_ _).symm ≪≫
      whiskerRightIso (WeakInverse.tensorLeft a (.ofEquivalence (associator b c d))).unit _ ≪≫
      α_ _ _ _) ≪≫ (α_ _ _ _).symm

/-- The exchange with a product is natural in an exchange within the product. -/
abbrev slideNat :
    BicatSquare (swapHead a (tensorObj b c) d) (swapHead a (tensorObj c b) d)
      (tensorHom (𝟙 a) (tensorHom (braiding b c) (𝟙 d)))
      (tensorHom (braiding b c) (𝟙 (tensorObj a d))) :=
  BicatSquare.changeSides (Iso.refl _) (tensorIso (Iso.refl _) (tensorId a d))
    (swapHeadNat (𝟙 a) (braiding b c) (𝟙 d))

/-- The exchange with a pair slides past the exchange within the pair. -/
abbrev pairSlide :
    BicatSquare (tensorHom (𝟙 a) (associator b c d).inv ≫ swapHead a (tensorObj b c) d)
      (tensorHom (𝟙 a) (associator c b d).inv ≫ swapHead a (tensorObj c b) d)
      (tensorHom (𝟙 a) (swapHead b c d)) (tensorHom (braiding b c) (𝟙 (tensorObj a d))) :=
  BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (exchangeSquare b c d).mate)
    (slideNat a b c d)

/-- The squares of the exchanges with a pair and with the exchanged pair form a cube with the
slide. -/
theorem isNatural_blockSquare :
    BicatSquare.IsNatural
      (BicatSquare.comp (u := chartTriple a b c d) (v := (associator (tensorObj b c) a d).hom)
        (w := (associator (tensorObj c b) a d).hom) (blockSquare a b c d)
        (associatorNatFirst (braiding b c) a d))
      (BicatSquare.comp (chartTripleTail a b c d) (blockSquare a c b d))
      (BicatSquare.tensor (braidingNat (𝟙 a) (braiding b c)) (BicatSquare.id (𝟙 d))).inv
      (pairSlide a b c d).inv := by
  apply BicatSquare.IsCompatible.rotate
  have e : (associatorNatFirst (braiding b c) a d :
      BicatSquare (associator (tensorObj b c) a d).hom (associator (tensorObj c b) a d).hom _ _) =
        BicatSquare.changeSides (Iso.refl _) (tensorIso (Iso.refl _) (tensorId a d))
          (associatorNat (braiding b c) (𝟙 a) (𝟙 d)) := by ext; simp
  rw [e]
  let r := tensorIso (Iso.refl (braiding b c)) (tensorId a d)
  let A := associatorNat (𝟙 a) (braiding b c) (𝟙 d)
  let N := BicatSquare.changeSides (Iso.refl _) r (swapHeadNat (𝟙 a) (braiding b c) (𝟙 d))
  let K := BicatSquare.tensor (BicatSquare.id (𝟙 a)) (exchangeSquare b c d)
  let K' := BicatSquare.tensor (BicatSquare.id (𝟙 a)) (exchangeSquare b c d).mate
  have k₁ := (isCompatible_exchangeSquare (𝟙 a) (braiding b c) (𝟙 d)).changeSides (Iso.refl _) r
  rw [← BicatSquare.paste_changeSides (Iso.refl _) (Iso.refl _) r,
    ← BicatSquare.paste_changeSides (Iso.refl _) (Iso.refl _) r, BicatSquare.changeSides_refl,
    BicatSquare.changeSides_refl] at k₁
  have k₂ := isCompatible_paste_mate_tensorLeft (𝟙 a) (exchangeSquare b c d)
  have k := k₁.trans
    (((BicatSquare.isCompatible_id_paste N).symm.pasteLeft A).trans
      (((k₂.pasteRight N).pasteLeft A).trans
        (((BicatSquare.isCompatible_paste_assoc K K' N).pasteLeft A).trans
          (BicatSquare.isCompatible_paste_assoc A K (BicatSquare.paste K' N)).symm)))
  convert k using 1
  all_goals first
    | rfl
    | (ext; simp [blockSquare])

/-- The square of the exchange with a pair through that on the associator of the pair. -/
theorem chartTripleBlock_eq :
    chartTripleBlock a b c d =
      BicatSquare.changeSides (compTensorRight _ _ d) (α_ _ _ _)
        (BicatSquare.comp (u := chartTriple a b c d) (v := (associator (tensorObj b c) a d).hom)
          (w := chartTriple b c a d) (f' := tensorHom (associator b c a).hom (𝟙 d))
          (g' := (associator b c (tensorObj a d)).hom) (blockSquare a b c d)
          (pentagonator b c a d)) := by
  ext
  dsimp [chartTripleBlock, whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp,
    BicategoricalCoherence.iso]
  bicategory

/-- The middle of the braid relation: the product of a pair is braided past a factor, and the
members of the pair are then exchanged. -/
abbrev braidMiddle :
    (braiding a (tensorObj b c) ≫ (associator b c a).hom) ≫ swapHead b c a ≅
      tensorHom (𝟙 a) (braiding b c) ≫ braiding a (tensorObj c b) ≫ (associator c b a).hom :=
  α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (associator b c a).unit.symm _ ≪≫ λ_ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (braidingNat (𝟙 a) (braiding b c)).symm _ ≪≫ α_ _ _ _

/-- The exchange with a pair followed by the exchange within the pair slides to the exchange
within the pair followed by the exchange with the exchanged pair. -/
abbrev blockSlide :
    (tensorHom (𝟙 a) (associator b c d).inv ≫ swapHead a (tensorObj b c) d ≫
        (associator b c (tensorObj a d)).hom) ≫ swapHead b c (tensorObj a d) ≅
      tensorHom (𝟙 a) (swapHead b c d) ≫ tensorHom (𝟙 a) (associator c b d).inv ≫
        swapHead a (tensorObj c b) d ≫ (associator c b (tensorObj a d)).hom :=
  (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (exchangeSquare b c d).mate)
    (BicatSquare.paste (slideNat a b c d) (exchangeSquare b c (tensorObj a d)))).symm

/-- The slide of the exchange with a pair is natural to the middle of the braid relation. -/
theorem isNatural_blockSlide :
    BicatSquare.IsNatural
      (BicatSquare.comp (chartTripleBlock a b c d) (chartTripleHead b c a d))
      (BicatSquare.comp (chartTripleTail a b c d) (chartTripleBlock a c b d))
      (compTensorRight _ _ d ≪≫ tensorIso (braidMiddle a b c) (Iso.refl _) ≪≫
        (compTensorRight _ _ d).symm).hom
      (blockSlide a b c d).hom := by
  let π : BicatSquare (associator (tensorObj b c) a d).hom (chartTriple b c a d)
      (tensorHom (associator b c a).hom (𝟙 d)) (associator b c (tensorObj a d)).hom :=
    pentagonator b c a d
  let π' : BicatSquare (associator (tensorObj c b) a d).hom (chartTriple c b a d)
      (tensorHom (associator c b a).hom (𝟙 d)) (associator c b (tensorObj a d)).hom :=
    pentagonator c b a d
  let i := (WeakInverse.ofEquivalence (associator b c a)).tensorRight d
  let j := WeakInverse.ofEquivalence (associator b c (tensorObj a d))
  let J := blockSquare a b c d
  let F : BicatSquare (associator (tensorObj b c) a d).hom (associator (tensorObj c b) a d).hom
      _ _ := associatorNatFirst (braiding b c) a d
  let T := chartTripleTail a b c d
  let J' := blockSquare a c b d
  have hz : IsZigzag i.unit.symm i.counit := by
    convert isZigzag_cancelTensorRight (isZigzag_equivalence (associator b c a)) d using 1
    ext; simp [i]
  have k : BicatSquare.IsNatural
      (BicatSquare.comp (BicatSquare.comp J π)
        (BicatSquare.comp (BicatSquare.invert π i j) (BicatSquare.comp F π')))
      (BicatSquare.comp T (BicatSquare.comp J' π')) _ _ :=
    (BicatSquare.isNatural_comp_assoc J π _).trans
      (((BicatSquare.isNatural_refl J).comp
          ((BicatSquare.isNatural_comp_assoc π (BicatSquare.invert π i j) _).inv_cells.trans
            (((BicatSquare.isNatural_comp_invert π i j hz).comp
              (BicatSquare.isNatural_refl _)).trans
              (BicatSquare.isNatural_idSides_comp _)))).trans
        ((BicatSquare.isNatural_comp_assoc J F π').inv_cells.trans
          (((isNatural_blockSquare a b c d).comp (BicatSquare.isNatural_refl π')).trans
            (BicatSquare.isNatural_comp_assoc T J' π'))))
  rw [chartTripleBlock_eq, chartTripleBlock_eq, chartTripleHead, BicatSquare.comp_changeSides_left,
    BicatSquare.comp_changeSides_right, BicatSquare.comp_changeSides_right,
    BicatSquare.changeSides_changeSides]
  refine k.changeSides ?_ ?_
  · have h := map₂_cancel_slide (SymmetricMonoidalHomomorphism.rightTensoring d)
      (e := braiding a (tensorObj b c)) (r := (associator b c a).hom)
      (r' := (associator b c a).inv) (w := tensorHom (braiding b c) (𝟙 a))
      (s := (associator c b a).hom) (m := tensorHom (𝟙 a) (braiding b c))
      (e' := braiding a (tensorObj c b)) (associator b c a).unit.symm
      (braidingNat (𝟙 a) (braiding b c)).symm
    rw [rightTensoring_mapId] at h
    have h' : (α_ (tensorHom (braiding a (tensorObj b c)) (𝟙 d))
          (tensorHom (associator b c a).hom (𝟙 d)) _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (cancelTensorRight (associator b c a).unit.symm d)
            (tensorHom (tensorHom (braiding b c) (𝟙 a)) (𝟙 d) ≫
              tensorHom (associator c b a).hom (𝟙 d)) ≪≫ λ_ _) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (compTensorRight _ _ d ≪≫
          tensorIso (braidingNat (𝟙 a) (braiding b c)).symm (Iso.refl _) ≪≫
          (compTensorRight _ _ d).symm) (tensorHom (associator c b a).hom (𝟙 d)) ≪≫
        α_ _ _ _) ≪≫ whiskerLeftIso _ (compTensorRight _ _ d) =
      whiskerLeftIso _ (comp₃TensorRight _ _ _ d) ≪≫ whiskerRightIso (compTensorRight _ _ d) _ ≪≫
        compTensorRight _ _ d ≪≫ tensorIso (braidMiddle a b c) (Iso.refl _) ≪≫
        (compTensorRight _ _ d).symm := h
    have hu : i.unit.inv = (cancelTensorRight (associator b c a).unit.symm d).hom := by simp [i]
    have hn : (BicatSquare.tensor (braidingNat (𝟙 a) (braiding b c)) (BicatSquare.id (𝟙 d))).inv =
        (compTensorRight _ _ d ≪≫
          tensorIso (braidingNat (𝟙 a) (braiding b c)).symm (Iso.refl _) ≪≫
          (compTensorRight _ _ d).symm).hom := by
      simp
      erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
      simp
    rw [hu, hn]
    convert (congrArg Iso.hom h').symm using 1
    all_goals simp
  · dsimp [j, blockSlide, pairSlide, whiskerLeftIso, whiskerRightIso]
    generalize (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (exchangeSquare b c d).mate).inv = K
    bicategory

/-- The braid relation between exchanges replaces two exchanges by one with their product, slides
it and splits it again. -/
theorem swapHeadBraid_eq :
    (swapHeadBraid a b c d).hom = (α_ _ _ _).inv ≫
      (blockExchange a b c d).hom ▷ swapHead b c (tensorObj a d) ≫ (blockSlide a b c d).hom ≫
        tensorHom (𝟙 a) (swapHead b c d) ◁ (blockExchange a c b d).inv := by
  have hb := BicatSquare.isNatural_changeSides
    ((chartTripleHead a b c d).comp (chartTripleTail b a c d)) (compTensorRight _ _ d) (Iso.refl _)
  have hb' := BicatSquare.isNatural_changeSides
    ((chartTripleHead a c b d).comp (chartTripleTail c a b d)) (compTensorRight _ _ d) (Iso.refl _)
  have k := ((BicatSquare.isNatural_comp_assoc (chartTripleHead a b c d)
      (chartTripleTail b a c d) (chartTripleHead b c a d)).inv_cells.trans
    (((hb.trans (isNatural_blockExchange a b c d)).comp
        (BicatSquare.isNatural_refl (chartTripleHead b c a d))).trans
      ((isNatural_blockSlide a b c d).trans
        ((BicatSquare.isNatural_refl (chartTripleTail a b c d)).comp
          ((BicatSquare.IsNatural.inv_cells (p := tensorIso (hexagonExchange a c b) (Iso.refl _))
            (isNatural_blockExchange a c b d)).trans hb'.inv_cells)))))
  have e := (swapHeadBraid_transport a b c d).right_unique (chartTripleInverse a b c d).counit
    (by
      have hB : braidTriple a b c = (α_ _ _ _).symm ≪≫
          whiskerRightIso (hexagonExchange a b c) _ ≪≫ braidMiddle a b c ≪≫
            whiskerLeftIso _ (hexagonExchange a c b).symm := by
        ext; simp [braidTriple]
      have h := map₂_whisker₃ (SymmetricMonoidalHomomorphism.rightTensoring d)
        (hexagonExchange a b c) (braidMiddle a b c) (hexagonExchange a c b).symm
      rw [← hB] at h
      have h' : (α_ _ _ _).symm ≪≫
          whiskerRightIso (compTensorRight (swapHead a b c) (tensorHom (𝟙 b) (braiding a c)) d ≪≫
            tensorIso (hexagonExchange a b c) (Iso.refl _))
            (tensorHom (swapHead b c a) (𝟙 d)) ≪≫
          (compTensorRight _ _ d ≪≫ tensorIso (braidMiddle a b c) (Iso.refl _) ≪≫
            (compTensorRight _ _ d).symm) ≪≫
          whiskerLeftIso (tensorHom (tensorHom (𝟙 a) (braiding b c)) (𝟙 d))
            (tensorIso (hexagonExchange a c b).symm (Iso.refl _) ≪≫
              (compTensorRight _ _ d).symm) =
          comp₃TensorRight _ _ _ d ≪≫ tensorIso (braidTriple a b c) (Iso.refl _) ≪≫
            (comp₃TensorRight _ _ _ d).symm := h
      convert k using 1
      rw [← h']
      simp)
  rw [e]
  simp

end Canon.SymmetricMonoidalBicategoryData
