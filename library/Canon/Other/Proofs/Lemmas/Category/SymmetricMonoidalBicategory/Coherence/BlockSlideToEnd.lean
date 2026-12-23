import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BlockExchangeToEnd
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidBlocks

/-!
# The slide of an exchange with a pair, pushed to the right end

An exchange with a product followed by a braiding with the rest makes up one braiding, and does
so compatibly with the exchange within the product: each structure cell on the way forms a cube
with the squares of that exchange.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The braiding squares at identities are trivial. -/
theorem isNatural_braidingNat_id (a b : M) :
    BicatSquare.IsNatural (braidingNat (𝟙 a) (𝟙 b)) (BicatSquare.idSides (braiding a b))
      (tensorId a b).hom (tensorId b a).hom := by
  have h := congrArg Iso.hom (isTransformation.braidingNat_id (B := M) a b)
  simp only [BicatSquare.IsNatural]
  simpa using h.symm

/-- The square of a 1-morphism in the second factor past a braiding in the first. -/
abbrev braidingPast (a b : M) {p q : M} (t : p ⟶ q) :
    BicatSquare (tensorHom (𝟙 (tensorObj a b)) t) (tensorHom (𝟙 (tensorObj b a)) t)
      (tensorHom (braiding a b) (𝟙 p)) (tensorHom (braiding a b) (𝟙 q)) :=
  BicatSquare.tensor (BicatSquare.id (braiding a b)) (BicatSquare.idSides t)

variable (x a b z : M)

/-- Exchanges within the product commute with a 1-morphism behind it. -/
theorem isCompatible_exchangeSquare_past {p q : M} (t : p ⟶ q) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (exchangeSquare a b p) (Iso.symm (swapHeadNat (𝟙 a) (𝟙 b) t) :
        BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 b) t)) (tensorHom (𝟙 b) (tensorHom (𝟙 a) t))
          (swapHead a b p) (swapHead a b q)))
      (BicatSquare.paste (braidingPast a b t) (exchangeSquare a b q))
      (associatorNatThird a b t).symm (associatorNatThird b a t).symm := by
  have k := (isCompatible_exchangeSquare (𝟙 a) (𝟙 b) t).rotate.isCompatible_paste
    (T := (BicatSquare.tensor (braidingNat (𝟙 a) (𝟙 b)) (BicatSquare.id t)).symm)
    (T' := (swapHeadNat (𝟙 a) (𝟙 b) t).symm)
  have h₁ : BicatSquare.IsCompatible
      (Iso.symm (braidingNat (𝟙 a) (𝟙 b)) : BicatSquare (tensorHom (𝟙 a) (𝟙 b))
        (tensorHom (𝟙 b) (𝟙 a)) (braiding a b) (braiding a b))
      (BicatSquare.id (braiding a b)) (tensorId a b) (tensorId b a) :=
    BicatSquare.isNatural_symm_iff.1 (isNatural_braidingNat_id a b)
  have h₂ := h₁.tensor (BicatSquare.isCompatible_refl (BicatSquare.idSides t))
  have e : (BicatSquare.tensor (braidingNat (𝟙 a) (𝟙 b)) (BicatSquare.id t)).symm =
      BicatSquare.tensor (Iso.symm (braidingNat (𝟙 a) (𝟙 b)) : BicatSquare (tensorHom (𝟙 a) (𝟙 b))
        (tensorHom (𝟙 b) (𝟙 a)) (braiding a b) (braiding a b)) (BicatSquare.idSides t) :=
    BicatSquare.tensor_symm _ _
  rw [e] at k
  convert k.symm.trans (h₂.pasteRight (exchangeSquare a b q)) using 1 <;> rfl

/-- Pushing the product past the rest commutes with an exchange within it. -/
theorem isCompatible_hexagonExchange :
    BicatSquare.IsCompatible
      (BicatSquare.paste (slideNat x a b z) (braidingPast a b (braiding x z)))
      (BicatSquare.paste (braidingNat (𝟙 x) (tensorHom (braiding a b) (𝟙 z)))
        (associatorNatFirst (braiding a b) z x))
      (hexagonExchange x (tensorObj a b) z) (hexagonExchange x (tensorObj b a) z) := by
  let r := tensorIso (Iso.refl (braiding a b)) (tensorId x z)
  let r' := tensorIso (Iso.refl (braiding a b)) (tensorId z x)
  have k := (hexagonExchange_natural (𝟙 x) (braiding a b) (𝟙 z)).changeSides (Iso.refl _) r'
  rw [← BicatSquare.paste_changeSides (Iso.refl _) r r',
    ← BicatSquare.paste_changeSides (Iso.refl _) (Iso.refl _) r', BicatSquare.changeSides_refl]
    at k
  have e : BicatSquare.changeSides r r'
      (BicatSquare.tensor (BicatSquare.id (braiding a b)) (braidingNat (𝟙 x) (𝟙 z))) =
      braidingPast a b (braiding x z) := by
    have h : BicatSquare.IsNatural
        (BicatSquare.tensor (BicatSquare.id (braiding a b)) (braidingNat (𝟙 x) (𝟙 z)))
        (braidingPast a b (braiding x z)) r.hom r'.hom :=
      (BicatSquare.isNatural_id (𝟙 (braiding a b))).tensor (isNatural_braidingNat_id x z)
    ext
    simp only [BicatSquare.IsNatural] at h
    change r.inv ▷ _ ≫
      (BicatSquare.tensor (BicatSquare.id (braiding a b)) (braidingNat (𝟙 x) (𝟙 z))).hom ≫ _ = _
    erw [← h]
    exact inv_hom_whiskerRight_assoc r _ _
  rw [e] at k
  convert k using 1
  all_goals first
    | rfl
    | (ext; simp [r'])

/-- The pentagonator commutes with an exchange of its first two factors. -/
theorem isCompatible_pentagonator_exchange :
    BicatSquare.IsCompatible
      (BicatSquare.paste (u := (associator (tensorObj a b) z x).hom)
        (v := (associator (tensorObj b a) z x).hom) (associatorNatFirst (braiding a b) z x)
        (exchangeSquare a b (tensorObj z x)))
      (BicatSquare.paste (BicatSquare.tensor (exchangeSquare a b z) (BicatSquare.id (𝟙 x)))
        (chartTripleHead a b z x))
      (pentagonator a b z x).symm (pentagonator b a z x).symm := by
  let π : BicatSquare (associator (tensorObj a b) z x).hom (chartTriple a b z x)
      (tensorHom (associator a b z).hom (𝟙 x)) (associator a b (tensorObj z x)).hom :=
    pentagonator a b z x
  let π' : BicatSquare (associator (tensorObj b a) z x).hom (chartTriple b a z x)
      (tensorHom (associator b a z).hom (𝟙 x)) (associator b a (tensorObj z x)).hom :=
    pentagonator b a z x
  let i := (WeakInverse.ofEquivalence (associator a b z)).tensorRight x
  let j := WeakInverse.ofEquivalence (associator a b (tensorObj z x))
  let F : BicatSquare (associator (tensorObj a b) z x).hom (associator (tensorObj b a) z x).hom
      _ _ := associatorNatFirst (braiding a b) z x
  let R := BicatSquare.comp F π'
  have hz : IsZigzag i.unit.symm i.counit := by
    convert isZigzag_cancelTensorRight (isZigzag_equivalence (associator a b z)) x using 1
    ext; simp [i]
  have k := (BicatSquare.isNatural_comp_assoc π (BicatSquare.invert π i j) R).inv_cells.trans
    (((BicatSquare.isNatural_comp_invert π i j hz).comp (BicatSquare.isNatural_refl R)).trans
      (BicatSquare.isNatural_idSides_comp R))
  have k' : BicatSquare.IsNatural (BicatSquare.comp π (chartTripleHead a b z x)) R
      (BicatSquare.tensor (exchangeSquare a b z) (BicatSquare.id (𝟙 x))).inv
      (exchangeSquare a b (tensorObj z x)).inv := by
    rw [← BicatSquare.changeSides_refl R, chartTripleHead, BicatSquare.comp_changeSides_right]
    refine k.changeSides ?_ ?_
    · have h := map₂_cancel (SymmetricMonoidalHomomorphism.rightTensoring x)
        (r := (associator a b z).hom) (r' := (associator a b z).inv)
        (w := tensorHom (braiding a b) (𝟙 z)) (s := (associator b a z).hom)
        (associator a b z).unit.symm
      rw [rightTensoring_mapId] at h
      have h' : (α_ _ _ _).symm ≪≫
          whiskerRightIso (cancelTensorRight (associator a b z).unit.symm x)
            (tensorHom (tensorHom (braiding a b) (𝟙 z)) (𝟙 x) ≫
              tensorHom (associator b a z).hom (𝟙 x)) ≪≫ λ_ _ =
          whiskerLeftIso _ (comp₃TensorRight _ _ _ x) ≪≫ compTensorRight _ _ x ≪≫
            tensorIso ((α_ _ _ _).symm ≪≫ whiskerRightIso (associator a b z).unit.symm
              (tensorHom (braiding a b) (𝟙 z) ≫ (associator b a z).hom) ≪≫ λ_ _) (Iso.refl _) ≪≫
            (compTensorRight _ _ x).symm := h
      have hu : i.unit.inv = (cancelTensorRight (associator a b z).unit.symm x).hom := by
        simp [i]
      have ht : (BicatSquare.tensor (exchangeSquare a b z) (BicatSquare.id (𝟙 x))).inv =
          (compTensorRight _ _ x ≪≫ tensorIso ((α_ _ _ _).symm ≪≫
              whiskerRightIso (associator a b z).unit.symm
                (tensorHom (braiding a b) (𝟙 z) ≫ (associator b a z).hom) ≪≫ λ_ _) (Iso.refl _) ≪≫
            (compTensorRight _ _ x).symm).hom := by
        simp
        erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
        simp
      rw [hu, ht]
      convert (congrArg Iso.hom h').symm using 1
      all_goals simp
    · simp [j, exchangeSquare]
  have k'' := BicatSquare.IsNatural.rotate
    (p := (BicatSquare.tensor (exchangeSquare a b z) (BicatSquare.id (𝟙 x))).symm)
    (q := (exchangeSquare a b (tensorObj z x)).symm) k'
  rw [← BicatSquare.paste_symm, ← BicatSquare.paste_symm] at k''
  exact BicatSquare.isNatural_symm_iff.1 k''

/-- The cell pushing an exchange with a pair to the right end commutes with the exchange within
the pair. -/
theorem isCompatible_blockExchangeHex :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 x)) (exchangeSquare a b z).mate)
          (BicatSquare.paste (slideNat x a b z) (exchangeSquare a b (tensorObj x z))))
        (Iso.symm (swapHeadNat (𝟙 a) (𝟙 b) (braiding x z)) :
          BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 b) (braiding x z)))
            (tensorHom (𝟙 b) (tensorHom (𝟙 a) (braiding x z))) _ _))
      (BicatSquare.paste (braidingNat (𝟙 x) (swapHead a b z)) (chartTripleHead a b z x))
      (blockExchangeHex x a b z) (blockExchangeHex x b a z) := by
  let K := BicatSquare.tensor (BicatSquare.id (𝟙 x)) (exchangeSquare a b z).mate
  let K' := BicatSquare.tensor (BicatSquare.id (𝟙 x)) (exchangeSquare a b z)
  let N := slideNat x a b z
  let E := exchangeSquare a b (tensorObj x z)
  let E' : BicatSquare (associator a b (tensorObj z x)).hom (associator b a (tensorObj z x)).hom
      _ _ := exchangeSquare a b (tensorObj z x)
  let T : BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 b) (braiding x z)))
      (tensorHom (𝟙 b) (tensorHom (𝟙 a) (braiding x z))) _ _ :=
    (swapHeadNat (𝟙 a) (𝟙 b) (braiding x z)).symm
  let S := braidingPast a b (braiding x z)
  let β := braidingNat (𝟙 x) (tensorHom (braiding a b) (𝟙 z))
  let A : BicatSquare (associator (tensorObj a b) z x).hom (associator (tensorObj b a) z x).hom
      _ _ := associatorNatFirst (braiding a b) z x
  let L := BicatSquare.tensor (exchangeSquare a b z) (BicatSquare.id (𝟙 x))
  let β' := braidingNat (𝟙 x) (swapHead a b z)
  let H := chartTripleHead a b z x
  have c₄ : BicatSquare.IsCompatible (BicatSquare.paste β L) (BicatSquare.paste K' β')
      (braidingNat (𝟙 x) (associator a b z).hom).symm
      (braidingNat (𝟙 x) (associator b a z).hom).symm :=
    (isCompatible_braidingNat_squares (BicatSquare.id (𝟙 x)) (exchangeSquare a b z)).symm
  have c₅ := (isCompatible_compTensorLeft (𝟙 x) (exchangeSquare a b z).mate
      (exchangeSquare a b z)).trans
    (((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 x))).tensor
        (BicatSquare.isCompatible_mate_paste (exchangeSquare a b z))).trans
      (BicatSquare.isCompatible_tensor_id (𝟙 x) (swapHead a b z)))
  have k := ((BicatSquare.isCompatible_paste_assoc K N E).symm.pasteRight T).trans
    ((BicatSquare.isCompatible_paste_assoc (BicatSquare.paste K N) E T).trans
    (((isCompatible_exchangeSquare_past a b (braiding x z)).pasteLeft
        (BicatSquare.paste K N)).trans
    ((BicatSquare.isCompatible_paste_assoc K N (BicatSquare.paste S E')).trans
    (((BicatSquare.isCompatible_paste_assoc N S E').symm.pasteLeft K).trans
    ((((isCompatible_hexagonExchange x a b z).pasteRight E').pasteLeft K).trans
    (((BicatSquare.isCompatible_paste_assoc β A E').pasteLeft K).trans
    ((((isCompatible_pentagonator_exchange x a b z).pasteLeft β).pasteLeft K).trans
    (((BicatSquare.isCompatible_paste_assoc β L H).symm.pasteLeft K).trans
    (((c₄.pasteRight H).pasteLeft K).trans
    (((BicatSquare.isCompatible_paste_assoc K' β' H).pasteLeft K).trans
    ((BicatSquare.isCompatible_paste_assoc K K' (BicatSquare.paste β' H)).symm.trans
    ((c₅.pasteRight (BicatSquare.paste β' H)).trans
      (BicatSquare.isCompatible_id_paste _)))))))))))))
  convert k using 1
  all_goals first
    | rfl
    | (ext; simp [blockExchangeHex, bicategoricalIsoComp, BicategoricalCoherence.iso])

end Canon.SymmetricMonoidalBicategoryData
