import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Solve
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Assembly
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairPush
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairSquare

/-!
# Two exchanges with a pair, pushed to the right end

The squares from which the exchange of two factors commuting with their exchanges with a pair is
pasted are pushed to the right end, where they become braidings at squares of bracketings.

## Main definitions

* `pairFirst`, `pairSecond`: the pair exchanged with both factors, in either order.
* `pairExchangeHead`, `pairExchangeTail`: the two factors of the pair past the exchange.

## Main results

* `isCompatible_pairFirst_hex`, `isCompatible_pairSecond_hex`,
  `isCompatible_pairExchangeHead_hex`, `isCompatible_pairExchangeTail_hex`: their pushed forms.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- Two 1-morphisms behind an exchange, as one. -/
abbrev exchangeRegroup (x p : M) {A B C : M} (u : tensorObj x A ⟶ B) (t : B ⟶ C) :
    (swapHead x p A ≫ tensorHom (𝟙 p) u) ≫ tensorHom (𝟙 p) t ≅
      swapHead x p A ≫ tensorHom (𝟙 p) (u ≫ t) :=
  α_ _ _ _ ≪≫ whiskerLeftIso (swapHead x p A) (compTensorLeft p u t)

/-- The associator square in the third variable is natural. -/
theorem isCompatible_associatorNatThird_symm (a b : M) {c c' : M} {h h₁ : c ⟶ c'} (e : h ≅ h₁) :
    BicatSquare.IsCompatible (u := tensorHom (𝟙 (tensorObj a b)) h)
      (v := tensorHom (𝟙 a) (tensorHom (𝟙 b) h))
      (associatorNatThird a b h).symm (associatorNatThird a b h₁).symm
      (tensorIso (Iso.refl _) e)
      (tensorIso (Iso.refl _) (tensorIso (Iso.refl _) e)) := by
  have k : BicatSquare.IsNatural (associatorNat (𝟙 a) (𝟙 b) h) (associatorNat (𝟙 a) (𝟙 b) h₁) _ _ :=
    isTransformation.associatorNat_natural (𝟙 (𝟙 a)) (𝟙 (𝟙 b)) e.hom
  refine BicatSquare.IsNatural.isCompatible_symm ?_
  have t := fun k : c ⟶ c' => BicatSquare.isNatural_changeSides (associatorNat (𝟙 a) (𝟙 b) k)
    (tensorIso (tensorId a b) (Iso.refl k)) (Iso.refl _)
  convert ((t h).inv_cells.trans k).trans (t h₁) using 1
  · ext; simp
  · ext; simp
  · simp
    erw [HomFunctor.tensorHom₂_id, ← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp
  · simp

/-- Transposed associator squares in the third variable paste along composites. -/
theorem isCompatible_associatorNatThird_paste (a b : M) {p q r : M} (h : p ⟶ q) (h' : q ⟶ r) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (u := tensorHom (𝟙 (tensorObj a b)) h)
        (v := tensorHom (𝟙 a) (tensorHom (𝟙 b) h))
        (associatorNatThird a b h).symm (associatorNatThird a b h').symm)
      (associatorNatThird a b (h ≫ h')).symm
      (compTensorLeft (tensorObj a b) h h') (compTensorLeftTwice a b h h') := by
  have t := fun {c c' : M} (k : c ⟶ c') => BicatSquare.isNatural_changeSides
    (associatorNat (𝟙 a) (𝟙 b) k) (tensorIso (tensorId a b) (Iso.refl k)) (Iso.refl _)
  have h₁ := ((t h).inv_cells.comp (t h').inv_cells).trans (BicatSquare.isNatural_changeSides
    ((associatorNat (𝟙 a) (𝟙 b) h).comp (associatorNat (𝟙 a) (𝟙 b) h'))
    (tensorComp (tensorHom (𝟙 a) (𝟙 b)) h (tensorHom (𝟙 a) (𝟙 b)) h' ≪≫
      tensorIso (tensorComp (𝟙 a) (𝟙 b) (𝟙 a) (𝟙 b)) (Iso.refl _))
    (tensorComp (𝟙 a) (tensorHom (𝟙 b) h) (𝟙 a) (tensorHom (𝟙 b) h') ≪≫
      tensorIso (Iso.refl _) (tensorComp (𝟙 b) h (𝟙 b) h')))
  rw [← isTransformation.associatorNat_comp'] at h₁
  have h₂ : BicatSquare.IsNatural (associatorNat (𝟙 a ≫ 𝟙 a) (𝟙 b ≫ 𝟙 b) (h ≫ h')) _ _ _ :=
    isTransformation.associatorNat_natural (λ_ (𝟙 a)).hom (λ_ (𝟙 b)).hom (𝟙 (h ≫ h'))
  have k := (h₁.trans h₂).trans (t (h ≫ h'))
  have k' : BicatSquare.IsNatural
      (BicatSquare.comp (associatorNatThird a b h) (associatorNatThird a b h'))
      (associatorNatThird a b (h ≫ h')) (compTensorLeft (tensorObj a b) h h').hom
      (compTensorLeftTwice a b h h').hom := by
    convert k using 1
    · congr 1 <;> (ext; simp)
    · ext; simp
    · have hn := HomFunctor.tensorComp_natural (tensorId a b).inv (𝟙 h) (tensorId a b).inv (𝟙 h')
      simp
      erw [reassoc_of% hn]
      have hρ : tensorHom₂ (ρ_ (𝟙 a)).hom (ρ_ (𝟙 b)).hom =
          (tensorComp (𝟙 a) (𝟙 b) (𝟙 a) (𝟙 b)).inv ≫
            tensorHom (𝟙 a) (𝟙 b) ◁ (tensorId a b).hom ≫ (ρ_ _).hom :=
        tensor.map₂_right_unitor (𝟙 a ×ₘ 𝟙 b : (a, b) ⟶ (a, b))
      erw [← tensor.map₂_comp, ← tensor.map₂_comp, ← tensor.map₂_comp, hρ]
      simp
    · simp
      erw [← tensor.map₂_comp, ← tensor.map₂_comp]
      simp
  have k'' := k'.isCompatible_symm (p := compTensorLeft (tensorObj a b) h h')
    (q := compTensorLeftTwice a b h h')
  rw [BicatSquare.comp_symm] at k''
  exact k''

/-- Two forms of a composite behind two factors. -/
theorem compTensorLeftTwice_tensorIso (a b : M) {p q q' r : M} {t₁ : p ⟶ q} {t₂ : q ⟶ r}
    {s₁ : p ⟶ q'} {s₂ : q' ⟶ r} (e : t₁ ≫ t₂ ≅ s₁ ≫ s₂) :
    compTensorLeftTwice a b t₁ t₂ ≪≫ tensorIso (Iso.refl _) (tensorIso (Iso.refl _) e) ≪≫
        (compTensorLeftTwice a b s₁ s₂).symm =
      compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl (𝟙 a)) (compTensorLeft b t₁ t₂ ≪≫
        tensorIso (Iso.refl _) e ≪≫ (compTensorLeft b s₁ s₂).symm) ≪≫
        (compTensorLeft a _ _).symm := by
  let L := fun {p q : M} {f g h : p ⟶ q} (i : f ≅ g) (j : g ≅ h) =>
    show tensorIso (Iso.refl (𝟙 a)) (i ≪≫ j) =
        tensorIso (Iso.refl (𝟙 a)) i ≪≫ tensorIso (Iso.refl (𝟙 a)) j by
      ext; simp; erw [← tensor.map₂_comp]; simp
  simp only [compTensorLeftTwice, L, Iso.trans_assoc, Iso.trans_symm]
  congr 3

/-- Three exchanges pushed to the right end are the first two pushed, followed by the last. -/
theorem tripleExchangeHex_lower (x p q r z : M) :
    tripleExchangeHex x p q r z =
      (whiskerRightIso (exchangeRegroup x p (swapHead x q (tensorObj r z))
          (tensorHom (𝟙 q) (swapHead x r z))) _).symm ≪≫
        lowerToEnd (compTensorLeft p _ _ ≪≫ tensorIso (Iso.refl (𝟙 p))
            (compTensorLeft q (swapHead x r z) (tensorHom (𝟙 r) (braiding x z)) ≪≫
              tensorIso (Iso.refl (𝟙 q)) (hexagonExchange x r z) ≪≫
              (compTensorLeft q _ _).symm) ≪≫ (compTensorLeft p _ _).symm)
          (twiceExchangeHex x p q (tensorObj r z)) ≪≫
        whiskerLeftIso _ (furtherChartIso p q r z x) := by
  have h := stackToEnd_lower x p (compTensorLeft q (swapHead x r z) _ ≪≫
    tensorIso (Iso.refl (𝟙 q)) (hexagonExchange x r z) ≪≫ (compTensorLeft q _ _).symm)
    (hexagonExchange x q (tensorObj r z))
  rw [← twiceExchangeHex_eq] at h
  rw [show tripleExchangeHex x p q r z = stackToEnd x p (stackToEnd x q (hexagonExchange x r z))
    by rw [← twiceExchangeHex_eq]]
  exact (Iso.symm_self_id_assoc _ _).symm.trans (congrArg (_ ≪≫ ·) h)

/-- The exchange with a pair behind a further factor exchanged first. -/
abbrev pairFirst (x y a b z : M) :
    BicatSquare (swapPair x y (tensorObj a b) z)
      (swapHead x y (tensorObj a (tensorObj b z)) ≫ tensorHom (𝟙 y) (swapPair x a b z))
      (tensorHom (𝟙 x) (tensorHom (𝟙 y) (associator a b z).hom))
      (tensorHom (𝟙 y) (associator a b (tensorObj x z)).hom) :=
  BicatSquare.paste (swapHeadNat (𝟙 x) (𝟙 y) (associator a b z).hom)
    (BicatSquare.tensor (BicatSquare.id (𝟙 y)) (swapPairForward x a b z))

/-- The exchange with a pair followed by a further exchange behind it. -/
abbrev pairSecond (x y a b z : M) :
    BicatSquare (swapPair x (tensorObj a b) y z)
      (swapHead x a (tensorObj b (tensorObj y z)) ≫ tensorHom (𝟙 a) (swapPair x b y z))
      (tensorHom (𝟙 x) (associator a b (tensorObj y z)).hom)
      (associator a b (tensorObj y (tensorObj x z))).hom :=
  BicatSquare.changeEnds (Iso.refl _) (exchangeRegroup x a _ _)
    (BicatSquare.paste (swapPairForward x a b (tensorObj y z))
      (Iso.symm (associatorNatThird a b (swapHead x y z)) :
        BicatSquare (tensorHom (𝟙 (tensorObj a b)) (swapHead x y z))
          (tensorHom (𝟙 a) (tensorHom (𝟙 b) (swapHead x y z))) _ _))

/-- The exchange of a second factor with the first of a pair, past a first factor. -/
abbrev pairExchangeHead (x y a b z : M) :
    BicatSquare (swapHead x y (tensorObj a (tensorObj b z)) ≫ tensorHom (𝟙 y) (swapPair x a b z))
      (swapHead x a (tensorObj y (tensorObj b z)) ≫ tensorHom (𝟙 a) (swapPair x y b z))
      (tensorHom (𝟙 x) (swapHead y a (tensorObj b z)))
      (swapHead y a (tensorObj b (tensorObj x z))) :=
  BicatSquare.changeEnds (exchangeRegroup x y _ _) (exchangeRegroup x a _ _)
    (BicatSquare.paste (braidFace x y a (tensorObj b z))
      (Iso.symm (swapHeadNat (𝟙 y) (𝟙 a) (swapHead x b z)) :
        BicatSquare (tensorHom (𝟙 y) (tensorHom (𝟙 a) (swapHead x b z)))
          (tensorHom (𝟙 a) (tensorHom (𝟙 y) (swapHead x b z))) _ _))

/-- The exchange of a second factor with the last of a pair, past a first factor. -/
abbrev pairExchangeTail (x y a b z : M) :
    BicatSquare (swapHead x a (tensorObj y (tensorObj b z)) ≫ tensorHom (𝟙 a) (swapPair x y b z))
      (swapHead x a (tensorObj b (tensorObj y z)) ≫ tensorHom (𝟙 a) (swapPair x b y z))
      (tensorHom (𝟙 x) (tensorHom (𝟙 a) (swapHead y b z)))
      (tensorHom (𝟙 a) (swapHead y b (tensorObj x z))) :=
  BicatSquare.paste (swapHeadNat (𝟙 x) (𝟙 a) (swapHead y b z))
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (braidFace x y b z))

/-- The exchange with a pair behind a first exchange, pushed to the right end. -/
theorem isCompatible_pairFirst_hex (x y a b z : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (pairFirst x y a b z)
        (BicatSquare.tensor (u := 𝟙 y) (v := 𝟙 y) (f := 𝟙 y) (g := 𝟙 y)
          (u' := tensorHom (𝟙 (tensorObj a b)) (braiding x z))
          (v' := tensorHom (𝟙 a) (tensorHom (𝟙 b) (braiding x z)))
          (f' := (associator a b (tensorObj x z)).hom) (g' := (associator a b (tensorObj z x)).hom)
          (BicatSquare.id (𝟙 y)) (associatorNatThird a b (braiding x z)).symm))
      (BicatSquare.paste (braidingNat (𝟙 x) (tensorHom (𝟙 y) (associator a b z).hom))
        (furtherFaceTail y a b z x).symm)
      (twiceExchangeHex x y (tensorObj a b) z) (tripleExchangeHex x y a b z) := by
  rw [twiceExchangeHex_eq]
  have k := isCompatible_stack x y (isCompatible_swapPairForward_hex x a b z)
  convert k using 1
  congr 1
  ext; simp [unitors_equal]

/-- A change of the ends, followed by a square, changes the ends of the pasting. -/
theorem isCompatible_changeEnds_paste {B : Type u} [Bicategory.{w, v} B] {a a' b b' c c' : B}
    {u u₁ : a ⟶ b} {v v₁ : a' ⟶ b'} {u' : b ⟶ c} {v' : b' ⟶ c'} {f : a ⟶ a'} {g : b ⟶ b'}
    {h : c ⟶ c'} (P : u ≅ u₁) (Q : v ≅ v₁) (s : BicatSquare u v f g)
    (t : BicatSquare u' v' g h) :
    BicatSquare.IsCompatible (BicatSquare.paste (BicatSquare.changeEnds P Q s) t)
      (BicatSquare.paste s t) (whiskerRightIso P u').symm (whiskerRightIso Q v').symm :=
  ((BicatSquare.isCompatible_changeEnds P Q s).symm).pasteRight t

/-- The exchange with a pair before a further exchange, pushed to the right end. -/
theorem isCompatible_pairSecond_hex (x y a b z : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (pairSecond x y a b z)
        (Iso.symm (associatorNatThird a b (tensorHom (𝟙 y) (braiding x z))) :
          BicatSquare (tensorHom (𝟙 (tensorObj a b)) (tensorHom (𝟙 y) (braiding x z)))
            (tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom (𝟙 y) (braiding x z)))) _ _))
      (BicatSquare.paste (braidingNat (𝟙 x) (associator a b (tensorObj y z)).hom)
        (furtherFacePair a b y z x).symm)
      (twiceExchangeHex x (tensorObj a b) y z) (tripleExchangeHex x a b y z) := by
  have hT := (isCompatible_associatorNatThird_paste a b (swapHead x y z)
      (tensorHom (𝟙 y) (braiding x z))).trans
    ((isCompatible_associatorNatThird_symm a b (hexagonExchange x y z)).trans
      (isCompatible_associatorNatThird_paste a b (braiding x (tensorObj y z))
        (associator y z x).hom).symm)
  rw [compTensorLeftTwice_tensorIso] at hT
  have k := isCompatible_lower hT (isCompatible_swapPairForward_hex x a b (tensorObj y z))
  have hC := (BicatSquare.isCompatible_changeEnds (Iso.refl _) (furtherChartIso a b y z x)
    (BicatSquare.paste
      (pentagonator a b (tensorObj y z) x : BicatSquare (associator (tensorObj a b) (tensorObj y z)
        x).hom (chartTriple a b (tensorObj y z) x) _ _)
      (Iso.symm (associatorNatThird a b (associator y z x).hom) :
        BicatSquare (tensorHom (𝟙 (tensorObj a b)) (associator y z x).hom)
          (tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator y z x).hom)) _ _))).pasteLeft
      (braidingNat (𝟙 x) (associator a b (tensorObj y z)).hom)
  have k' := (isCompatible_changeEnds_paste (Iso.refl _) (exchangeRegroup x a _ _)
    _ _).trans (k.trans hC)
  convert k' using 1
  · congr 1
    ext; simp
  · rw [twiceExchangeHex_eq]
    ext
    simp [stackToEnd, lowerToEnd]
  · rw [tripleExchangeHex_lower]

/-- The exchange with the first of the pair past a first factor, pushed to the right end. -/
theorem isCompatible_pairExchangeHead_hex (x y a b z : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (pairExchangeHead x y a b z)
        (Iso.symm (swapHeadNat (𝟙 y) (𝟙 a) (tensorHom (𝟙 b) (braiding x z))) :
          BicatSquare (tensorHom (𝟙 y) (tensorHom (𝟙 a) (tensorHom (𝟙 b) (braiding x z))))
            (tensorHom (𝟙 a) (tensorHom (𝟙 y) (tensorHom (𝟙 b) (braiding x z)))) _ _))
      (BicatSquare.paste (braidingNat (𝟙 x) (swapHead y a (tensorObj b z)))
        (furtherHead y a b z x).symm)
      (tripleExchangeHex x y a b z) (tripleExchangeHex x a y b z) := by
  have hn : BicatSquare.IsCompatible _ _
      (tensorIso (Iso.refl (𝟙 y)) (tensorIso (Iso.refl (𝟙 a)) (hexagonExchange x b z)))
      (tensorIso (Iso.refl (𝟙 a)) (tensorIso (Iso.refl (𝟙 y)) (hexagonExchange x b z))) :=
    BicatSquare.IsNatural.isCompatible_symm
      (swapHeadNat_natural (𝟙 (𝟙 y)) (𝟙 (𝟙 a)) (hexagonExchange x b z).hom)
  have hT := (swapHeadNat_symm_paste y a (swapHead x b z) (tensorHom (𝟙 b) (braiding x z))).trans
    (hn.trans (swapHeadNat_symm_paste y a (braiding x (tensorObj b z))
      (associator b z x).hom).symm)
  rw [compTensorLeftTwice_tensorIso, compTensorLeftTwice_tensorIso] at hT
  have k := isCompatible_lower hT (isCompatible_braidFace_hex x y a (tensorObj b z))
  have hC := (BicatSquare.isCompatible_changeEnds (furtherChartIso y a b z x)
    (furtherChartIso a y b z x) (BicatSquare.paste (chartTripleHead y a (tensorObj b z) x)
      (Iso.symm (swapHeadNat (𝟙 y) (𝟙 a) (associator b z x).hom) :
        BicatSquare (tensorHom (𝟙 y) (tensorHom (𝟙 a) (associator b z x).hom))
          (tensorHom (𝟙 a) (tensorHom (𝟙 y) (associator b z x).hom)) _ _))).pasteLeft
      (braidingNat (𝟙 x) (swapHead y a (tensorObj b z)))
  have k' := (isCompatible_changeEnds_paste (exchangeRegroup x y _ _) (exchangeRegroup x a _ _)
    _ _).trans (k.trans hC)
  rw [tripleExchangeHex_lower, tripleExchangeHex_lower]
  convert k' using 1
  congr 1
  ext; simp

/-- The exchange with the last of the pair past a first factor, pushed to the right end. -/
theorem isCompatible_pairExchangeTail_hex (x y a b z : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (pairExchangeTail x y a b z)
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          (Iso.symm (swapHeadNat (𝟙 y) (𝟙 b) (braiding x z)) :
            BicatSquare (tensorHom (𝟙 y) (tensorHom (𝟙 b) (braiding x z)))
              (tensorHom (𝟙 b) (tensorHom (𝟙 y) (braiding x z))) _ _)))
      (BicatSquare.paste (braidingNat (𝟙 x) (tensorHom (𝟙 a) (swapHead y b z)))
        (furtherTail a y b z x).symm)
      (tripleExchangeHex x a y b z) (tripleExchangeHex x a b y z) := by
  have k := isCompatible_stack x a (isCompatible_braidFace_hex x y b z)
  convert k using 1
  congr 1
  ext; simp [unitors_equal]

end Canon.SymmetricMonoidalBicategoryData
