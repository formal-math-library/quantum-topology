import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowSlide
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Cancel
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeCubes

/-!
# Naturality of the cells at the unit object

The cells derived from the unit 2-cells which compare the braiding with the unit, and the unitors
tensored with an object, are natural.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory HomFunctor BicatSquare

universe w v u

section

variable {B : Type u} [Bicategory.{w, v} B] {a a' b b' : B}

/-- A 2-cell cancelled against an equivalence is natural. -/
theorem isCompatible_cancelEquivalence {c c' : B} {f g : a ⟶ b} {f' g' : a' ⟶ b'} {e : b ≌ c}
    {e' : b' ≌ c'} {h : a ⟶ a'} {k : b ⟶ b'} {l : c ⟶ c'} {s : BicatSquare f f' h k}
    {t : BicatSquare g g' h k} (E : BicatSquare e.hom e'.hom k l) {p : f ≫ e.hom ≅ g ≫ e.hom}
    {p' : f' ≫ e'.hom ≅ g' ≫ e'.hom}
    (hp : IsCompatible (BicatSquare.paste s E) (BicatSquare.paste t E) p p') :
    IsCompatible s t (cancelEquivalence e p) (cancelEquivalence e' p') :=
  ((isCompatible_paste_id s).symm.trans
    (((isCompatible_paste_mate E).symm.pasteLeft s).trans
      ((isCompatible_paste_assoc s E E.mate).symm.trans ((hp.pasteRight E.mate).trans
        ((isCompatible_paste_assoc t E E.mate).trans
          (((isCompatible_paste_mate E).pasteLeft t).trans (isCompatible_paste_id t)))))) :)

/-- An induced 2-cell between inverses is natural. -/
theorem isCompatible_isoInv {f g : a ⟶ b} {f' g' : b ⟶ a} {F G : a' ⟶ b'} {F' G' : b' ⟶ a'}
    {h : a ⟶ a'} {k : b ⟶ b'} {s : BicatSquare f F h k} {t : BicatSquare g G h k}
    {s' : BicatSquare f' F' k h} {t' : BicatSquare g' G' k h} {i : WeakInverse f f'}
    {I : WeakInverse F F'} {j : WeakInverse g g'} {J : WeakInverse G G'} {p : f ≅ g} {P : F ≅ G}
    (hp : IsCompatible s t p P)
    (hi : IsCompatible (BicatSquare.paste s' s) (BicatSquare.id k) i.counit I.counit)
    (hj : IsCompatible (BicatSquare.id h) (BicatSquare.paste t t') j.unit J.unit) :
    IsCompatible s' t' (WeakInverse.isoInv i j p) (WeakInverse.isoInv I J P) :=
  ((isCompatible_paste_id s').symm.trans (((hj.trans (hp.symm.pasteRight t')).pasteLeft s').trans
    ((isCompatible_paste_assoc s' s t').symm.trans ((hi.pasteRight t').trans
      (isCompatible_id_paste t')))) :)

/-- The unit of a composite of inverses is natural. -/
theorem isCompatible_comp_unit {c c' : B} {f : a ⟶ b} {f' : b ⟶ a} {g : b ⟶ c} {g' : c ⟶ b}
    {F : a' ⟶ b'} {F' : b' ⟶ a'} {G : b' ⟶ c'} {G' : c' ⟶ b'} {h : a ⟶ a'} {k : b ⟶ b'}
    {l : c ⟶ c'} {s : BicatSquare f F h k} {s' : BicatSquare f' F' k h} {t : BicatSquare g G k l}
    {t' : BicatSquare g' G' l k} {i : WeakInverse f f'} {I : WeakInverse F F'}
    {j : WeakInverse g g'} {J : WeakInverse G G'}
    (hi : IsCompatible (BicatSquare.id h) (BicatSquare.paste s s') i.unit I.unit)
    (hj : IsCompatible (BicatSquare.id k) (BicatSquare.paste t t') j.unit J.unit) :
    IsCompatible (BicatSquare.id h)
      (BicatSquare.paste (BicatSquare.paste s t) (BicatSquare.paste t' s')) (i.comp j).unit
      (I.comp J).unit :=
  (hi.trans ((((isCompatible_id_paste s').symm.trans ((hj.pasteRight s').trans
    (isCompatible_paste_assoc t t' s'))).pasteLeft s).trans
      (isCompatible_paste_assoc s t (BicatSquare.paste t' s')).symm) :)

end

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {a a' b b' c c' d d' : M}

/-- The left unitor squares commute with squares. -/
theorem isCompatible_leftUnitorNat_squares {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (s : BicatSquare u v f g) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 (unit : M))) s) (leftUnitorNat g))
      (BicatSquare.paste (leftUnitorNat f) s) (leftUnitorNat u) (leftUnitorNat v) := by
  apply IsNatural.isCompatible_paste
  have h : IsNatural (leftUnitorNat (f ≫ v)) (leftUnitorNat (u ≫ g))
      (tensorHom₂ (𝟙 (𝟙 unit)) s.hom) s.hom :=
    isTransformation.leftUnitorNat_natural s.hom
  rw [isTransformation.leftUnitorNat_comp', isTransformation.leftUnitorNat_comp'] at h
  convert (isNatural_changeSides _ _ _).trans
    (h.trans (isNatural_changeSides _ _ _).inv_cells) using 1
  · simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
      Iso.refl_hom, Iso.refl_inv]
    erw [← reassoc_of% (tensorHom₂_comp _ _ _ _), ← reassoc_of% (tensorHom₂_comp _ _ _ _)]
    simp [unitors_equal]
  · simp

/-- The right unitor squares commute with squares. -/
theorem isCompatible_rightUnitorNat_squares {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'}
    {g : b ⟶ b'} (s : BicatSquare u v f g) :
    IsCompatible (BicatSquare.paste s (rightUnitorNat g))
      (BicatSquare.paste (rightUnitorNat f)
        (BicatSquare.tensor s (BicatSquare.id (𝟙 (unit : M)))))
      (rightUnitorNat u) (rightUnitorNat v) := by
  apply IsNatural.isCompatible_paste
  have h : IsNatural (rightUnitorNat (f ≫ v)) (rightUnitorNat (u ≫ g)) s.hom
      (tensorHom₂ s.hom (𝟙 (𝟙 unit))) :=
    isTransformation.rightUnitorNat_natural s.hom
  rw [isTransformation.rightUnitorNat_comp', isTransformation.rightUnitorNat_comp'] at h
  convert (isNatural_changeSides _ _ _).trans
    (h.trans (isNatural_changeSides _ _ _).inv_cells) using 1
  · simp
  · simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
      Iso.refl_hom, Iso.refl_inv]
    erw [← reassoc_of% (tensorHom₂_comp _ _ _ _), ← reassoc_of% (tensorHom₂_comp _ _ _ _)]
    simp [unitors_equal]

variable (f : a ⟶ a') (g : b ⟶ b')

/-- The inverse left unitor tensored on the left is natural. -/
theorem tensorLeftUnitorInv_natural :
    IsCompatible (BicatSquare.tensor (BicatSquare.id f) (leftUnitorNat g).mate)
      (BicatSquare.paste (BicatSquare.tensor (rightUnitorNat f) (BicatSquare.id g))
        (associatorNat f (𝟙 unit) g))
      (tensorLeftUnitorInv a b) (tensorLeftUnitorInv a' b') := by
  let R := BicatSquare.paste (BicatSquare.tensor (rightUnitorNat f) (BicatSquare.id g))
    (associatorNat f (𝟙 unit) g)
  refine ((isCompatible_id_paste (BicatSquare.tensor (BicatSquare.id f)
      (leftUnitorNat g).mate)).symm.trans
    (((isModification.middleUnit_natural f g).symm.pasteRight _).trans
      (IsCompatible.trans ?_
        (((isCompatible_paste_mate_tensorLeft f (leftUnitorNat g)).symm.pasteLeft R).trans
          (IsCompatible.trans ?_ (isCompatible_refl R))))) :)
  all_goals
    (try dsimp only [R])
    simp only [BicatSquare.IsCompatible]
    dsimp [whiskerLeftIso, whiskerRightIso, BicategoricalCoherence.iso]
    bicategory

/-- The braiding with the unit between the unitors is natural. -/
theorem braidingUnitIso_natural :
    IsCompatible
      (BicatSquare.paste (rightUnitorNat f)
        (BicatSquare.paste (braidingNat f (𝟙 unit)) (leftUnitorNat f)))
      (BicatSquare.id f) (braidingUnitIso a) (braidingUnitIso a') := by
  let i := 𝟙 (unit : M)
  let A := associatorNat f i i
  let T := BicatSquare.tensor (BicatSquare.id f) (leftUnitorNat i)
  let N := braidingNat f i
  let L := leftUnitorNat f
  refine isCompatible_cancelEquivalence (rightUnitorNat f)
    (((isCompatible_rightUnitorNat_squares
        (BicatSquare.paste (rightUnitorNat f) (BicatSquare.paste N L))).trans
      ((IsCompatible.pasteLeft (rightUnitorNat f) ?_).trans
        (isCompatible_rightUnitorNat_squares (BicatSquare.id f)).symm)) :)
  refine ((isCompatible_compTensorRight (rightUnitorNat f) (BicatSquare.paste N L) i).symm.trans
    ((IsCompatible.pasteLeft _ ?_).trans
      ((isModification.middleUnit_natural f i).trans (isCompatible_tensor_id f i).symm)) :)
  refine IsCompatible.symm ?_
  refine isCompatible_cancelEquivalence N
    (IsCompatible.trans ?_
      (((isCompatible_braidingNat_squares (BicatSquare.id f) (leftUnitorNat i)).pasteLeft A).trans
        (IsCompatible.trans ?_
          (((isModification.leftUnit_natural i f).pasteLeft
              (BicatSquare.paste A (braidingNat f (tensorHom i i)))).trans
            (IsCompatible.trans ?_
              (((isModification.hexagonatorForward_natural f i i).pasteRight
                  (leftUnitorNat (tensorHom i f))).trans
                (IsCompatible.trans ?_
                  (((isCompatible_leftUnitorNat_squares N).pasteLeft
                      (BicatSquare.paste (BicatSquare.tensor N (BicatSquare.id i))
                        (associatorNat i f i))).trans
                    (IsCompatible.trans ?_
                      ((((isModification.leftUnit_natural f i).symm.pasteRight N).pasteLeft
                          (BicatSquare.tensor N (BicatSquare.id i))).trans
                        (IsCompatible.trans ?_
                          ((isCompatible_compTensorRight N L i).pasteRight N))))))))))) :)
  all_goals
    (try dsimp only [i, A, T, N, L])
    simp only [BicatSquare.IsCompatible]
    dsimp [whiskerLeftIso, whiskerRightIso, BicategoricalCoherence.iso]
    bicategory

/-- The braiding with the unit after the right unitor is natural. -/
theorem rightUnitorBraiding_natural :
    IsCompatible (BicatSquare.paste (rightUnitorNat f) (braidingNat f (𝟙 unit)))
      (leftUnitorNat f).mate (rightUnitorBraiding a) (rightUnitorBraiding a') := by
  let R := BicatSquare.paste (rightUnitorNat f) (braidingNat f (𝟙 unit))
  refine ((isCompatible_paste_id R).symm.trans
    (((isCompatible_paste_mate (leftUnitorNat f)).symm.pasteLeft R).trans
      (IsCompatible.trans ?_
        (((braidingUnitIso_natural f).pasteRight (leftUnitorNat f).mate).trans
          (IsCompatible.trans ?_ (isCompatible_refl (leftUnitorNat f).mate))))) :)
  all_goals
    (try dsimp only [R])
    simp only [BicatSquare.IsCompatible]
    dsimp [whiskerLeftIso, whiskerRightIso, BicategoricalCoherence.iso]
    bicategory

/-- The exchange with an inserted unit is natural. -/
theorem leftUnitorInvSwapHead_natural :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (leftUnitorNat g).mate)
        (swapHeadNat f (𝟙 unit) g))
      (leftUnitorNat (tensorHom f g)).mate
      (leftUnitorInvSwapHead a b) (leftUnitorInvSwapHead a' b') := by
  let R := BicatSquare.tensor (rightUnitorNat f) (BicatSquare.id g)
  let Q := associatorNat (𝟙 (unit : M)) f g
  let W := BicatSquare.paste
    (BicatSquare.tensor (braidingNat f (𝟙 (unit : M))) (BicatSquare.id g)) Q
  have hI := isCompatible_isoInv (isModification.leftUnit_natural f g)
    (isCompatible_mate_paste_tensorRight (leftUnitorNat f) g)
    (isCompatible_comp_unit (i := .ofEquivalence (associator (unit : M) a b))
      (I := .ofEquivalence (associator (unit : M) a' b'))
      (j := .ofEquivalence (leftUnitor (tensorObj a b)))
      (J := .ofEquivalence (leftUnitor (tensorObj a' b'))) (isCompatible_paste_mate Q).symm
      (isCompatible_paste_mate (leftUnitorNat (tensorHom f g))).symm)
  refine (((tensorLeftUnitorInv_natural f g).pasteRight (swapHeadNat f (𝟙 unit) g)).trans
    (IsCompatible.trans ?_
      ((((isCompatible_paste_mate (associatorNat f (𝟙 unit) g)).pasteRight W).pasteLeft R).trans
        (IsCompatible.trans ?_
          ((((isCompatible_compTensorRight (rightUnitorNat f) (braidingNat f (𝟙 unit)) g).trans
              (((rightUnitorBraiding_natural f).tensor (isCompatible_refl _)).trans hI)).pasteRight
                Q).trans
            (IsCompatible.trans ?_
              (((isCompatible_mate_paste Q).pasteLeft (leftUnitorNat (tensorHom f g)).mate).trans
                (IsCompatible.trans ?_ (isCompatible_refl _)))))))) :)
  all_goals
    (try dsimp only [R, Q, W, swapHeadNat])
    simp only [BicatSquare.IsCompatible]
    dsimp [whiskerLeftIso, whiskerRightIso, BicategoricalCoherence.iso]
    bicategory

end Canon.SymmetricMonoidalBicategoryData
