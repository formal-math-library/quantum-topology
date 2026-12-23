import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ChartNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Pentagon
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LinkedInvolution

/-!
# An exchange past two further factors

The square carrying an exchange past a further factor, tensored with a fifth object, agrees with
the square at the product of the last two factors, along the comparisons of the charts.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory HomFunctor

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The inverse of the square at the pair of the first two factors. -/
abbrev furtherFacePairInv (a b c d e : M) :
    BicatSquare (tensorHom (associator a b (tensorObj c d)).inv (𝟙 e))
      (associator a b (tensorObj c (tensorObj d e))).inv (furtherChart a b c d e)
      ((associator (tensorObj a b) (tensorObj c d) e).hom ≫
        tensorHom (𝟙 (tensorObj a b)) (associator c d e).hom) :=
  BicatSquare.changeSides (furtherChartIso a b c d e) (Iso.refl _)
    (BicatSquare.comp (v := (associator a b (tensorObj (tensorObj c d) e)).inv)
      (BicatSquare.invert (u := (associator (tensorObj a b) (tensorObj c d) e).hom)
        (v := chartTriple a b (tensorObj c d) e)
        (f := tensorHom (associator a b (tensorObj c d)).hom (𝟙 e))
        (g := (associator a b (tensorObj (tensorObj c d) e)).hom)
        (pentagonator a b (tensorObj c d) e)
        ((WeakInverse.ofEquivalence (associator a b (tensorObj c d))).tensorRight e)
        (.ofEquivalence (associator a b (tensorObj (tensorObj c d) e)))).symm
      (associatorInvNatThird a b (associator c d e).hom))

/-- The square at the pair and its inverse cancel. -/
theorem isCompatible_furtherFacePair (a b c d e : M) :
    BicatSquare.IsCompatible (BicatSquare.id _)
      (BicatSquare.paste (furtherFacePair a b c d e) (furtherFacePairInv a b c d e))
      ((WeakInverse.ofEquivalence (associator a b (tensorObj c d))).tensorRight e).unit
      (associator a b (tensorObj c (tensorObj d e))).unit := by
  let T := tensorIso (tensorId a b) (Iso.refl (associator c d e).hom)
  have hT : BicatSquare.IsCompatible
      (BicatSquare.id (tensorHom (𝟙 (tensorObj a b)) (associator c d e).hom))
      (BicatSquare.paste (u := (associator a b (tensorObj (tensorObj c d) e)).hom)
        (v := (associator a b (tensorObj c (tensorObj d e))).hom)
        (associatorNatThird a b (associator c d e).hom)
        (associatorInvNatThird a b (associator c d e).hom))
      (associator a b (tensorObj (tensorObj c d) e)).unit
      (associator a b (tensorObj c (tensorObj d e))).unit := by
    have k := (BicatSquare.isCompatible_paste_mate
      (associatorNat (𝟙 a) (𝟙 b) (associator c d e).hom)).symm.changeSides T T
    rw [BicatSquare.IsNatural.changeSides_eq (BicatSquare.isNatural_id T.hom),
      ← BicatSquare.paste_changeSides T (Iso.refl _) T] at k
    convert k using 1
    · congr 1 <;> (ext; simp [T])
    · ext; simp
    · ext; simp
  have hP : BicatSquare.IsCompatible _ _ _ _ :=
    (BicatSquare.IsNatural.inv_cells
      (p := ((WeakInverse.ofEquivalence (associator a b (tensorObj c d))).tensorRight e).unit.symm)
      (q := (associator a b (tensorObj (tensorObj c d) e)).unit.symm)
      (BicatSquare.isNatural_comp_invert
      (u := (associator (tensorObj a b) (tensorObj c d) e).hom)
      (v := chartTriple a b (tensorObj c d) e)
      (f := tensorHom (associator a b (tensorObj c d)).hom (𝟙 e))
      (g := (associator a b (tensorObj (tensorObj c d) e)).hom)
      (pentagonator a b (tensorObj c d) e)
      ((WeakInverse.ofEquivalence (associator a b (tensorObj c d))).tensorRight e)
      (.ofEquivalence (associator a b (tensorObj (tensorObj c d) e))) (by
        convert isZigzag_cancelTensorRight
          (isZigzag_equivalence (associator a b (tensorObj c d))) e using 1
        ext; simp))).isCompatible_symm
      (p := ((WeakInverse.ofEquivalence (associator a b (tensorObj c d))).tensorRight e).unit)
      (q := (associator a b (tensorObj (tensorObj c d) e)).unit)
  have k := BicatSquare.IsCompatible.comp hP hT
  rw [BicatSquare.comp_symm] at k
  rw [BicatSquare.paste_changeSides, BicatSquare.changeSides_refl, BicatSquare.comp_paste]
  convert k using 1
  exact (BicatSquare.id_comp _ _).symm

/-- The pentagonator's naturality at a 1-morphism in the first variable, as a cube. -/
theorem isCompatible_associatorNatFirst_further {p q : M} (β : p ⟶ q) (c d e : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (u := tensorHom (tensorHom β (𝟙 c)) (𝟙 d) |> (tensorHom · (𝟙 e)))
        (v := tensorHom (tensorHom β (𝟙 c)) (𝟙 (tensorObj d e)))
        (associatorNatFirst (tensorHom β (𝟙 c)) d e).symm (pentagonator q c d e).symm)
      (BicatSquare.paste (u := tensorHom (associator p c d).hom (𝟙 e))
        (v := (associator p c (tensorObj d e)).hom)
        (pentagonator p c d e).symm
        (BicatSquare.comp (v := tensorHom β (𝟙 (tensorObj (tensorObj c d) e)))
          (associatorNatFirst β (tensorObj c d) e).symm
          (interchange β (associator c d e).hom).symm))
      (BicatSquare.tensor (u := (associator p c d).hom) (v := (associator q c d).hom)
        (associatorNatFirst β c d) (BicatSquare.id (𝟙 e)))
      (associatorNatFirst β c (tensorObj d e)) := by
  have h := (pentagonator_natural_first β c d e).flip
  rw [BicatSquare.paste_symm] at h
  exact h

/-- The comparison of a composite of three, tensored twice on the right. -/
theorem comp₃TensorRight_twice {a₁ a₂ a₃ a₄ : M} (l : a₁ ⟶ a₂) (m : a₂ ⟶ a₃) (n : a₃ ⟶ a₄)
    (d e : M) :
    whiskerLeftIso (tensorHom (tensorHom l (𝟙 d)) (𝟙 e))
        (compTensorRight (tensorHom m (𝟙 d)) (tensorHom n (𝟙 d)) e ≪≫
          tensorIso (compTensorRight m n d) (Iso.refl _)) ≪≫
      compTensorRight (tensorHom l (𝟙 d)) (tensorHom (m ≫ n) (𝟙 d)) e ≪≫
        tensorIso (compTensorRight l (m ≫ n) d) (Iso.refl _) =
    comp₃TensorRight (tensorHom l (𝟙 d)) (tensorHom m (𝟙 d)) (tensorHom n (𝟙 d)) e ≪≫
      tensorIso (comp₃TensorRight l m n d) (Iso.refl _) := by
  ext
  have h := SwapWord.compTensorRight_natural (𝟙 (tensorHom l (𝟙 d)))
    (compTensorRight m n d).hom e
  simp [tensorHom₂_id] at h
  simp
  erw [reassoc_of% h, ← tensorHom₂_comp]
  simp

/-- The transposed associator square in the first variable respects composites. -/
theorem isCompatible_associatorNatFirst_comp {a₁ a₂ a₃ : M} (l : a₁ ⟶ a₂) (m : a₂ ⟶ a₃)
    (d e : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (u := tensorHom (tensorHom l (𝟙 d)) (𝟙 e))
        (v := tensorHom l (𝟙 (tensorObj d e))) (associatorNatFirst l d e).symm
        (associatorNatFirst m d e).symm)
      (associatorNatFirst (l ≫ m) d e).symm
      (compTensorRight (tensorHom l (𝟙 d)) (tensorHom m (𝟙 d)) e ≪≫
        tensorIso (compTensorRight l m d) (Iso.refl _))
      (compTensorRight l m (tensorObj d e)) := by
  have k := BicatSquare.IsNatural.isCompatible_symm
    (p := compTensorRight (tensorHom l (𝟙 d)) (tensorHom m (𝟙 d)) e ≪≫
      tensorIso (compTensorRight l m d) (Iso.refl _))
    (associatorNatFirst_comp l m d e)
  rwa [BicatSquare.comp_symm] at k

/-- The transposed associator square in the first variable respects composites of three. -/
theorem isCompatible_associatorNatFirst_comp₃ {a₁ a₂ a₃ a₄ : M} (l : a₁ ⟶ a₂) (m : a₂ ⟶ a₃)
    (n : a₃ ⟶ a₄) (d e : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (u := tensorHom (tensorHom l (𝟙 d)) (𝟙 e))
        (v := tensorHom l (𝟙 (tensorObj d e))) (associatorNatFirst l d e).symm
        (BicatSquare.paste (u := tensorHom (tensorHom m (𝟙 d)) (𝟙 e))
          (v := tensorHom m (𝟙 (tensorObj d e))) (associatorNatFirst m d e).symm
          (associatorNatFirst n d e).symm))
      (associatorNatFirst (l ≫ m ≫ n) d e).symm
      (comp₃TensorRight (tensorHom l (𝟙 d)) (tensorHom m (𝟙 d)) (tensorHom n (𝟙 d)) e ≪≫
        tensorIso (comp₃TensorRight l m n d) (Iso.refl _))
      (comp₃TensorRight l m n (tensorObj d e)) := by
  have k := ((isCompatible_associatorNatFirst_comp m n d e).pasteLeft _).trans
    (isCompatible_associatorNatFirst_comp l (m ≫ n) d e)
  rw [comp₃TensorRight_twice] at k
  exact k

/-- The transposed square of an exchange past a further factor, as a pasting. -/
theorem isCompatible_chartTripleHead_symm (a b c d : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.invert (u := (associator (tensorObj a b) c d).hom)
          (v := chartTriple a b c d) (f := tensorHom (associator a b c).hom (𝟙 d))
          (g := (associator a b (tensorObj c d)).hom) (pentagonator a b c d)
          ((WeakInverse.ofEquivalence (associator a b c)).tensorRight d)
          (.ofEquivalence (associator a b (tensorObj c d)))).symm
        (BicatSquare.paste (u := tensorHom (tensorHom (braiding a b) (𝟙 c)) (𝟙 d))
          (v := tensorHom (braiding a b) (𝟙 (tensorObj c d)))
          (u' := tensorHom (associator b a c).hom (𝟙 d))
          (v' := (associator b a (tensorObj c d)).hom)
          (associatorNatFirst (braiding a b) c d).symm (pentagonator b a c d).symm))
      (chartTripleHead a b c d).symm
      (comp₃TensorRight (associator a b c).inv (tensorHom (braiding a b) (𝟙 c))
        (associator b a c).hom d)
      (Iso.refl (swapHead a b (tensorObj c d))) := by
  have k := isCompatible_changeSides_symm
    (comp₃TensorRight (associator a b c).inv (tensorHom (braiding a b) (𝟙 c))
      (associator b a c).hom d)
    (Iso.refl (swapHead a b (tensorObj c d)))
    (BicatSquare.paste
      (BicatSquare.invert (u := (associator (tensorObj a b) c d).hom)
        (v := chartTriple a b c d) (f := tensorHom (associator a b c).hom (𝟙 d))
        (g := (associator a b (tensorObj c d)).hom) (pentagonator a b c d)
        ((WeakInverse.ofEquivalence (associator a b c)).tensorRight d)
        (.ofEquivalence (associator a b (tensorObj c d)))).symm
      (BicatSquare.paste (u := tensorHom (tensorHom (braiding a b) (𝟙 c)) (𝟙 d))
        (v := tensorHom (braiding a b) (𝟙 (tensorObj c d)))
        (u' := tensorHom (associator b a c).hom (𝟙 d))
        (v' := (associator b a (tensorObj c d)).hom)
        (associatorNatFirst (braiding a b) c d).symm (pentagonator b a c d).symm))
  rw [BicatSquare.paste_symm, BicatSquare.paste_symm, Iso.symm_symm_eq, Iso.symm_symm_eq,
    Iso.symm_symm_eq] at k
  exact k

/-- The exchange of the first two of four factors, past a fifth. -/
abbrev furtherHead (a b c d e : M) :
    BicatSquare (tensorHom (swapHead a b (tensorObj c d)) (𝟙 e))
      (swapHead a b (tensorObj c (tensorObj d e))) (furtherChart a b c d e)
      (furtherChart b a c d e) :=
  BicatSquare.changeSides (furtherChartIso a b c d e) (furtherChartIso b a c d e)
    (BicatSquare.comp (v := swapHead a b (tensorObj (tensorObj c d) e))
      (chartTripleHead a b (tensorObj c d) e).symm
      (swapHeadNat (𝟙 a) (𝟙 b) (associator c d e).hom))

/-- The exchange of the first two of three factors is carried past two further factors. -/
theorem isCompatible_chartTripleHead_further (a b c d e : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (u := tensorHom (tensorHom (swapHead a b c) (𝟙 d)) (𝟙 e))
        (v := tensorHom (swapHead a b c) (𝟙 (tensorObj d e)))
        (associatorNatFirst (swapHead a b c) d e).symm (furtherFace b a c d e))
      (BicatSquare.paste (furtherFace a b c d e) (furtherHead a b c d e))
      (BicatSquare.tensor (chartTripleHead a b c d) (BicatSquare.id (𝟙 e)))
      (chartTripleHead a b c (tensorObj d e)) := by
  let i := ((WeakInverse.ofEquivalence (associator a b c)).tensorRight d).tensorRight e
  let I := (WeakInverse.ofEquivalence (associator a b c)).tensorRight (tensorObj d e)
  have hi : BicatSquare.IsCompatible
      (BicatSquare.paste (u := tensorHom (tensorHom (associator a b c).inv (𝟙 d)) (𝟙 e))
        (v := tensorHom (associator a b c).inv (𝟙 (tensorObj d e)))
        (associatorNatFirst (associator a b c).inv d e).symm
        (associatorNatFirst (associator a b c).hom d e).symm)
      (BicatSquare.id _) i.counit I.counit := by
    have k : BicatSquare.IsCompatible _ _ _ _ := BicatSquare.IsNatural.isCompatible_symm
      (p := i.counit) (q := I.counit)
      (associatorNatFirst_cancel (associator a b c).counit d e)
    rw [BicatSquare.comp_symm] at k
    exact k
  have h₁ := (isCompatible_pentagonator_further a b c d e).invertFaces
    (i := i) (I := I)
    (j := (WeakInverse.ofEquivalence (associator a b (tensorObj c d))).tensorRight e)
    (J := .ofEquivalence (associator a b (tensorObj c (tensorObj d e))))
    hi (isCompatible_furtherFacePair a b c d e)
  have k := h₁.compFaces ((isCompatible_associatorNatFirst_further (braiding a b) c d e).compFaces
    (isCompatible_pentagonator_further b a c d e))
  have hφ := isCompatible_associatorNatFirst_comp₃ (associator a b c).inv
    (tensorHom (braiding a b) (𝟙 c)) (associator b a c).hom d e
  let T := tensorIso (tensorId a b) (Iso.refl (associator c d e).hom)
  let T' := tensorIso (tensorId b a) (Iso.refl (associator c d e).hom)
  have hm : BicatSquare.changeSides T T' (BicatSquare.tensor (braidingNat (𝟙 a) (𝟙 b))
      (BicatSquare.id (associator c d e).hom)) =
      (interchange (braiding a b) (associator c d e).hom).symm := by
    rw [← BicatSquare.tensor_changeSides, isTransformation.braidingNat_id',
      BicatSquare.changeSides_changeSides, Iso.symm_self_id, Iso.symm_self_id,
      BicatSquare.changeSides_refl, BicatSquare.changeSides_refl]
    ext
    simp
  have hB : swapHeadNat (𝟙 a) (𝟙 b) (associator c d e).hom =
      BicatSquare.paste (associatorInvNatThird a b (associator c d e).hom)
        (BicatSquare.paste (u := tensorHom (braiding a b) (𝟙 (tensorObj (tensorObj c d) e)))
          (v := tensorHom (braiding a b) (𝟙 (tensorObj c (tensorObj d e))))
          (interchange (braiding a b) (associator c d e).hom).symm
          (associatorNatThird b a (associator c d e).hom)) := by
    have e₁ : (associatorInvNatThird a b (associator c d e).hom :
        BicatSquare (associator a b _).inv (associator a b _).inv _ _) =
        BicatSquare.changeSides (Iso.refl _) T
          (associatorInvNat (𝟙 a) (𝟙 b) (associator c d e).hom) := by
      ext; simp [T]
    have e₂ : (associatorNatThird b a (associator c d e).hom :
        BicatSquare (associator b a _).hom (associator b a _).hom _ _) =
        BicatSquare.changeSides T' (Iso.refl _)
          (associatorNat (𝟙 b) (𝟙 a) (associator c d e).hom) := by
      ext; simp [T']
    rw [e₁, e₂, ← hm, BicatSquare.paste_changeSides, BicatSquare.paste_changeSides,
      BicatSquare.changeSides_refl]
    rfl
  have hA := isCompatible_chartTripleHead_symm a b (tensorObj c d) e
  have hγ := (hA.comp (BicatSquare.isCompatible_refl (swapHeadNat (𝟙 a) (𝟙 b)
    (associator c d e).hom))).changeSides (furtherChartIso a b c d e) (furtherChartIso b a c d e)
  rw [hB, ← BicatSquare.comp_paste, ← BicatSquare.comp_paste,
    ← BicatSquare.paste_changeSides _ (Iso.refl _), ← BicatSquare.paste_changeSides _ (Iso.refl _),
    BicatSquare.changeSides_refl] at hγ
  rw [← hB] at hγ
  have k' := k.changeFaces hφ hγ
  convert k' using 1
  · simp only [chartTripleHead]
    rw [tensor_id_changeSides, tensor_id_comp, tensor_id_comp, tensor_id_invert,
      BicatSquare.comp_changeSides_right, BicatSquare.changeSides_changeSides,
      BicatSquare.changeSides_changeSides, tensorIso_refl]
    congr 1 <;> (ext; simp)
  · rfl

end Canon.SymmetricMonoidalBicategoryData
