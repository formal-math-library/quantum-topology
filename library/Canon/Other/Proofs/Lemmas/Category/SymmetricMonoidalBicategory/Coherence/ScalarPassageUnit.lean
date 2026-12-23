import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.CompCancel
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Mate
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LeftUnitReadings
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ScalarPassagePair

/-!
# The slide of a unit past an endomorphism of the unit object

The action of an endomorphism of the unit object commutes with composites in steps. Hence, once the
unit passes two units as it passes their product, the slide of a unit past the action is the
naturality of the left unitor, and an inserted pair passes the action by the slides of its members.

## Main results

* `scalarNat_comp`, `scalarNat_id`: composites and identities.
* `isCompatible_scalarSlide_unit`: the slide of a unit.
* `isCompatible_coevHeadNat_scalarAt`: an inserted pair passes the action.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {x y z : M}
  (s : (unit : M) ⟶ unit)

/-- The action commutes with 1-morphisms naturally in 2-cells. -/
theorem scalarNat_eq_changeSides {f f₁ : x ⟶ y} (η : f ≅ f₁) :
    scalarNat s f₁ = BicatSquare.changeSides η η (scalarNat s f) := by
  have hl : leftUnitorNat f₁ =
      BicatSquare.changeSides (tensorIso (Iso.refl (𝟙 unit)) η) η (leftUnitorNat f) :=
    eq_changeSides (isTransformation.leftUnitorNat_natural η.hom)
  have hi : BicatSquare.id f₁ = BicatSquare.changeSides η η (BicatSquare.id f) :=
    eq_changeSides (isNatural_id η.hom)
  have ht := tensor_changeSides (Iso.refl (𝟙 (unit : M))) (Iso.refl (𝟙 (unit : M)))
    (BicatSquare.idSides s) η η (BicatSquare.id f)
  rw [BicatSquare.changeSides_refl, ← hi] at ht
  rw [scalarNat, hl, mate_changeSides, ht, paste_changeSides, paste_changeSides]

/-- The action commutes with a composite in two steps. -/
theorem scalarNat_comp (f : x ⟶ y) (g : y ⟶ z) :
    scalarNat s (f ≫ g) = BicatSquare.comp (scalarNat s f) (scalarNat s g) := by
  have ht : BicatSquare.tensor (BicatSquare.idSides s) (BicatSquare.id (f ≫ g)) =
      BicatSquare.changeSides (compTensorLeft unit f g) (compTensorLeft unit f g)
        (BicatSquare.comp (BicatSquare.tensor (BicatSquare.idSides s) (BicatSquare.id f))
          (BicatSquare.tensor (BicatSquare.idSides s) (BicatSquare.id g))) := by
    have hs : BicatSquare.idSides s = BicatSquare.changeSides (λ_ _) (λ_ _)
        (BicatSquare.comp (BicatSquare.idSides s) (BicatSquare.idSides s)) := by
      ext; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
    conv_lhs => rw [hs, ← BicatSquare.id_comp, ← BicatSquare.changeSides_refl
      (BicatSquare.comp (BicatSquare.id f) (BicatSquare.id g))]
    rw [tensor_changeSides, BicatSquare.tensor_comp, BicatSquare.changeSides_changeSides]
  rw [scalarNat, isTransformation.leftUnitorNat_comp', mate_changeSides, mate_comp, ht,
    paste_changeSides, paste_changeSides, BicatSquare.changeSides_refl, comp_paste, comp_paste]

/-- The action commutes trivially with an identity. -/
theorem scalarNat_id (z : M) : scalarNat s (𝟙 z) = BicatSquare.idSides (scalarAt s z) := by
  have ht : BicatSquare.tensor (BicatSquare.idSides s) (BicatSquare.id (𝟙 z)) =
      BicatSquare.changeSides (tensorId unit z).symm (tensorId unit z).symm
        (BicatSquare.idSides (tensorHom s (𝟙 z))) := by
    rw [BicatSquare.id_id, BicatSquare.tensor_idSides]
  rw [scalarNat, isTransformation.leftUnitorNat_id', mate_changeSides, mate_idSides, ht,
    paste_changeSides, paste_changeSides, BicatSquare.changeSides_refl, paste_idSides,
    paste_idSides]

/-- The left unitor square at the left unit of two units, read backwards. -/
theorem changeSides_leftUnit_interchange {z z' : M} (k : z ⟶ z') :
    BicatSquare.comp (u := tensorHom (𝟙 (tensorObj unit unit)) k)
        (w := tensorHom (𝟙 (unit : M)) k) (associatorNatThird unit unit k).symm
        (leftUnitorNat (tensorHom (𝟙 (unit : M)) k)).symm =
      BicatSquare.changeSides (u := tensorHom (𝟙 (tensorObj unit unit)) k)
        (v := tensorHom (𝟙 (unit : M)) k) (leftUnit unit z) (leftUnit unit z')
        (interchange (leftUnitor (unit : M)).hom k) := by
  refine eq_changeSides (Eq.trans ?_ ((leftUnit_natural_last (unit : M) k).symm.trans ?_))
  · generalize leftUnitorNat (tensorHom (𝟙 (unit : M)) k) = X,
      associatorNatThird unit unit k = N, leftUnit (unit : M) z = U
    dsimp [whiskerLeftIso, whiskerRightIso]
    bicategory
  · generalize interchange (leftUnitor (unit : M)).hom k = I, leftUnit (unit : M) z' = U
    bicategory

/-- The slide of a unit past the action is the naturality of the left unitor, on a product with
the unit. -/
theorem isCompatible_scalarSlide_unit_tensor (z : M) (hU : UnitPassSplits unit unit z) :
    IsCompatible (u := tensorHom (𝟙 (unit : M)) (scalarAt s (tensorObj unit z)))
      (v := scalarAt s (tensorObj unit z)) (leftUnitorNat (scalarAt s (tensorObj unit z))).symm
      (scalarNat s (leftUnitor (tensorObj unit z)).hom) (scalarSlide s unit (tensorObj unit z))
      (Iso.refl _) := by
  have hI : BicatSquare.tensor (BicatSquare.id (leftUnitor (unit : M)).hom) (scalarNat s (𝟙 z)) =
      interchange (leftUnitor (unit : M)).hom (scalarAt s z) := by
    rw [scalarNat_id]
  have hA := (scalarSlide_natural s (leftUnitor (unit : M)).hom (𝟙 z)).changeSides
    (leftUnit unit z) (leftUnit unit z)
  rw [hI, ← changeSides_leftUnit_interchange, ← scalarNat_eq_changeSides, scalarNat_comp] at hA
  have hB := IsCompatible.of_comp_left (associator unit unit z).counit
    (isCompatible_scalarSlide_pair s unit unit z hU) hA
  have hη : IsCompatible (u := tensorHom (𝟙 (unit : M)) (tensorHom (𝟙 unit) (scalarAt s z)))
      (v := tensorHom (𝟙 (unit : M)) (scalarAt s z))
      (leftUnitorNat (tensorHom (𝟙 (unit : M)) (scalarAt s z))).symm
      (leftUnitorNat (scalarAt s (tensorObj unit z))).symm
      (tensorIso (Iso.refl _) (scalarSlide s unit z)) (scalarSlide s unit z) := by
    have h := isTransformation.leftUnitorNat_natural (scalarSlide s unit z).hom
    simp only [IsCompatible, Iso.symm_hom]
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  convert hη.symm.trans hB using 1
  · ext
    simp
  · ext
    simp

/-- The left unitor carries a square between endomorphisms to itself. -/
theorem changeSides_leftUnitorNat_square {x y : M} {l : x ⟶ x} {l' : y ⟶ y} {g : x ⟶ y}
    (t : BicatSquare l l' g g) :
    BicatSquare.comp (u := tensorHom (𝟙 (unit : M)) l) (v := l) (leftUnitorNat l).symm t =
      BicatSquare.changeSides (leftUnitorNat g) (leftUnitorNat g)
        (BicatSquare.comp (v := tensorHom (𝟙 (unit : M)) l') (w := l')
          (BicatSquare.tensor (BicatSquare.id (𝟙 (unit : M))) t) (leftUnitorNat l').symm) := by
  refine eq_changeSides ?_
  have h := isTransformation.leftUnitorNat_natural t.hom
  rw [isTransformation.leftUnitorNat_comp', isTransformation.leftUnitorNat_comp'] at h
  have hT : (BicatSquare.tensor (BicatSquare.id (𝟙 (unit : M))) t).hom =
      (compTensorLeft unit g l').hom ≫ tensorHom₂ (𝟙 (𝟙 unit)) t.hom ≫
        (compTensorLeft unit l g).inv := by
    simp [unitors_equal]
    erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
    simp
  have h' : (BicatSquare.tensor (BicatSquare.id (𝟙 (unit : M))) t).hom ▷ (leftUnitor y).hom ≫
        (BicatSquare.comp (leftUnitorNat l) (leftUnitorNat g)).hom =
      (BicatSquare.comp (leftUnitorNat g) (leftUnitorNat l')).hom ≫
        (leftUnitor x).hom ◁ t.hom := by
    rw [hT, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      ← cancel_epi ((compTensorLeft unit g l').inv ▷ (leftUnitor y).hom),
      inv_hom_whiskerRight_assoc]
    simpa [BicatSquare.changeSides] using h
  clear h hT
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 (unit : M))) t = T at h' ⊢
  generalize leftUnitorNat l = X, leftUnitorNat l' = Y, leftUnitorNat g = G at h' ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at h' ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 unit) g ◁ Y.inv ⊗≫
          (T.hom ▷ (leftUnitor y).hom ≫ (α_ _ _ _).hom ≫ tensorHom (𝟙 unit) l ◁ G.hom ≫
            (α_ _ _ _).inv ≫ X.hom ▷ g ≫ (α_ _ _ _).hom) ⊗≫ X.inv ▷ g ⊗≫ 𝟙 _ := by
      calc
        _ = 𝟙 _ ⊗≫ tensorHom (𝟙 unit) g ◁ Y.inv ⊗≫
              T.hom ▷ (leftUnitor y).hom ⊗≫ tensorHom (𝟙 unit) l ◁ G.hom ⊗≫
                (X.hom ≫ X.inv) ▷ g ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
        _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 unit) g ◁ (Y.inv ≫ Y.hom) ⊗≫ G.hom ▷ l' ⊗≫
          (leftUnitor x).hom ◁ t.hom ⊗≫ X.inv ▷ g ⊗≫ 𝟙 _ := by rw [h']; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The slide of a unit past the action is the naturality of the left unitor. -/
theorem isCompatible_scalarSlide_unit (z : M) (hU : UnitPassSplits unit unit z) :
    IsCompatible (u := tensorHom (𝟙 (unit : M)) (scalarAt s z)) (v := scalarAt s z)
      (leftUnitorNat (scalarAt s z)).symm (scalarNat s (leftUnitor z).hom)
      (scalarSlide s unit z) (Iso.refl _) := by
  have h := ((isCompatible_scalarSlide_unit_tensor s z hU).comp
    (isCompatible_refl (scalarNat s (leftUnitor z).hom))).changeSides
      (leftUnitorNat (leftUnitor z).hom).symm (leftUnitorNat (leftUnitor z).hom).symm
  rw [changeSides_leftUnitorNat_square, ← scalarNat_comp,
    scalarNat_eq_changeSides s (leftUnitorNat (leftUnitor z).hom), scalarNat_comp,
    BicatSquare.changeSides_changeSides, BicatSquare.changeSides_changeSides, Iso.self_symm_id,
    BicatSquare.changeSides_refl, BicatSquare.changeSides_refl] at h
  exact IsCompatible.of_comp_left
    (WeakInverse.tensorLeft unit (.ofEquivalence (leftUnitor z))).counit
    (scalarSlide_natural s (𝟙 unit) (leftUnitor z).hom) h

/-- The slide of a unit past the action is the naturality of an inserted unit. -/
theorem isCompatible_scalarSlide_unit_inv (z : M) (hU : UnitPassSplits unit unit z) :
    IsCompatible (u := scalarAt s z) (v := tensorHom (𝟙 (unit : M)) (scalarAt s z))
      (leftUnitorNat (scalarAt s z)).mate.symm (scalarNat s (leftUnitor z).inv) (Iso.refl _)
      (scalarSlide s unit z) := by
  have e : BicatSquare.comp (leftUnitorNat (scalarAt s z)).mate.symm
        (u := scalarAt s z) (w := scalarAt s z) (leftUnitorNat (scalarAt s z)).symm =
      BicatSquare.changeSides (leftUnitor z).counit.symm (leftUnitor z).counit.symm
        (BicatSquare.idSides (scalarAt s z)) := by
    have h := BicatSquare.isCompatible_mate_paste (leftUnitorNat (scalarAt s z))
    refine eq_changeSides ?_
    rw [← BicatSquare.paste_symm]
    generalize BicatSquare.paste (leftUnitorNat (scalarAt s z)).mate
      (leftUnitorNat (scalarAt s z)) = K at h ⊢
    simp only [IsCompatible] at h
    generalize scalarAt s z = l at K h ⊢
    simp at h ⊢
    rw [← cancel_mono K.hom]
    simp [← cancel_mono ((leftUnitor z).counit.hom ▷ l), ← h]
  refine IsCompatible.of_comp_right (leftUnitor z).unit.symm
    (isCompatible_scalarSlide_unit s z hU) ?_
  rw [e, ← scalarNat_comp, scalarNat_eq_changeSides s (leftUnitor z).counit.symm, scalarNat_id]
  exact isCompatible_refl _

variable {a b : M}

/-- An inserted pair passes the action by the slides of both letters. -/
theorem isCompatible_coevHeadNat_scalarAt (c : unit ⟶ tensorObj a b) (z : M)
    (hU : UnitPassSplits unit unit z) (hU' : UnitPassSplits a b z) :
    IsCompatible (u := scalarAt s z)
      (v := tensorHom (𝟙 a) (tensorHom (𝟙 b) (scalarAt s z)))
      (coevHeadNat c (scalarAt s z)).symm (scalarNat s (coevHead c z)) (Iso.refl _)
      (scalarSlideTwice s a b z) := by
  let C := tensorIso (tensorId a b) (Iso.refl (scalarAt s z))
  have e₂ : BicatSquare.changeSides C (Iso.refl _) (associatorNat (𝟙 a) (𝟙 b) (scalarAt s z)) =
      (associatorNatThird a b (scalarAt s z) :
        BicatSquare (associator a b z).hom (associator a b z).hom _ _) :=
    (associatorNatThird_eq a b (scalarAt s z)).symm
  have hα : IsCompatible (u := tensorHom (tensorHom (𝟙 a) (𝟙 b)) (scalarAt s z))
      (v := tensorHom (𝟙 a) (tensorHom (𝟙 b) (scalarAt s z)))
      (associatorNat (𝟙 a) (𝟙 b) (scalarAt s z)).symm (scalarNat s (associator a b z).hom)
      (C ≪≫ scalarSlide s (tensorObj a b) z) (scalarSlideTwice s a b z) := by
    have h := (isCompatible_symm_changeSides C (Iso.refl _)
      (associatorNat (𝟙 a) (𝟙 b) (scalarAt s z))).symm
    rw [e₂] at h
    simpa using h.trans (isCompatible_scalarSlide_pair s a b z hU')
  have hq : (λ_ c ≪≫ (ρ_ c).symm ≪≫ whiskerLeftIso c (tensorId a b).symm :
        BicatSquare c c (𝟙 unit) (tensorHom (𝟙 a) (𝟙 b))) =
      BicatSquare.changeSides (Iso.refl _) (tensorId a b).symm (BicatSquare.idSides c) := by
    ext; simp
  have hc : IsCompatible (u := tensorHom (𝟙 (unit : M)) (scalarAt s z))
      (v := tensorHom (tensorHom (𝟙 a) (𝟙 b)) (scalarAt s z))
      (BicatSquare.tensor
        (λ_ c ≪≫ (ρ_ c).symm ≪≫ whiskerLeftIso c (tensorId a b).symm :
          BicatSquare c c (𝟙 unit) (tensorHom (𝟙 a) (𝟙 b)))
        (BicatSquare.id (scalarAt s z))).symm
      (scalarNat s (tensorHom c (𝟙 z))) (scalarSlide s unit z)
      (C ≪≫ scalarSlide s (tensorObj a b) z) := by
    have hI : (BicatSquare.tensor (BicatSquare.idSides c) (BicatSquare.id (scalarAt s z))).symm =
        BicatSquare.tensor (BicatSquare.id c) (scalarNat s (𝟙 z)) := by
      rw [scalarNat_id]; ext; simp
    rw [hq, ← BicatSquare.changeSides_refl (BicatSquare.id (scalarAt s z)), tensor_changeSides]
    have h := isCompatible_symm_changeSides (tensorIso (Iso.refl _) (Iso.refl (scalarAt s z)))
      (tensorIso (tensorId a b).symm (Iso.refl (scalarAt s z)))
      (BicatSquare.tensor (BicatSquare.idSides c) (BicatSquare.id (scalarAt s z)))
    rw [hI] at h
    simpa [C, tensorIso_refl, tensorIso_symm] using h.trans (scalarSlide_natural s c (𝟙 z))
  have h := (isCompatible_scalarSlide_unit_inv s z hU).comp (hc.comp hα)
  rw [← scalarNat_comp, ← scalarNat_comp, ← BicatSquare.paste_symm, ← BicatSquare.paste_symm] at h
  exact h

end Canon.SymmetricMonoidalBicategoryData
