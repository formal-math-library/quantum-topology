import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidTransport
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.OneVariable
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.TensorOverComposites
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.UnitCubes

/-!
# Naturality of the associator and of the pentagonator over an object

The squares of the associator lie over an object when the 1-morphisms that they connect do, and
so does the pentagonator at a 1-morphism in one of its variables.

## Main results

* `isOver_associatorNatFirst`, `isOver_associatorNatSecond`: the squares of the associator.
* `isOver_pentagonator_first`, `isOver_pentagonator_second`: the pentagonator.
* `isOver_associatorNatThird_middle`: the middle unit 2-cells.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory HomFunctor

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The associator squares in the first variable lie over an object with their 1-morphisms. -/
theorem isOver_associatorNatFirst {p q x : M} {h : p ⟶ q} {X : q ⟶ x} {Y : p ⟶ x}
    (m : h ≫ X ≅ Y) (c d : M) :
    BicatOver.IsOver (associatorNatFirst h c d).hom
      (BicatOver.comp
        (BicatOver.postComp (BicatOver.tensorRight (BicatOver.tensorRight m c) d)
          (associator x c d).hom)
        (associatorNatFirst X c d).symm)
      (BicatOver.comp (associatorNatFirst Y c d).symm
        (BicatOver.tensorRight m (tensorObj c d))) := by
  refine BicatOver.isOver_square (αp := (associator p c d).hom) (αq := (associator q c d).hom)
    (αx := (associator x c d).hom) (S := associatorNatFirst h c d) (T := associatorNatFirst X c d)
    (W := associatorNatFirst Y c d) ?_
  have k := (associatorNatFirst_comp h X c d).trans (associatorNatFirst_natural m.hom c d)
  convert k using 1
  all_goals
    simp
    repeat erw [← tensorHom₂_comp]
    simp
  erw [← tensor.map₂_comp]
  simp

/-- The associator squares in the second variable lie over an object with their 1-morphisms. -/
theorem isOver_associatorNatSecond (a : M) {p q x : M} {h : p ⟶ q} {X : q ⟶ x} {Y : p ⟶ x}
    (m : h ≫ X ≅ Y) (d : M) :
    BicatOver.IsOver (associatorNatSecond a h d).hom
      (BicatOver.comp
        (BicatOver.postComp (BicatOver.tensorRight (BicatOver.tensorLeft a m) d)
          (associator a x d).hom)
        (associatorNatSecond a X d).symm)
      (BicatOver.comp (associatorNatSecond a Y d).symm
        (BicatOver.tensorLeft a (BicatOver.tensorRight m d))) := by
  refine BicatOver.isOver_square (αp := (associator a p d).hom) (αq := (associator a q d).hom)
    (αx := (associator a x d).hom) (S := associatorNatSecond a h d)
    (T := associatorNatSecond a X d) (W := associatorNatSecond a Y d) ?_
  have h₁ := BicatSquare.isNatural_changeSides
    ((associatorNat (𝟙 a) h (𝟙 d)).comp (associatorNat (𝟙 a) X (𝟙 d)))
    (tensorComp (tensorHom (𝟙 a) h) (𝟙 d) (tensorHom (𝟙 a) X) (𝟙 d) ≪≫
      tensorIso (tensorComp (𝟙 a) h (𝟙 a) X) (Iso.refl _))
    (tensorComp (𝟙 a) (tensorHom h (𝟙 d)) (𝟙 a) (tensorHom X (𝟙 d)) ≪≫
      tensorIso (Iso.refl _) (tensorComp h (𝟙 d) X (𝟙 d)))
  rw [← isTransformation.associatorNat_comp'] at h₁
  have h₂ : BicatSquare.IsNatural _ _ _ _ :=
    isTransformation.associatorNat_natural (λ_ (𝟙 a)).hom m.hom (λ_ (𝟙 d)).hom
  convert h₁.trans h₂ using 1
  all_goals
    simp
    repeat erw [← tensorHom₂_comp]
    simp

/-- A square tensored on the right, transposed, as a cell over an object. -/
theorem tensor_id_symm_eq {p p' q q' : M} {u : p ⟶ q} {v : p' ⟶ q'} {f : p ⟶ p'} {g : q ⟶ q'}
    (s : BicatSquare u v f g) (d : M) :
    (BicatSquare.tensor s (BicatSquare.id (𝟙 d))).symm =
      BicatOver.tensorRight s.symm d ≪≫ (compTensorRight f v d).symm := by
  ext
  simp
  erw [← reassoc_of% (tensorHom₂_comp _ _ _ _)]
  simp

/-- A square tensored on the left, transposed, as a cell over an object. -/
theorem id_tensor_symm_eq {p p' q q' : M} {u : p ⟶ q} {v : p' ⟶ q'} {f : p ⟶ p'} {g : q ⟶ q'}
    (a : M) (s : BicatSquare u v f g) :
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) s).symm =
      BicatOver.tensorLeft a s.symm ≪≫ (compTensorLeft a f v).symm := by
  ext
  simp
  erw [← reassoc_of% (tensorHom₂_comp _ _ _ _)]
  simp

/-- The pentagonator at a 1-morphism in its second variable lies over the pentagon at its
target. -/
theorem isOver_pentagonator_second (a : M) {p q : M} (β : p ⟶ q) (c d : M) :
    BicatOver.IsOver (pentagonator a p c d).hom
      (BicatOver.comp
        (BicatOver.postComp (BicatOver.tensorRight (associatorNatSecond a β c).symm d ≪≫
            (compTensorRight _ _ d).symm)
          ((associator a (tensorObj q c) d).hom ≫ tensorHom (𝟙 a) (associator q c d).hom) ≪≫
          α_ _ _ _)
        (BicatOver.comp
          (BicatOver.postComp (associatorNatSecond a (tensorHom β (𝟙 c)) d).symm
            (tensorHom (𝟙 a) (associator q c d).hom) ≪≫ α_ _ _ _)
          (BicatOver.tensorLeft a (associatorNatFirst β c d).symm ≪≫
            (compTensorLeft a _ _).symm)))
      (BicatOver.comp
        (BicatOver.postComp (associatorNatFirst (tensorHom (𝟙 a) β) c d).symm
            (associator a q (tensorObj c d)).hom ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (pentagonator a q c d).symm)
        (associatorNatSecond a β (tensorObj c d)).symm) := by
  have h := BicatOver.isOver_of_isCompatible (pentagonator_natural_second a β c d)
  rw [BicatOver.paste_symm_eq, BicatOver.paste_symm_eq, BicatOver.paste_symm_eq,
    tensor_id_symm_eq, id_tensor_symm_eq, BicatOver.comp_trans] at h
  simpa only [Iso.trans_assoc] using h

/-- The pentagonator at a 1-morphism in its first variable lies over the pentagon at its
target. -/
theorem isOver_pentagonator_first {p q : M} (β : p ⟶ q) (b c d : M) :
    BicatOver.IsOver (pentagonator p b c d).hom
      (BicatOver.comp
        (BicatOver.postComp (BicatOver.tensorRight (associatorNatFirst β b c).symm d ≪≫
            (compTensorRight _ _ d).symm)
          ((associator q (tensorObj b c) d).hom ≫ tensorHom (𝟙 q) (associator b c d).hom) ≪≫
          α_ _ _ _)
        (BicatOver.comp
          (BicatOver.postComp (associatorNatFirst β (tensorObj b c) d).symm
            (tensorHom (𝟙 q) (associator b c d).hom) ≪≫ α_ _ _ _)
          (interchange β (associator b c d).hom).symm))
      (BicatOver.comp
        (BicatOver.postComp (associatorNatFirst (tensorHom β (𝟙 b)) c d).symm
            (associator q b (tensorObj c d)).hom ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (pentagonator q b c d).symm)
        (associatorNatFirst β b (tensorObj c d)).symm) := by
  have h := BicatOver.isOver_of_isCompatible (pentagonator_natural_first β b c d)
  rw [BicatOver.paste_symm_eq, BicatOver.paste_symm_eq, BicatOver.paste_symm_eq,
    tensor_id_symm_eq, BicatOver.comp_trans] at h
  simpa only [Iso.trans_assoc] using h

/-- The inverse right unitor tensored on the right is natural. -/
theorem rightUnitorInvTensor_natural {a a' b b' : M} (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare.IsCompatible (BicatSquare.tensor (rightUnitorNat f).mate (BicatSquare.id g))
      (BicatSquare.paste (associatorNat f (𝟙 unit) g)
        (BicatSquare.tensor (BicatSquare.id f) (leftUnitorNat g)))
      (rightUnitorInvTensor a b) (rightUnitorInvTensor a' b') := by
  let S := BicatSquare.tensor (rightUnitorNat f).mate (BicatSquare.id g)
  let R := BicatSquare.paste (associatorNat f (𝟙 unit) g)
    (BicatSquare.tensor (BicatSquare.id f) (leftUnitorNat g))
  refine ((BicatSquare.isCompatible_paste_id S).symm.trans
    (((isModification.middleUnit_natural f g).symm.pasteLeft S).trans
      (BicatSquare.IsCompatible.trans ?_
        (((isCompatible_mate_paste_tensorRight (rightUnitorNat f) g).pasteRight R).trans
          ?_))) :)
  all_goals
    (try dsimp only [S, R])
    simp only [BicatSquare.IsCompatible]
    dsimp [whiskerLeftIso, whiskerRightIso, BicategoricalCoherence.iso]
    bicategory

/-- A square of the middle unit 2-cells lies over an object. -/
theorem isOver_associatorNatThird_middle (a : M) {x y : M} (h : x ⟶ y) :
    BicatOver.IsOver (associatorNatThird a unit h).hom
      (BicatOver.comp (interchange (rightUnitor a).inv h).symm (middleUnitOver a y))
      (BicatOver.comp (BicatOver.postComp (middleUnitOver a x) (tensorHom (𝟙 a) h))
        (BicatOver.tensorLeft a (leftUnitorNat h) ≪≫ (compTensorLeft a _ _).symm)) := by
  have k := (rightUnitorInvTensor_natural (𝟙 a) h).changeSides
    (tensorIso (tensorId a unit) (Iso.refl h)) (Iso.refl (tensorHom (𝟙 a) h))
  have eS : BicatSquare.changeSides (tensorIso (tensorId a unit) (Iso.refl h)) (Iso.refl _)
      (BicatSquare.tensor (rightUnitorNat (𝟙 a)).mate (BicatSquare.id h)) =
      (interchange (rightUnitor a).inv h).symm := by
    rw [isTransformation.rightUnitorNat_id', BicatSquare.mate_changeSides, BicatSquare.mate_idSides,
      ← BicatSquare.changeSides_refl (BicatSquare.id h), BicatSquare.tensor_changeSides,
      BicatSquare.changeSides_changeSides]
    ext
    simp
    rw [← comp_whiskerRight_assoc]
    erw [← tensor.map₂_comp]
    simp
    erw [tensor.map₂_id, tensor.map₂_id]
    simp
  have eT : BicatSquare.tensor (BicatSquare.id (𝟙 a)) (leftUnitorNat h) =
      BicatOver.tensorLeft a (leftUnitorNat h) ≪≫ (compTensorLeft a _ _).symm := by
    ext
    simp
    erw [← reassoc_of% (tensorHom₂_comp _ _ _ _)]
    simp
  rw [eS, eT] at k
  simp only [BicatSquare.IsCompatible] at k
  simp only [BicatOver.IsOver]
  generalize BicatOver.tensorLeft a (leftUnitorNat h) ≪≫ (compTensorLeft a _ _).symm = T at k ⊢
  simp only [middleUnitOver]
  generalize interchange (rightUnitor a).inv h = I at k ⊢
  generalize rightUnitorInvTensor a x = mx, rightUnitorInvTensor a y = my at k ⊢
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc] at k ⊢
  rw [← cancel_mono (mx.hom ▷ tensorHom (𝟙 a) h)]
  simp only [Category.assoc]
  rw [← k]
  simp

end Canon.SymmetricMonoidalBicategoryData
