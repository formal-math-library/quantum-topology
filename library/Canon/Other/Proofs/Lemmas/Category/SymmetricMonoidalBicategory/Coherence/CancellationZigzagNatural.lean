import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.CancellationZigzag
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SquareNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Slide

/-!
# Zigzags at the head are natural in what follows

The cells which straighten the zigzags of a pair at the head are natural in the factor that follows
the pair.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicategoricalCoherence
open BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b z z' : M}

/-- The square of identities on a 1-morphism from two objects to the unit. -/
abbrev evSquare (e : tensorObj a b ⟶ unit) :
    BicatSquare e e (tensorHom (𝟙 a) (𝟙 b)) (𝟙 (unit : M)) :=
  whiskerRightIso (tensorId a b) e ≪≫ λ_ e ≪≫ (ρ_ e).symm

/-- The square of identities on a 1-morphism from the unit to two objects. -/
abbrev coevSquare (c : unit ⟶ tensorObj a b) :
    BicatSquare c c (𝟙 (unit : M)) (tensorHom (𝟙 a) (𝟙 b)) :=
  λ_ c ≪≫ (ρ_ c).symm ≪≫ whiskerLeftIso c (tensorId a b).symm

/-- The square of identities on a 1-morphism from the unit has identity sides up to the tensor
product of identities. -/
theorem coevSquare_eq (c : unit ⟶ tensorObj a b) :
    coevSquare c =
      BicatSquare.changeSides (Iso.refl _) (tensorId a b).symm (BicatSquare.idSides c) := by
  ext
  simp [whiskerLeftIso, whiskerRightIso]

/-- The square of identities on a 1-morphism to the unit has identity sides up to the tensor
product of identities. -/
theorem evSquare_eq (e : tensorObj a b ⟶ unit) :
    evSquare e =
      BicatSquare.changeSides (tensorId a b).symm (Iso.refl _) (BicatSquare.idSides e) := by
  ext
  simp [whiskerLeftIso, whiskerRightIso]

/-- Turning an inserted pair is natural in what follows. -/
theorem coevHeadTurn_natural (c : unit ⟶ tensorObj a b) (h : z ⟶ z') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (coevHeadNat c h) (swapHeadNat (𝟙 a) (𝟙 b) h))
      (coevHeadNat (c ≫ braiding a b) h) (coevHeadTurn c z) (coevHeadTurn c z') := by
  have e : coevSquare (c ≫ braiding a b) =
      BicatSquare.paste (coevSquare c) (braidingNat (𝟙 a) (𝟙 b)) := by
    rw [coevSquare_eq, coevSquare_eq, isTransformation.braidingNat_id' a b,
      BicatSquare.paste_changeSides_idSides rfl]
  have e' : coevHeadNat (c ≫ braiding a b) h = BicatSquare.paste (leftUnitorNat h).mate
      (BicatSquare.paste (BicatSquare.tensor (coevSquare (c ≫ braiding a b)) (BicatSquare.id h))
        (associatorNat (𝟙 b) (𝟙 a) h)) := rfl
  rw [e', e]
  dsimp only [coevHeadTurn, coevHeadNat, swapHeadNat, bicategoricalIsoComp, bicategoricalIso]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, left_iso]
  repeat' with_reducible first
    | apply IsCompatible.pasteLeft
    | apply IsCompatible.pasteRight
    | exact isCompatible_compTensorRight _ _ _
    | apply IsCompatible.trans
    | exact isCompatible_refl _
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm
    | exact isCompatible_id_paste _
    | exact (isCompatible_associator_unit _ _ _).symm

/-- The zigzag at the head on the first letter is natural in what follows. -/
theorem zigzagFstHead_natural (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a)
    (h : z ⟶ z') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevHeadNat c h))
        (evHeadNat e (tensorHom (𝟙 a) h)))
      (BicatSquare.tensor
        (BicatSquare.paste (rightUnitorNat (𝟙 a))
          (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevSquare c))
            (BicatSquare.paste (associatorInvNat (𝟙 a) (𝟙 b) (𝟙 a))
              (BicatSquare.paste (BicatSquare.tensor (evSquare e) (BicatSquare.id (𝟙 a)))
                (leftUnitorNat (𝟙 a))))))
        (BicatSquare.id h))
      (zigzagFstHead e c z) (zigzagFstHead e c z') := by
  dsimp only [zigzagFstHead, coevHeadNat, evHeadNat, bicategoricalIsoComp, bicategoricalIso,
    comp₃TensorLeft, comp₅TensorRight, comp₃TensorRight, tensorLeftUnitorInv, pentagonatorMixed,
    associatorNatFirst, associatorNatSecond, WeakInverse.isoInv, WeakInverse.ofEquivalence,
    WeakInverse.tensorLeft, WeakInverse.tensorRight, WeakInverse.comp]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, left_iso, right_iso]
  repeat' with_reducible first
    | apply IsCompatible.pasteLeft
    | apply IsCompatible.symm_whiskerLeft
    | apply IsCompatible.symm_whiskerRight
    | apply IsCompatible.pasteRight
    | exact isCompatible_compTensorLeft _ _ _
    | exact (isCompatible_compTensorLeft _ _ _).symm
    | exact isCompatible_compTensorRight _ _ _
    | exact (isCompatible_compTensorRight _ _ _).symm
    | apply IsCompatible.symm_trans
    | apply IsCompatible.trans
    | exact isCompatible_refl _
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm
    | exact isCompatible_id_paste _
    | exact (isCompatible_id_paste _).symm
    | exact isCompatible_paste_id _
    | exact (isCompatible_refl _).symm
    | exact isCompatible_tensor_id _ _
    | exact (isCompatible_tensor_id _ _).symm
    | exact (isCompatible_associatorNat_squares _ _ _).symm
    | exact (isCompatible_associator_unit _ _ _).symm
    | exact (isCompatible_associator_counit _ _ _).symm
    | exact (isCompatible_leftUnitor_unit _).symm
    | exact isModification.pentagonator_natural _ _ _ _
    | exact (isModification.middleUnit_natural _ _).symm
    | exact (isModification.leftUnit_natural _ _).symm
    | apply isCompatible_tensorIso_symm
    | apply IsCompatible.symm_symm

/-- The zigzag at the head on the second letter is natural in what follows. -/
theorem zigzagSndHead_natural (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a)
    (h : z ⟶ z') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (coevHeadNat c (tensorHom (𝟙 b) h))
        (BicatSquare.tensor (BicatSquare.id (𝟙 b)) (evHeadNat e h)))
      (BicatSquare.tensor
        (BicatSquare.paste (leftUnitorNat (𝟙 b)).mate
          (BicatSquare.paste (BicatSquare.tensor (coevSquare c) (BicatSquare.id (𝟙 b)))
            (BicatSquare.paste (associatorNat (𝟙 b) (𝟙 a) (𝟙 b))
              (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 b)) (evSquare e))
                (rightUnitorNat (𝟙 b)).mate))))
        (BicatSquare.id h))
      (zigzagSndHead e c z) (zigzagSndHead e c z') := by
  refine BicatSquare.IsCompatible.symm ?_
  dsimp only [coevHeadNat, evHeadNat, bicategoricalIsoComp, bicategoricalIso,
    comp₃TensorLeft, comp₅TensorRight, comp₃TensorRight, leftUnitorInvTensor, rightUnitorInvTensor,
    pentagonatorSplit, associatorInvNatFirst, associatorNatSecond, WeakInverse.isoInv,
    WeakInverse.ofEquivalence, WeakInverse.tensorLeft, WeakInverse.tensorRight, WeakInverse.comp]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, left'_iso]
  repeat' with_reducible first
    | apply IsCompatible.pasteLeft
    | apply IsCompatible.symm_whiskerLeft
    | apply IsCompatible.symm_whiskerRight
    | apply IsCompatible.pasteRight
    | exact isCompatible_compTensorLeft _ _ _
    | exact (isCompatible_compTensorLeft _ _ _).symm
    | exact isCompatible_compTensorRight _ _ _
    | exact (isCompatible_compTensorRight _ _ _).symm
    | apply IsCompatible.symm_trans
    | apply IsCompatible.trans
    | exact isCompatible_refl _
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm
    | exact isCompatible_id_paste _
    | exact (isCompatible_id_paste _).symm
    | exact (isCompatible_paste_id _).symm
    | exact (isCompatible_refl _).symm
    | exact isCompatible_tensor_id _ _
    | exact (isCompatible_tensor_id _ _).symm
    | exact isCompatible_associatorNat_squares _ _ _
    | exact isCompatible_associator_unit _ _ _
    | exact isCompatible_associator_counit _ _ _
    | exact isCompatible_leftUnitor_unit _
    | exact isCompatible_leftUnitor_counit _
    | exact isCompatible_rightUnitor_counit _
    | exact isModification.pentagonator_natural _ _ _ _
    | exact (isModification.middleUnit_natural _ _).symm
    | exact (isModification.leftUnit_natural _ _).symm
    | apply isCompatible_tensorIso_symm
    | apply IsCompatible.symm_symm
    | apply IsCompatible.tensor

/-- A square of identities tensored with an identity. -/
theorem tensor_idSides_id {x y : M} {u : x ⟶ y} {i : x ⟶ x} {j : y ⟶ y} (p : 𝟙 x ≅ i)
    (q : 𝟙 y ≅ j) (c : M) :
    BicatSquare.tensor (BicatSquare.changeSides p q (BicatSquare.idSides u))
        (BicatSquare.id (𝟙 c)) =
      BicatSquare.changeSides ((tensorId x c).symm ≪≫ tensorIso p (Iso.refl _))
        ((tensorId y c).symm ≪≫ tensorIso q (Iso.refl _))
        (BicatSquare.idSides (tensorHom u (𝟙 c))) := by
  rw [BicatSquare.id_id, ← BicatSquare.changeSides_refl (BicatSquare.idSides (𝟙 c)),
    BicatSquare.tensor_changeSides, BicatSquare.tensor_idSides,
    BicatSquare.changeSides_changeSides]

/-- An identity tensored with a square of identities. -/
theorem tensor_id_idSides {x y : M} {u : x ⟶ y} {i : x ⟶ x} {j : y ⟶ y} (c : M)
    (p : 𝟙 x ≅ i) (q : 𝟙 y ≅ j) :
    BicatSquare.tensor (BicatSquare.id (𝟙 c))
        (BicatSquare.changeSides p q (BicatSquare.idSides u)) =
      BicatSquare.changeSides ((tensorId c x).symm ≪≫ tensorIso (Iso.refl _) p)
        ((tensorId c y).symm ≪≫ tensorIso (Iso.refl _) q)
        (BicatSquare.idSides (tensorHom (𝟙 c) u)) := by
  rw [BicatSquare.id_id, ← BicatSquare.changeSides_refl (BicatSquare.idSides (𝟙 c)),
    BicatSquare.tensor_changeSides, BicatSquare.tensor_idSides,
    BicatSquare.changeSides_changeSides]

/-- The square of identities on the zigzag of the first letter has identity sides. -/
theorem zigzagFstSquare_eq (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a) :
    BicatSquare.paste (rightUnitorNat (𝟙 a))
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevSquare c))
          (BicatSquare.paste (associatorInvNat (𝟙 a) (𝟙 b) (𝟙 a))
            (BicatSquare.paste (BicatSquare.tensor (evSquare e) (BicatSquare.id (𝟙 a)))
              (leftUnitorNat (𝟙 a))))) =
      BicatSquare.changeSides (Iso.refl _) (Iso.refl _)
        (BicatSquare.idSides (zigzagFst e c)) := by
  have hT := isTransformation (B := M)
  rw [coevSquare_eq, evSquare_eq, tensor_id_idSides, tensor_idSides_id, hT.rightUnitorNat_id',
    hT.leftUnitorNat_id']
  simp only [associatorInvNat]
  rw [hT.associatorNat_id', BicatSquare.mate_changeSides, BicatSquare.mate_idSides]
  iterate 4 rw [BicatSquare.paste_changeSides_idSides
    (by first | rfl | simp only [tensorIso_refl, Iso.trans_refl])]

/-- The square of identities on the zigzag of the second letter has identity sides. -/
theorem zigzagSndSquare_eq (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a) :
    BicatSquare.paste (leftUnitorNat (𝟙 b)).mate
        (BicatSquare.paste (BicatSquare.tensor (coevSquare c) (BicatSquare.id (𝟙 b)))
          (BicatSquare.paste (associatorNat (𝟙 b) (𝟙 a) (𝟙 b))
            (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 b)) (evSquare e))
              (rightUnitorNat (𝟙 b)).mate))) =
      BicatSquare.changeSides (Iso.refl _) (Iso.refl _)
        (BicatSquare.idSides (zigzagSnd e c)) := by
  have hT := isTransformation (B := M)
  rw [coevSquare_eq, evSquare_eq, tensor_id_idSides, tensor_idSides_id, hT.rightUnitorNat_id',
    hT.leftUnitorNat_id', hT.associatorNat_id', BicatSquare.mate_changeSides,
    BicatSquare.mate_idSides, BicatSquare.mate_changeSides, BicatSquare.mate_idSides]
  iterate 4 rw [BicatSquare.paste_changeSides_idSides
    (by first | rfl | simp only [tensorIso_refl, Iso.trans_refl])]

variable {e : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj a b}

/-- The straightened zigzag on the first letter is natural in what follows. -/
theorem cuspFstHead_natural (φ : zigzagFst e (c ≫ braiding a b) ≅ 𝟙 a) (h : z ⟶ z') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevHeadNat c h))
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 a) (𝟙 b) h))
          (evHeadNat e (tensorHom (𝟙 a) h))))
      (BicatSquare.id (tensorHom (𝟙 a) h)) (cuspFstHead φ z) (cuspFstHead φ z') := by
  have hφ := BicatSquare.isCompatible_changeSides_idSides (p := Iso.refl _) (q := Iso.refl _) φ
  rw [← zigzagFstSquare_eq, BicatSquare.changeSides_refl (BicatSquare.idSides (𝟙 a)),
    ← BicatSquare.id_id] at hφ
  exact (BicatSquare.isCompatible_paste_assoc _ _ _).symm.trans
    ((((isCompatible_compTensorLeft _ _ _).trans
      ((BicatSquare.isCompatible_refl _).tensor (coevHeadTurn_natural c h))).pasteRight _).trans
        ((zigzagFstHead_natural e (c ≫ braiding a b) h).trans
          ((hφ.tensor (BicatSquare.isCompatible_refl _)).trans
            (BicatSquare.isCompatible_tensor_id _ _))))

/-- The straightened zigzag on the second letter is natural in what follows. -/
theorem cuspSndHead_natural (φ : zigzagSnd e (c ≫ braiding a b) ≅ 𝟙 b) (h : z ⟶ z') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (coevHeadNat c (tensorHom (𝟙 b) h))
        (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 b) (tensorHom (𝟙 b) h))
          (BicatSquare.tensor (BicatSquare.id (𝟙 b)) (evHeadNat e h))))
      (BicatSquare.id (tensorHom (𝟙 b) h)) (cuspSndHead φ z) (cuspSndHead φ z') := by
  have hφ := BicatSquare.isCompatible_changeSides_idSides (p := Iso.refl _) (q := Iso.refl _) φ
  rw [← zigzagSndSquare_eq, BicatSquare.changeSides_refl (BicatSquare.idSides (𝟙 b)),
    ← BicatSquare.id_id] at hφ
  exact (BicatSquare.isCompatible_paste_assoc _ _ _).symm.trans
    (((coevHeadTurn_natural c _).pasteRight _).trans
      ((zigzagSndHead_natural e (c ≫ braiding a b) h).trans
        ((hφ.tensor (BicatSquare.isCompatible_refl _)).trans
          (BicatSquare.isCompatible_tensor_id _ _))))

end Canon.SymmetricMonoidalBicategoryData
