import Canon.Other.Proofs.Lemmas.Category.Bicategory.MiddleCancel
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ScalarPassage
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SquareNatural

/-!
# A circle reads as the action of the composite of its elbows

An inserted and removed pair is the action of the composite of the two elbows, naturally in the
factor that follows.

## Main definitions

* `circleScalarIso`: a circle as an action.

## Main results

* `isCompatible_paste_elbowNat`: the reading is natural.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}

/-- A pair inserted and removed is the action of their composite. -/
abbrev circleScalarIso (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj a b) (z : M) :
    coevHead c z ≫ evHead e z ≅ scalarAt (c ≫ e) z :=
  cancelMiddle (leftUnitor z).inv (tensorHom c (𝟙 z)) (associator a b z).unit
      (tensorHom e (𝟙 z)) (leftUnitor z).hom ≪≫
    whiskerLeftIso _ (whiskerRightIso (compTensorRight c e z) _)

/-- The elbows pass what follows as the action does. -/
theorem isCompatible_paste_elbowNat (e : tensorObj a b ⟶ unit)
    (c : unit ⟶ tensorObj a b) {z z' : M} (h : z ⟶ z') :
    IsCompatible (u := coevHead c z ≫ evHead e z) (v := coevHead c z' ≫ evHead e z')
      (BicatSquare.paste (coevHeadNat c h) (evHeadNat e h)) (scalarNat (c ≫ e) h)
      (circleScalarIso e c z) (circleScalarIso e c z') := by
  have hs : BicatSquare.paste
        (λ_ c ≪≫ (ρ_ c).symm ≪≫ whiskerLeftIso c (tensorId a b).symm :
          BicatSquare c c (𝟙 unit) (tensorHom (𝟙 a) (𝟙 b)))
        (whiskerRightIso (tensorId a b) e ≪≫ λ_ e ≪≫ (ρ_ e).symm : BicatSquare e e _ (𝟙 unit)) =
      BicatSquare.idSides (c ≫ e) := by
    ext
    dsimp [BicatSquare.paste, BicatSquare.idSides, whiskerLeftIso, whiskerRightIso]
    simp
  have hc : BicatSquare.IsCompatible _
      (BicatSquare.tensor (BicatSquare.idSides (c ≫ e)) (BicatSquare.id h))
      (compTensorRight c e z) (compTensorRight c e z') :=
    (congrArg (fun s => BicatSquare.tensor s (BicatSquare.id h)) hs).subst
      (motive := fun t => BicatSquare.IsCompatible _ t (compTensorRight c e z)
        (compTensorRight c e z'))
      (isCompatible_compTensorRight _ _ h)
  dsimp only [circleScalarIso, cancelMiddle, scalarNat]
  dsimp only [coevHeadNat, evHeadNat]
  repeat' with_reducible first
    | exact hc
    | apply BicatSquare.IsCompatible.pasteLeft
    | apply BicatSquare.IsCompatible.pasteRight
    | apply BicatSquare.IsCompatible.trans
    | exact (isCompatible_associator_unit _ _ _).symm
    | exact BicatSquare.isCompatible_id_paste _
    | exact BicatSquare.isCompatible_paste_assoc _ _ _
    | exact (BicatSquare.isCompatible_paste_assoc _ _ _).symm

end Canon.SymmetricMonoidalBicategoryData
