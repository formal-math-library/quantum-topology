import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.TransportNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ReadingCells
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.StructureCubes
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowSlideNatural

/-!
# The cells between readings commute with squares

The rebracketing and unit cells of readings commute with squares on the readings.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {x x' y y' z z' L L' M₁ M₁' M₂ M₂' N N' : B} {f : x ⟶ x'} {g : y ⟶ y'} {h : z ⟶ z'}
  {k : L ⟶ L'} {p : M₁ ⟶ M₁'} {q : M₂ ⟶ M₂'} {r : N ⟶ N'} {Kz : tensorObj z L ⟶ M₁}
  {Kz' : tensorObj z' L' ⟶ M₁'} {Ky : tensorObj y M₁ ⟶ M₂} {Ky' : tensorObj y' M₁' ⟶ M₂'}
  {Kx : tensorObj x M₂ ⟶ N} {Kx' : tensorObj x' M₂' ⟶ N'}

/-- The rebracketing of readings commutes with squares on the readings. -/
theorem isCompatible_rebracketIso (sz : BicatSquare Kz Kz' (tensorHom h k) p)
    (sy : BicatSquare Ky Ky' (tensorHom g p) q) (sx : BicatSquare Kx Kx' (tensorHom f q) r) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (associatorNat f g h) (BicatSquare.id k))
        (BicatSquare.paste (associatorNat f (tensorHom g h) k)
          (BicatSquare.paste
            (BicatSquare.tensor (BicatSquare.id f)
              (BicatSquare.paste (associatorNat g h k)
                (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id g) sz) sy)))
            sx)))
      (BicatSquare.paste (associatorNat (tensorHom f g) h k)
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (tensorHom f g)) sz)
          (BicatSquare.paste (associatorNat f g p)
            (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) sy) sx))))
      (rebracketIso Kz Ky Kx) (rebracketIso Kz' Ky' Kx') := by
  let A := BicatSquare.tensor (associatorNat f g h) (BicatSquare.id k)
  let C := associatorNat f (tensorHom g h) k
  let S := BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) sy) sx
  let D := BicatSquare.tensor (BicatSquare.id f) (BicatSquare.tensor (BicatSquare.id g) sz)
  have third : IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (tensorHom f g)) sz)
        (associatorNat f g p))
      (BicatSquare.paste (associatorNat f g (tensorHom h k)) D)
      (associatorNatThird x y Kz) (associatorNatThird x' y' Kz') :=
    (((isCompatible_tensor_id f g).symm.tensor (isCompatible_refl sz)).pasteRight
      (associatorNat f g p)).trans
      (isCompatible_associatorNat_squares (BicatSquare.id f) (BicatSquare.id g) sz)
  refine (((((isCompatible_comp₃TensorLeft f (associatorNat g h k)
      (BicatSquare.tensor (BicatSquare.id g) sz) sy).symm.pasteRight sx).pasteLeft C).pasteLeft
        A).trans
    (IsCompatible.trans ?_
      (((isModification.pentagonator_natural f g h k).pasteRight
          (BicatSquare.paste D S)).trans
        (IsCompatible.trans ?_
          (((third.symm.pasteRight S).pasteLeft (associatorNat (tensorHom f g) h k)).trans
            (IsCompatible.trans ?_ (isCompatible_refl _)))))) :)
  all_goals
    (try dsimp only [A, C, D, S])
    simp only [BicatSquare.IsCompatible]
    dsimp [whiskerLeftIso, whiskerRightIso, BicategoricalCoherence.iso]
    bicategory

/-- The reading of a left unit commutes with squares on the readings. -/
theorem isCompatible_leftUnitIso (sx : BicatSquare Kx Kx' (tensorHom f q) r) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (leftUnitorNat f) (BicatSquare.id q)) sx)
      (BicatSquare.paste (associatorNat (𝟙 unit) f q)
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 unit)) sx) (leftUnitorNat r)))
      (leftUnitIso Kx) (leftUnitIso Kx') := by
  exact ((isModification.leftUnit_natural f q).pasteRight sx).trans
    ((isCompatible_paste_assoc (associatorNat (𝟙 unit) f q) (leftUnitorNat (tensorHom f q))
      sx).trans ((isCompatible_leftUnitorNat_squares sx).symm.pasteLeft _))

/-- The reading of a right unit commutes with squares on the readings. -/
theorem isCompatible_rightUnitIso (sx : BicatSquare Kx Kx' (tensorHom f q) r) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (rightUnitorNat f) (BicatSquare.id q))
        (BicatSquare.paste (associatorNat f (𝟙 unit) q)
          (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (leftUnitorNat q)) sx)))
      sx (rightUnitIso Kx) (rightUnitIso Kx') := by
  exact ((isCompatible_paste_assoc (associatorNat f (𝟙 unit) q)
      (BicatSquare.tensor (BicatSquare.id f) (leftUnitorNat q)) sx).symm.pasteLeft _).trans
    ((isCompatible_paste_assoc (BicatSquare.tensor (rightUnitorNat f) (BicatSquare.id q))
      (BicatSquare.paste (associatorNat f (𝟙 unit) q)
        (BicatSquare.tensor (BicatSquare.id f) (leftUnitorNat q))) sx).symm.trans
      (((isModification.middleUnit_natural f q).pasteRight sx).trans (isCompatible_id_paste sx)))

end Canon.SymmetricMonoidalBicategoryData
