import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Homomorphism
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-!
# Symmetric monoidal transformations and modifications

A transformation of symmetric monoidal homomorphisms is a strong transformation with 2-cells `Π`
and `M` comparing it with the two comparison equivalences, subject to four equations, each saying
that two pasted squares are compatible with a structure 2-cell of the homomorphisms. A
modification of such transformations is a modification compatible with `Π` and `M`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategoryData C]

/-- The data of a symmetric monoidal transformation: a strong transformation `θ`, an invertible
modification `Π` and an invertible 2-cell `M`. The equations between them are those of
`SymmetricMonoidalTransformation`.

-/
structure SymmetricMonoidalTransformationData (H K : SymmetricMonoidalHomomorphismData B C)
    extends Pseudofunctor.StrongTrans H.toPseudofunctor K.toPseudofunctor where
  /-- The 2-cell `Π`. -/
  tensorCell (a b : B) :
    BicatSquare (H.tensorComparison a b).hom (K.tensorComparison a b).hom (tensorHom (app a) (app
        b))
      (app (tensorObj a b))
  /-- The 2-cell `M`. -/
  unitCell : H.unitComparison.hom ≫ app unit ≅ K.unitComparison.hom
  /-- The 2-cells `Π` form a modification. -/
  tensorCell_natural : ∀ {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (naturality f) (naturality g))
        (K.tensorComparisonNat f g))
      (BicatSquare.paste (H.tensorComparisonNat f g) (naturality (tensorHom f g)))
      (tensorCell a b) (tensorCell a' b')

namespace SymmetricMonoidalTransformationData

variable {H K : SymmetricMonoidalHomomorphismData B C}
  (θ : SymmetricMonoidalTransformationData H K)

/-- The 2-cell `M` as a square over the identity of the unit. -/
abbrev unitSquare :
    BicatSquare H.unitComparison.hom K.unitComparison.hom (𝟙 unit) (θ.app unit) :=
  λ_ _ ≪≫ θ.unitCell.symm

/-- The equation (MBTA1): `Π` and `θ` are compatible with `ω`. -/
def MBTA1 (a b c : B) : Prop :=
  BicatSquare.IsCompatible
    (BicatSquare.paste (associatorNat (θ.app a) (θ.app b) (θ.app c))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (θ.app a)) (θ.tensorCell b c))
        (θ.tensorCell a (tensorObj b c))))
    (BicatSquare.paste (BicatSquare.tensor (θ.tensorCell a b) (BicatSquare.id (θ.app c)))
      (BicatSquare.paste (θ.tensorCell (tensorObj a b) c) (θ.naturality (associator a b
          c).hom).symm))
    (H.associativityCell a b c) (K.associativityCell a b c)

/-- The equation (MBTA2): `Π`, `M` and `θ` are compatible with `γ`. -/
def MBTA2 (a : B) : Prop :=
  BicatSquare.IsCompatible
    (BicatSquare.paste (BicatSquare.tensor θ.unitSquare (BicatSquare.id (θ.app a)))
      (BicatSquare.paste (θ.tensorCell unit a) (θ.naturality (leftUnitor a).hom).symm))
    (leftUnitorNat (θ.app a))
    (H.leftUnitCell a) (K.leftUnitCell a)

/-- The equation (MBTA3): `Π`, `M` and `θ` are compatible with `δ`. -/
def MBTA3 (a : B) : Prop :=
  BicatSquare.IsCompatible (θ.naturality (rightUnitor a).hom).symm
    (BicatSquare.paste (rightUnitorNat (θ.app a))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (θ.app a)) θ.unitSquare)
        (θ.tensorCell a unit)))
    (H.rightUnitCell a) (K.rightUnitCell a)

/-- The equation (BTA1): `Π` and `θ` are compatible with `u`. -/
def BTA1 (a b : B) : Prop :=
  BicatSquare.IsCompatible
    (BicatSquare.paste (θ.tensorCell a b) (θ.naturality (braiding a b)).symm)
    (BicatSquare.paste (braidingNat (θ.app a) (θ.app b)) (θ.tensorCell b a))
    (H.braidingCell a b) (K.braidingCell a b)

end SymmetricMonoidalTransformationData

open SymmetricMonoidalTransformationData in
/-- A symmetric monoidal transformation: transformation data satisfying the equations (MBTA1),
(MBTA2), (MBTA3) and (BTA1).


-/
structure SymmetricMonoidalTransformation (H K : SymmetricMonoidalHomomorphism B C) extends
    SymmetricMonoidalTransformationData H.toSymmetricMonoidalHomomorphismData
      K.toSymmetricMonoidalHomomorphismData where
  /-- The equation (MBTA1). -/
  mbta1 : ∀ a b c : B, MBTA1 toSymmetricMonoidalTransformationData a b c
  /-- The equation (MBTA2). -/
  mbta2 : ∀ a : B, MBTA2 toSymmetricMonoidalTransformationData a
  /-- The equation (MBTA3). -/
  mbta3 : ∀ a : B, MBTA3 toSymmetricMonoidalTransformationData a
  /-- The equation (BTA1). -/
  bta1 : ∀ a b : B, BTA1 toSymmetricMonoidalTransformationData a b

/-- A symmetric monoidal modification: a modification compatible with the 2-cells `Π` and `M` of
its source and target.

-/
@[ext]
structure SymmetricMonoidalModification {H K : SymmetricMonoidalHomomorphism B C}
    (θ θ' : SymmetricMonoidalTransformation H K) extends
    Pseudofunctor.StrongTrans.Modification θ.toStrongTrans θ'.toStrongTrans where
  /-- Compatibility with `Π`. -/
  tensorCell_compatible : ∀ a b : B,
    (θ.tensorCell a b).hom ≫ (H.tensorComparison a b).hom ◁ app (tensorObj a b) =
      (tensorHom₂ (app a) (app b)) ▷ (K.tensorComparison a b).hom ≫ (θ'.tensorCell a b).hom
  /-- Compatibility with `M`. -/
  unitCell_compatible :
    θ.unitCell.hom = H.unitComparison.hom ◁ app unit ≫ θ'.unitCell.hom

end Canon
