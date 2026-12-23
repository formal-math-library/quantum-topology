import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Transformation
import Canon.Other.Proofs.Lemmas.Category.TensorSquare
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# Composition of symmetric monoidal transformations

The data of symmetric monoidal transformations have identities and composites: the squares are
pasted, and the comparison cells `Π` and `M` of a composite are pasted from those of the factors.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
open scoped Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

section

variable {F G K : B ⥤ᵖ C}

omit [SymmetricMonoidalBicategoryData B] in
/-- The squares of a composite strong transformation are pasted from those of the factors. -/
theorem strongTrans_comp_naturality (η : F.StrongTrans G) (θ : G.StrongTrans K) {a b : B}
    (f : a ⟶ b) :
    (η.vcomp θ).naturality f = BicatSquare.paste (η.naturality f) (θ.naturality f) := by
  ext; simp [Pseudofunctor.StrongTrans.vcomp, whiskerLeftIso, whiskerRightIso]; rfl

end

namespace SymmetricMonoidalTransformationData

variable [SymmetricMonoidalBicategoryData C] {H K L : SymmetricMonoidalHomomorphismData B C}

/-- The identity symmetric monoidal transformation data. -/
def id (H : SymmetricMonoidalHomomorphismData B C) : SymmetricMonoidalTransformationData H H where
  app a := 𝟙 (H.obj a)
  naturality f := BicatSquare.id (H.map f)
  naturality_naturality η := (𝟙 H.toPseudofunctor : _ ⟶ _).naturality_naturality η
  naturality_id a := (𝟙 H.toPseudofunctor : _ ⟶ _).naturality_id a
  naturality_comp f g := (𝟙 H.toPseudofunctor : _ ⟶ _).naturality_comp f g
  tensorCell a b :=
    BicatSquare.changeSides (tensorId (H.obj a) (H.obj b)).symm (Iso.refl _)
      (BicatSquare.idSides (H.tensorComparison a b).hom)
  unitCell := ρ_ _
  tensorCell_natural {a a' b b'} f g := by
    have key := ((BicatSquare.isCompatible_tensor_id (H.map f) (H.map g)).paste
      (BicatSquare.isCompatible_refl (H.tensorComparisonNat f g))).trans
      ((BicatSquare.isCompatible_id_paste (H.tensorComparisonNat f g)).trans
        (BicatSquare.isCompatible_paste_id (H.tensorComparisonNat f g)).symm)
    convert key using 1 <;>
    · ext
      simp

/-- The composite of transformations `θ : H → K` and `θ' : K → L` with cells `Π` and `M`: the
composite of the underlying transformations, with `Π` the pasting of the two squares and `M` that
of the two triangles. -/
def comp (θ : SymmetricMonoidalTransformationData H K)
    (θ' : SymmetricMonoidalTransformationData K L) : SymmetricMonoidalTransformationData H L where
  app a := θ.app a ≫ θ'.app a
  naturality f := BicatSquare.paste (θ.naturality f) (θ'.naturality f)
  naturality_naturality η := by
    rw [← strongTrans_comp_naturality, ← strongTrans_comp_naturality]
    exact (θ.toStrongTrans.vcomp θ'.toStrongTrans).naturality_naturality η
  naturality_id a := by
    rw [← strongTrans_comp_naturality]
    exact (θ.toStrongTrans.vcomp θ'.toStrongTrans).naturality_id a
  naturality_comp f g := by
    rw [← strongTrans_comp_naturality, ← strongTrans_comp_naturality, ← strongTrans_comp_naturality]
    exact (θ.toStrongTrans.vcomp θ'.toStrongTrans).naturality_comp f g
  tensorCell a b :=
    BicatSquare.changeSides (tensorComp (θ.app a) (θ.app b) (θ'.app a) (θ'.app b)) (Iso.refl _)
      (BicatSquare.comp (θ.tensorCell a b) (θ'.tensorCell a b))
  unitCell := (α_ _ _ _).symm ≪≫ whiskerRightIso θ.unitCell _ ≪≫ θ'.unitCell
  tensorCell_natural {a a' b b'} f g := by
    have key := ((((BicatSquare.isCompatible_tensor_paste (θ.naturality f) (θ'.naturality f)
      (θ.naturality g) (θ'.naturality g)).paste
        (BicatSquare.isCompatible_refl (L.tensorComparisonNat f g))).trans
      (BicatSquare.isCompatible_paste_assoc _ _ _)).trans
      ((BicatSquare.isCompatible_refl (BicatSquare.tensor (θ.naturality f) (θ.naturality g))).paste
        (θ'.tensorCell_natural f g))).trans
      (((BicatSquare.isCompatible_paste_assoc (BicatSquare.tensor (θ.naturality f) (θ.naturality g))
        (K.tensorComparisonNat f g) (θ'.naturality (tensorHom f g))).symm).trans
      (((θ.tensorCell_natural f g).paste (BicatSquare.isCompatible_refl (θ'.naturality (tensorHom f g)))).trans
        (BicatSquare.isCompatible_paste_assoc _ _ _)))
    convert key using 1 <;>
    · ext
      simp

end SymmetricMonoidalTransformationData

end Canon
