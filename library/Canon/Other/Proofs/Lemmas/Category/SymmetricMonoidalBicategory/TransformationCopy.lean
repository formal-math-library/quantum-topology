import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.FunctorBicategory
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Solve
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.StructureNaturality

/-!
# Transformations with changed components

Invertible 2-cells from the components of a symmetric monoidal transformation to other 1-morphisms
carry the transformation to one with these components, to which it is isomorphic by them.

## Main definitions

* `SymmetricMonoidalTransformation.copy`: the transformation with changed components.
* `SymmetricMonoidalTransformation.copyIso`: its isomorphism with the given one.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

section

variable {B : Type u₂} [Bicategory.{w₂, v₂} B] {a a' b b' : B} {u u' : a ⟶ b} {v v' : a' ⟶ b'}
  {f f' : a ⟶ a'} {g g' : b ⟶ b'}

/-- Compatibility of squares passes to squares natural with them along invertible 2-cells. -/
theorem BicatSquare.IsCompatible.of_isNatural {s : BicatSquare u v f g}
    {t : BicatSquare u' v' f g} {s' : BicatSquare u v f' g'} {t' : BicatSquare u' v' f' g'}
    {p : u ≅ u'} {q : v ≅ v'} {α : f ≅ f'} {β : g ≅ g'} (h : BicatSquare.IsCompatible s t p q)
    (hs : BicatSquare.IsNatural s s' α.hom β.hom) (ht : BicatSquare.IsNatural t t' α.hom β.hom) :
    BicatSquare.IsCompatible s' t' p q := by
  simp only [BicatSquare.IsNatural, BicatSquare.IsCompatible] at *
  rw [← cancel_epi (α.hom ▷ v), ← whisker_exchange_assoc, ht, reassoc_of% h, reassoc_of% hs,
    whisker_exchange]

end

namespace SymmetricMonoidalTransformation

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategory C]
  {H K : SymmetricMonoidalHomomorphism B C} (θ : SymmetricMonoidalTransformation H K)
  {φ : ∀ a, H.obj a ⟶ K.obj a} (β : ∀ a, θ.app a ≅ φ a)

/-- The changed naturality square. -/
abbrev copyNaturality {a b : B} (f : a ⟶ b) : BicatSquare (φ a) (φ b) (H.map f) (K.map f) :=
  BicatSquare.changeEnds (β a) (β b) (θ.naturality f)

/-- The changed cell `Π`. -/
abbrev copyTensorCell (a b : B) : BicatSquare (H.tensorComparison a b).hom
    (K.tensorComparison a b).hom (tensorHom (φ a) (φ b)) (φ (tensorObj a b)) :=
  BicatSquare.changeSides (tensorIso (β a) (β b)) (β (tensorObj a b)) (θ.tensorCell a b)

/-- The changed cell `M`. -/
abbrev copyUnitCell : H.unitComparison.hom ≫ φ unit ≅ K.unitComparison.hom :=
  whiskerLeftIso _ (β unit).symm ≪≫ θ.unitCell

/-- The squares and the changed squares are natural along the changes. -/
theorem isNatural_square_copyNaturality {a b : B} (f : a ⟶ b) :
    BicatSquare.IsNatural (θ.square f) (θ.copyNaturality β f).symm (β a).hom (β b).hom :=
  BicatSquare.isNatural_symm_iff.2 (BicatSquare.isCompatible_changeEnds _ _ _)

/-- The unit squares are natural along the changes. -/
theorem isNatural_unitSquare_copy :
    BicatSquare.IsNatural θ.unitSquare (λ_ _ ≪≫ (θ.copyUnitCell β).symm) (𝟙 (𝟙 unit))
      (β unit).hom := by
  simp [BicatSquare.IsNatural]

/-- The data of the transformation with changed components. -/
abbrev copyData : SymmetricMonoidalTransformationData H.toSymmetricMonoidalHomomorphismData
    K.toSymmetricMonoidalHomomorphismData where
  app := φ
  naturality := θ.copyNaturality β
  naturality_naturality {a b f g} η := by
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
      Category.assoc]
    rw [← whisker_exchange_assoc, reassoc_of% (θ.naturality_naturality η), whisker_exchange]
  naturality_id a := by
    have h := BicatSquare.IsCompatible.of_isNatural (θ.isCompatible_square_id a)
      (θ.isNatural_square_copyNaturality β (𝟙 a)) (BicatSquare.isNatural_id (β a).hom)
    simp only [BicatSquare.IsCompatible, Iso.symm_hom] at h
    rw [Iso.eq_inv_comp] at h
    simp only [Iso.trans_hom, Iso.symm_hom] at h ⊢
    rw [← cancel_mono ((ρ_ (φ a)).hom ≫ (λ_ (φ a)).inv)]
    simpa [BicatSquare.id] using h
  naturality_comp {a b c} f g := by
    have h := BicatSquare.IsCompatible.of_isNatural (θ.isCompatible_square_comp f g)
      (θ.isNatural_square_copyNaturality β (f ≫ g))
      ((θ.isNatural_square_copyNaturality β f).paste (θ.isNatural_square_copyNaturality β g))
    have h' := BicatSquare.IsCompatible.isNatural_symm h
    simp only [BicatSquare.paste_symm, Iso.symm_symm_eq, BicatSquare.IsNatural,
      Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h'
    exact h'.symm
  tensorCell := θ.copyTensorCell β
  unitCell := θ.copyUnitCell β
  tensorCell_natural {a a' b b'} f g := by
    exact (((BicatSquare.isCompatible_changeEnds (β a) (β a') (θ.naturality f)).tensor
        (BicatSquare.isCompatible_changeEnds (β b) (β b') (θ.naturality g))).pasteRight
          (K.tensorComparisonNat f g)).symm.trans
      ((θ.tensorCell_natural f g).trans
        ((BicatSquare.isCompatible_changeEnds (β (tensorObj a b)) (β (tensorObj a' b'))
          (θ.naturality (tensorHom f g))).pasteLeft (H.tensorComparisonNat f g)))

/-- The transformation with changed components. -/
def copy : SymmetricMonoidalTransformation H K where
  toSymmetricMonoidalTransformationData := θ.copyData β
  mbta1 a b c := BicatSquare.IsCompatible.of_isNatural
    (α := tensorIso (tensorIso (β a) (β b)) (β c)) (β := β _) (θ.mbta1 a b c)
    (BicatSquare.IsNatural.paste
      (SymmetricMonoidalBicategory.isTransformation.associatorNat_natural (β a).hom (β b).hom
        (β c).hom)
      (((BicatSquare.isNatural_id (β a).hom).tensor
        (BicatSquare.isNatural_changeSides (θ.tensorCell b c) _ _)).paste
          (BicatSquare.isNatural_changeSides (θ.tensorCell a (tensorObj b c)) _ _)))
    (((BicatSquare.isNatural_changeSides (θ.tensorCell a b) _ _).tensor
        (BicatSquare.isNatural_id (β c).hom)).paste
      ((BicatSquare.isNatural_changeSides (θ.tensorCell (tensorObj a b) c) _ _).paste
        (θ.isNatural_square_copyNaturality β _)))
  mbta2 a := BicatSquare.IsCompatible.of_isNatural
    (α := tensorIso (Iso.refl (𝟙 unit)) (β a)) (β := β a) (θ.mbta2 a)
    (((θ.isNatural_unitSquare_copy β).tensor (BicatSquare.isNatural_id (β a).hom)).paste
      ((BicatSquare.isNatural_changeSides (θ.tensorCell unit a) _ _).paste
        (θ.isNatural_square_copyNaturality β _)))
    (SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_natural (β a).hom)
  mbta3 a := BicatSquare.IsCompatible.of_isNatural (θ.mbta3 a)
    (θ.isNatural_square_copyNaturality β _)
    (BicatSquare.IsNatural.paste
      (SymmetricMonoidalBicategory.isTransformation.rightUnitorNat_natural (β a).hom)
      (((BicatSquare.isNatural_id (β a).hom).tensor (θ.isNatural_unitSquare_copy β)).paste
        (BicatSquare.isNatural_changeSides (θ.tensorCell a unit) _ _)))
  bta1 a b := BicatSquare.IsCompatible.of_isNatural
    (α := tensorIso (β a) (β b)) (β := β _) (θ.bta1 a b)
    ((BicatSquare.isNatural_changeSides (θ.tensorCell a b) _ _).paste
      (θ.isNatural_square_copyNaturality β _))
    (BicatSquare.IsNatural.paste
      (SymmetricMonoidalBicategory.isTransformation.braidingNat_natural (β a).hom (β b).hom)
      (BicatSquare.isNatural_changeSides (θ.tensorCell b a) _ _))

/-- A transformation is isomorphic to its copy with changed components. -/
def copyIso : θ ≅ copy θ β :=
  SymmetricMonoidalModification.isoMk β
    (fun f ↦ BicatSquare.isCompatible_changeEnds (β _) (β _) (θ.naturality f))
    (fun a b ↦
      (BicatSquare.isNatural_changeSides (θ.tensorCell a b) (tensorIso (β a) (β b)) (β _)).symm)
    (by simp [copy])

end SymmetricMonoidalTransformation

end Canon
