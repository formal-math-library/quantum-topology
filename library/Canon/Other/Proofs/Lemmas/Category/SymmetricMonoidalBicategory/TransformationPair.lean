import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Cancel
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ArrowPairCoherence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.StructureNaturality

/-!
# A transformation as a homomorphism into pairs

A symmetric monoidal transformation turns its source and target into one homomorphism data into
squares and pairs of 2-cells. Its comparison cells, the images of all 2-morphisms and the units and
counits of its comparison equivalences are compatible pairs, so every pasting made of them is one.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData ArrowPair

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategory C]

namespace SymmetricMonoidalTransformation

variable {H K : SymmetricMonoidalHomomorphism B C} (θ : SymmetricMonoidalTransformation H K)

/-- The two homomorphisms as one pseudofunctor into pairs, with the squares of the
transformation. -/
abbrev pairPseudofunctor : Pseudofunctor B (ArrowPair C) where
  obj a := ⟨H.obj a, K.obj a, θ.app a⟩
  map f := Hom.mk (H.map f) (K.map f) (θ.square f)
  map₂ η := Hom₂.mk (H.map₂ η) (K.map₂ η)
  map₂_id f := Hom₂.ext (H.map₂_id f) (K.map₂_id f)
  map₂_comp η ζ := Hom₂.ext (H.map₂_comp η ζ) (K.map₂_comp η ζ)
  mapId a := isoMk (H.mapId a) (K.mapId a)
  mapComp f g := isoMk (H.mapComp f g) (K.mapComp f g)
  map₂_whisker_left f _ _ η := Hom₂.ext (H.map₂_whisker_left f η) (K.map₂_whisker_left f η)
  map₂_whisker_right η h := Hom₂.ext (H.map₂_whisker_right η h) (K.map₂_whisker_right η h)
  map₂_associator f g h := Hom₂.ext (H.map₂_associator f g h) (K.map₂_associator f g h)
  map₂_left_unitor f := Hom₂.ext (H.map₂_left_unitor f) (K.map₂_left_unitor f)
  map₂_right_unitor f := Hom₂.ext (H.map₂_right_unitor f) (K.map₂_right_unitor f)

/-- The two homomorphisms as one homomorphism data into pairs. -/
abbrev pairData : SymmetricMonoidalHomomorphismData B (ArrowPair C) where
  toPseudofunctor := θ.pairPseudofunctor
  tensorComparison a b :=
    { hom := Hom.mk (H.tensorComparison a b).hom (K.tensorComparison a b).hom (θ.tensorCell a b)
      inv := Hom.mk (H.tensorComparison a b).inv (K.tensorComparison a b).inv
        (θ.tensorCell a b).mate
      unit := isoMk (H.tensorComparison a b).unit (K.tensorComparison a b).unit
      counit := isoMk (H.tensorComparison a b).counit (K.tensorComparison a b).counit
      left_triangle := Iso.ext (Hom₂.ext (H.tensorComparison a b).left_triangle_hom
        (K.tensorComparison a b).left_triangle_hom) }
  tensorComparisonNat f g := isoMk (H.tensorComparisonNat f g) (K.tensorComparisonNat f g)
  unitComparison :=
    { hom := Hom.mk H.unitComparison.hom K.unitComparison.hom θ.unitSquare
      inv := Hom.mk H.unitComparison.inv K.unitComparison.inv θ.unitSquare.mate
      unit := isoMk H.unitComparison.unit K.unitComparison.unit
      counit := isoMk H.unitComparison.counit K.unitComparison.counit
      left_triangle := Iso.ext (Hom₂.ext H.unitComparison.left_triangle_hom
        K.unitComparison.left_triangle_hom) }
  associativityCell a b c := isoMk (H.associativityCell a b c) (K.associativityCell a b c)
  leftUnitCell a := isoMk (H.leftUnitCell a) (K.leftUnitCell a)
  rightUnitCell a := isoMk (H.rightUnitCell a) (K.rightUnitCell a)
  braidingCell a b := isoMk (H.braidingCell a b) (K.braidingCell a b)
  tensorComparisonNat_natural η ζ := Hom₂.ext (H.tensorComparisonNat_natural η ζ)
    (K.tensorComparisonNat_natural η ζ)
  tensorComparisonNat_id a b := Iso.ext (Hom₂.ext
    (congrArg Iso.hom (H.tensorComparisonNat_id a b))
    (congrArg Iso.hom (K.tensorComparisonNat_id a b)))
  tensorComparisonNat_comp f f' g g' := Iso.ext (Hom₂.ext
    (congrArg Iso.hom (H.tensorComparisonNat_comp f f' g g'))
    (congrArg Iso.hom (K.tensorComparisonNat_comp f f' g g')))
  associativityCell_natural f g h := Hom₂.ext (H.associativityCell_natural f g h)
    (K.associativityCell_natural f g h)
  leftUnitCell_natural f := Hom₂.ext (H.leftUnitCell_natural f) (K.leftUnitCell_natural f)
  rightUnitCell_natural f := Hom₂.ext (H.rightUnitCell_natural f) (K.rightUnitCell_natural f)
  braidingCell_natural f g := Hom₂.ext (H.braidingCell_natural f g) (K.braidingCell_natural f g)

/-- The comparisons of the pair are compatible. -/
instance isCompatibleData : IsCompatibleData θ.pairData where
  mapId a := ⟨θ.isCompatible_square_id a⟩
  mapComp f g := ⟨θ.isCompatible_square_comp f g⟩
  tensorComparisonNat {a a' b b'} f g := ⟨by
    have r := BicatSquare.IsCompatible.rotate (θ.tensorCell_natural f g)
    have e : (BicatSquare.tensor (θ.naturality f) (θ.naturality g)).symm =
        BicatSquare.tensor (θ.square f) (θ.square g) := BicatSquare.tensor_symm _ _
    rw [← Iso.symm_hom, e] at r
    exact BicatSquare.IsNatural.isCompatible_paste (T' := θ.square (tensorHom f g)) r⟩
  associativityCell a b c := ⟨θ.mbta1 a b c⟩
  leftUnitCell a := ⟨θ.mbta2 a⟩
  rightUnitCell a := ⟨θ.mbta3 a⟩
  braidingCell a b := ⟨θ.bta1 a b⟩

/-- The image of every 2-morphism is a compatible pair. -/
instance map₂_pair {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    IsCompatiblePair (θ.pairData.map₂ η) :=
  ⟨by
    change θ.app a ◁ K.map₂ η ≫ (θ.naturality g).inv = (θ.naturality f).inv ≫ H.map₂ η ▷ θ.app b
    rw [Iso.eq_inv_comp, ← reassoc_of% (θ.naturality_naturality η), Iso.hom_inv_id,
      Category.comp_id]⟩

end SymmetricMonoidalTransformation

namespace SymmetricMonoidalTransformation

variable {H K : SymmetricMonoidalHomomorphism B C} (θ : SymmetricMonoidalTransformation H K)

/-- The unit of a comparison of tensor products is compatible. -/
instance tensorComparison_unit (a b : B) :
    IsCompatiblePair (θ.pairData.tensorComparison a b).unit.hom :=
  IsCompatiblePair.inv (θ.pairData.tensorComparison a b).unit.symm
    (he := ⟨BicatSquare.isCompatible_paste_mate (θ.tensorCell a b)⟩)

/-- The counit of a comparison of tensor products is compatible. -/
instance tensorComparison_counit (a b : B) :
    IsCompatiblePair (θ.pairData.tensorComparison a b).counit.hom :=
  ⟨BicatSquare.isCompatible_mate_paste (θ.tensorCell a b)⟩

/-- The unit of the comparison of units is compatible. -/
instance unitComparison_unit : IsCompatiblePair θ.pairData.unitComparison.unit.hom :=
  IsCompatiblePair.inv θ.pairData.unitComparison.unit.symm
    (he := ⟨BicatSquare.isCompatible_paste_mate θ.unitSquare⟩)

/-- The counit of the comparison of units is compatible. -/
instance unitComparison_counit : IsCompatiblePair θ.pairData.unitComparison.counit.hom :=
  ⟨BicatSquare.isCompatible_mate_paste θ.unitSquare⟩

end SymmetricMonoidalTransformation

namespace ArrowPair.IsCompatiblePair

variable (X Y Z : ArrowPair C)

/-- The unit of the associator equivalence is compatible. -/
instance associator_unit :
    IsCompatiblePair (SymmetricMonoidalBicategoryData.associator X Y Z).unit.hom :=
  IsCompatiblePair.inv (SymmetricMonoidalBicategoryData.associator X Y Z).unit.symm
    (he := ⟨BicatSquare.isCompatible_paste_mate _⟩)

/-- The counit of the associator equivalence is compatible. -/
instance associator_counit :
    IsCompatiblePair (SymmetricMonoidalBicategoryData.associator X Y Z).counit.hom :=
  ⟨BicatSquare.isCompatible_mate_paste _⟩

/-- The unit of the left unitor equivalence is compatible. -/
instance leftUnitor_unit :
    IsCompatiblePair (SymmetricMonoidalBicategoryData.leftUnitor X).unit.hom :=
  IsCompatiblePair.inv (SymmetricMonoidalBicategoryData.leftUnitor X).unit.symm
    (he := ⟨BicatSquare.isCompatible_paste_mate _⟩)

/-- The counit of the left unitor equivalence is compatible. -/
instance leftUnitor_counit :
    IsCompatiblePair (SymmetricMonoidalBicategoryData.leftUnitor X).counit.hom :=
  ⟨BicatSquare.isCompatible_mate_paste _⟩

/-- The unit of the right unitor equivalence is compatible. -/
instance rightUnitor_unit :
    IsCompatiblePair (SymmetricMonoidalBicategoryData.rightUnitor X).unit.hom :=
  IsCompatiblePair.inv (SymmetricMonoidalBicategoryData.rightUnitor X).unit.symm
    (he := ⟨BicatSquare.isCompatible_paste_mate _⟩)

/-- The counit of the right unitor equivalence is compatible. -/
instance rightUnitor_counit :
    IsCompatiblePair (SymmetricMonoidalBicategoryData.rightUnitor X).counit.hom :=
  ⟨BicatSquare.isCompatible_mate_paste _⟩

end ArrowPair.IsCompatiblePair

end Canon
