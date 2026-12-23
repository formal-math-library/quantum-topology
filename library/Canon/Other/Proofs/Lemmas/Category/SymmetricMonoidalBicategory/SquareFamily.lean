import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Transformation
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ArrowPairCoherence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.StructureNaturality

/-!
# Families of squares between two homomorphisms

A family of components and squares between two symmetric monoidal homomorphisms, with cells `Π`
and `M`, is the data of one homomorphism into squares and pairs of 2-cells. It is a symmetric
monoidal transformation when this homomorphism takes every 2-cell to a compatible pair and has
compatible comparison cells, and conversely.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData ArrowPair

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

namespace ArrowPair

variable {X Y W : ArrowPair C} {f g h : X ⟶ Y}

/-- Pairs compose componentwise, on the sources. -/
@[simp]
theorem comp_left (η : f ⟶ g) (θ : g ⟶ h) :
    Hom₂.left (η ≫ θ) = Hom₂.left η ≫ Hom₂.left θ := rfl

/-- Pairs compose componentwise, on the targets. -/
@[simp]
theorem comp_right (η : f ⟶ g) (θ : g ⟶ h) :
    Hom₂.right (η ≫ θ) = Hom₂.right η ≫ Hom₂.right θ := rfl

/-- Whiskering on the left is componentwise, on the sources. -/
@[simp]
theorem whiskerLeft_left (k : W ⟶ X) (η : f ⟶ g) :
    Hom₂.left (k ◁ η) = Hom.left k ◁ Hom₂.left η := rfl

/-- Whiskering on the left is componentwise, on the targets. -/
@[simp]
theorem whiskerLeft_right (k : W ⟶ X) (η : f ⟶ g) :
    Hom₂.right (k ◁ η) = Hom.right k ◁ Hom₂.right η := rfl

/-- Whiskering on the right is componentwise, on the sources. -/
@[simp]
theorem whiskerRight_left (η : f ⟶ g) (k : Y ⟶ W) :
    Hom₂.left (η ▷ k) = Hom₂.left η ▷ Hom.left k := rfl

/-- Whiskering on the right is componentwise, on the targets. -/
@[simp]
theorem whiskerRight_right (η : f ⟶ g) (k : Y ⟶ W) :
    Hom₂.right (η ▷ k) = Hom₂.right η ▷ Hom.right k := rfl

/-- Two squares on the same sides are equal when the pair of identities between them is
compatible. -/
theorem square_eq_of_isCompatiblePair {l : X.left ⟶ Y.left} {r : X.right ⟶ Y.right}
    {s t : BicatSquare l r X.hom Y.hom}
    (hst : IsCompatiblePair (f := Hom.mk l r s) (g := Hom.mk l r t) (Hom₂.mk (𝟙 l) (𝟙 r))) :
    s = t :=
  Iso.ext (by simpa using hst.commutes.symm)

end ArrowPair

variable [SymmetricMonoidalBicategory C]

/-- Components, squares at all 1-morphisms and cells `Π` and `M` between two homomorphisms. -/
structure SquareFamily (H K : SymmetricMonoidalHomomorphism B C) where
  /-- The components. -/
  app (a : B) : H.obj a ⟶ K.obj a
  /-- The squares. -/
  square {a b : B} (f : a ⟶ b) : BicatSquare (H.map f) (K.map f) (app a) (app b)
  /-- The 2-cells `Π`. -/
  tensorCell (a b : B) : BicatSquare (H.tensorComparison a b).hom
    (K.tensorComparison a b).hom (tensorHom (app a) (app b)) (app (tensorObj a b))
  /-- The 2-cell `M`. -/
  unitCell : H.unitComparison.hom ≫ app unit ≅ K.unitComparison.hom

namespace SquareFamily

variable {H K : SymmetricMonoidalHomomorphism B C} (D : SquareFamily H K)

/-- The 2-cell `M` as a square over the identity of the unit. -/
abbrev unitSquare : BicatSquare H.unitComparison.hom K.unitComparison.hom (𝟙 unit) (D.app unit) :=
  λ_ _ ≪≫ D.unitCell.symm

/-- The two homomorphisms as one pseudofunctor into pairs. -/
abbrev pairPseudofunctor : Pseudofunctor B (ArrowPair C) where
  obj a := ⟨H.obj a, K.obj a, D.app a⟩
  map f := Hom.mk (H.map f) (K.map f) (D.square f)
  map₂ η := Hom₂.mk (H.map₂ η) (K.map₂ η)
  map₂_id f := Hom₂.ext (H.map₂_id f) (K.map₂_id f)
  map₂_comp η θ := Hom₂.ext (H.map₂_comp η θ) (K.map₂_comp η θ)
  mapId a := isoMk (H.mapId a) (K.mapId a)
  mapComp f g := isoMk (H.mapComp f g) (K.mapComp f g)
  map₂_whisker_left f _ _ η := Hom₂.ext (H.map₂_whisker_left f η) (K.map₂_whisker_left f η)
  map₂_whisker_right η h := Hom₂.ext (H.map₂_whisker_right η h) (K.map₂_whisker_right η h)
  map₂_associator f g h := Hom₂.ext (H.map₂_associator f g h) (K.map₂_associator f g h)
  map₂_left_unitor f := Hom₂.ext (H.map₂_left_unitor f) (K.map₂_left_unitor f)
  map₂_right_unitor f := Hom₂.ext (H.map₂_right_unitor f) (K.map₂_right_unitor f)

/-- The two homomorphisms as one homomorphism data into pairs. -/
abbrev pairData : SymmetricMonoidalHomomorphismData B (ArrowPair C) where
  toPseudofunctor := D.pairPseudofunctor
  tensorComparison a b :=
    { hom := Hom.mk (H.tensorComparison a b).hom (K.tensorComparison a b).hom (D.tensorCell a b)
      inv := Hom.mk (H.tensorComparison a b).inv (K.tensorComparison a b).inv
        (D.tensorCell a b).mate
      unit := isoMk (H.tensorComparison a b).unit (K.tensorComparison a b).unit
      counit := isoMk (H.tensorComparison a b).counit (K.tensorComparison a b).counit
      left_triangle := Iso.ext (Hom₂.ext (H.tensorComparison a b).left_triangle_hom
        (K.tensorComparison a b).left_triangle_hom) }
  tensorComparisonNat f g := isoMk (H.tensorComparisonNat f g) (K.tensorComparisonNat f g)
  unitComparison :=
    { hom := Hom.mk H.unitComparison.hom K.unitComparison.hom D.unitSquare
      inv := Hom.mk H.unitComparison.inv K.unitComparison.inv D.unitSquare.mate
      unit := isoMk H.unitComparison.unit K.unitComparison.unit
      counit := isoMk H.unitComparison.counit K.unitComparison.counit
      left_triangle := Iso.ext (Hom₂.ext H.unitComparison.left_triangle_hom
        K.unitComparison.left_triangle_hom) }
  associativityCell a b c := isoMk (H.associativityCell a b c) (K.associativityCell a b c)
  leftUnitCell a := isoMk (H.leftUnitCell a) (K.leftUnitCell a)
  rightUnitCell a := isoMk (H.rightUnitCell a) (K.rightUnitCell a)
  braidingCell a b := isoMk (H.braidingCell a b) (K.braidingCell a b)
  tensorComparisonNat_natural η θ := Hom₂.ext (H.tensorComparisonNat_natural η θ)
    (K.tensorComparisonNat_natural η θ)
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

/-- The family is natural at a 2-cell when the pair of its images is compatible. -/
abbrev IsNaturalAt {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : Prop :=
  IsCompatiblePair (D.pairData.map₂ η)

/-- The transformation of a family whose pairs are compatible. -/
def transformation [IsCompatibleData D.pairData]
    (h : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), D.IsNaturalAt η) :
    SymmetricMonoidalTransformation H K where
  app := D.app
  naturality f := (D.square f).symm
  naturality_naturality {a b f g} η := by
    have e := (h η).commutes
    simp only [Iso.symm_hom]
    rw [Iso.eq_inv_comp, ← reassoc_of% e, Iso.hom_inv_id, Category.comp_id]
  naturality_id a := by
    have e : D.app a ◁ (K.mapId a).hom ≫ (BicatSquare.id (D.app a)).hom =
        (D.square (𝟙 a)).hom ≫ (H.mapId a).hom ▷ D.app a :=
      (IsCompatibleData.mapId (F := D.pairData) a).commutes
    simp only [Iso.symm_hom]
    rw [Iso.inv_comp_eq, ← reassoc_of% e]
    simp
  naturality_comp {a b c} f g := by
    have e : D.app a ◁ (K.mapComp f g).hom ≫ (BicatSquare.paste (D.square f) (D.square g)).hom =
        (D.square (f ≫ g)).hom ≫ (H.mapComp f g).hom ▷ D.app c :=
      (IsCompatibleData.mapComp (F := D.pairData) f g).commutes
    simp only [Iso.symm_hom]
    rw [Iso.inv_comp_eq, ← reassoc_of% e]
    simp
  tensorCell := D.tensorCell
  unitCell := D.unitCell
  tensorCell_natural {a a' b b'} f g := by
    have e : BicatSquare.IsCompatible
        (BicatSquare.paste (BicatSquare.tensor (D.square f) (D.square g))
          (D.tensorCell a' b'))
        (BicatSquare.paste (D.tensorCell a b) (D.square (tensorHom f g)))
        (H.tensorComparisonNat f g) (K.tensorComparisonNat f g) :=
      (IsCompatibleData.tensorComparisonNat (F := D.pairData) f g).commutes
    have r := BicatSquare.IsNatural.isCompatible_paste
      (T := (BicatSquare.tensor (D.square f) (D.square g)).symm)
      (T' := (D.square (tensorHom f g)).symm) (BicatSquare.IsCompatible.rotate e)
    rw [BicatSquare.tensor_symm] at r
    exact r
  mbta1 a b c := (IsCompatibleData.associativityCell (F := D.pairData) a b c).commutes
  mbta2 a := (IsCompatibleData.leftUnitCell (F := D.pairData) a).commutes
  mbta3 a := (IsCompatibleData.rightUnitCell (F := D.pairData) a).commutes
  bta1 a b := (IsCompatibleData.braidingCell (F := D.pairData) a b).commutes

end SquareFamily

namespace SymmetricMonoidalTransformation

variable {H K : SymmetricMonoidalHomomorphism B C} (θ : SymmetricMonoidalTransformation H K)

/-- The components, squares and cells of a transformation. -/
abbrev squareFamily : SquareFamily H K where
  app := θ.app
  square f := θ.square f
  tensorCell := θ.tensorCell
  unitCell := θ.unitCell

/-- A transformation is natural at every 2-cell. -/
theorem isNaturalAt_squareFamily {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    θ.squareFamily.IsNaturalAt η :=
  ⟨by
    change θ.app a ◁ K.map₂ η ≫ (θ.naturality g).inv =
      (θ.naturality f).inv ≫ H.map₂ η ▷ θ.app b
    rw [Iso.eq_inv_comp, ← reassoc_of% (θ.naturality_naturality η), Iso.hom_inv_id,
      Category.comp_id]⟩

/-- The comparison cells are compatible with the squares of a transformation. -/
instance isCompatibleData_squareFamily : IsCompatibleData θ.squareFamily.pairData where
  mapId a := ⟨θ.isCompatible_square_id a⟩
  mapComp f g := ⟨θ.isCompatible_square_comp f g⟩
  tensorComparisonNat {a a' b b'} f g := ⟨by
    have r := BicatSquare.IsNatural.isCompatible_paste
      (T := (BicatSquare.tensor (θ.naturality f) (θ.naturality g)).symm)
      (T' := θ.square (tensorHom f g)) (BicatSquare.IsCompatible.rotate (θ.tensorCell_natural f g))
    rw [BicatSquare.tensor_symm] at r
    exact r⟩
  associativityCell a b c := ⟨θ.mbta1 a b c⟩
  leftUnitCell a := ⟨θ.mbta2 a⟩
  rightUnitCell a := ⟨θ.mbta3 a⟩
  braidingCell a b := ⟨θ.bta1 a b⟩

end SymmetricMonoidalTransformation

end Canon
