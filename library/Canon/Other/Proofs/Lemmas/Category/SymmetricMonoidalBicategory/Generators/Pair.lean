import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Cancel
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ArrowPairCoherence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Square

/-!
# Two homomorphisms out of a presented bicategory as pairs

Squares at all sentences turn two homomorphisms out of `P.Free` into one homomorphism data into the
bicategory of squares and pairs of 2-cells. A 2-morphism of `P.Free` is compatible when its image
is a compatible pair. The comparison cells are compatible by the definition of the squares, and
compatibility is closed under the operations of the presented bicategory and under cancellation.
-/

universe w v u u'

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type u'} [Bicategory.{w, v} C]
  [SymmetricMonoidalBicategory C]

namespace SymmetricMonoidalPresentation.Free.Components

open SymmetricMonoidalComputad ArrowPair

variable {H K : SymmetricMonoidalHomomorphism P.Free C}
  (D : Components H.toSymmetricMonoidalHomomorphismData K.toSymmetricMonoidalHomomorphismData)
  (σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), D.SquareAt (ofHom f))

/-- The two homomorphisms as one pseudofunctor into pairs. -/
def pairPseudofunctor : Pseudofunctor P.Free (ArrowPair C) where
  obj a := ⟨H.obj a, K.obj a, D.app a⟩
  map f := Hom.mk (H.map f) (K.map f) (D.sentenceSquare σ f)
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
def pairData : SymmetricMonoidalHomomorphismData P.Free (ArrowPair C) where
  toPseudofunctor := D.pairPseudofunctor σ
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

/-- A 2-morphism commutes with the squares at its source and target. As for pairs, the closure
properties are instances. -/
class IsSquareCompatible {a b : P.Free} {f g : a ⟶ b} (η : f ⟶ g) : Prop where
  /-- The pair of images is compatible. -/
  isCompatiblePair : IsCompatiblePair ((D.pairData σ).map₂ η)

/-- The pair of images of a compatible 2-morphism is compatible. -/
instance map₂_pair {a b : P.Free} {f g : a ⟶ b} (η : f ⟶ g) [hη : D.IsSquareCompatible σ η] :
    IsCompatiblePair ((D.pairData σ).map₂ η) :=
  hη.isCompatiblePair

/-- The comparisons of the two homomorphisms are compatible pairs. -/
instance isCompatibleData : IsCompatibleData (D.pairData σ) where
  mapId a := ⟨(BicatSquare.isCompatible_changeEnds (H.mapId a).symm (K.mapId a).symm
    (BicatSquare.id (D.app a))).symm⟩
  mapComp f g := ⟨(BicatSquare.isCompatible_changeEnds (H.mapComp f g).symm (K.mapComp f g).symm
    (BicatSquare.paste (D.sentenceSquare σ f) (D.sentenceSquare σ g))).symm⟩
  tensorComparisonNat {a a' b b'} f g := ⟨BicatSquare.isCompatible_paste_solveLeft
    (WeakInverse.ofEquivalence (H.tensorComparison a b)) (D.tensorCell a b)
    (BicatSquare.paste (BicatSquare.tensor (D.sentenceSquare σ f) (D.sentenceSquare σ g))
      (D.tensorCell a' b')) (H.tensorComparisonNat f g) (K.tensorComparisonNat f g)⟩
  associativityCell a b c := ⟨by
    change BicatSquare.IsCompatible
      (BicatSquare.paste (associatorNat (D.app a) (D.app b) (D.app c))
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (D.app a)) (D.tensorCell b c))
          (D.tensorCell a (tensorObj b c))))
      (BicatSquare.paste (BicatSquare.tensor (D.tensorCell a b) (BicatSquare.id (D.app c)))
        (BicatSquare.paste (D.tensorCell (tensorObj a b) c) (D.associatorSquare a b c)))
      (H.associativityCell a b c) (K.associativityCell a b c)
    rw [associatorSquare, BicatSquare.paste_solveLeft]
    exact BicatSquare.isCompatible_paste_solveLeft
      ((WeakInverse.ofEquivalence (H.tensorComparison a b)).tensorRight (H.obj c))
      (BicatSquare.tensor (D.tensorCell a b) (BicatSquare.id (D.app c))) _
      (H.associativityCell a b c) (K.associativityCell a b c)⟩
  leftUnitCell a := ⟨by
    change BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor D.unitSquare (BicatSquare.id (D.app a)))
        (BicatSquare.paste (D.tensorCell unit a) (D.leftUnitorSquare a)))
      (leftUnitorNat (D.app a)) (H.leftUnitCell a) (K.leftUnitCell a)
    rw [leftUnitorSquare, BicatSquare.paste_solveLeft]
    exact (BicatSquare.isCompatible_paste_solveLeft
      ((WeakInverse.ofEquivalence H.unitComparison).tensorRight (H.obj a))
      (BicatSquare.tensor D.unitSquare (BicatSquare.id (D.app a))) (leftUnitorNat (D.app a))
      (H.leftUnitCell a).symm (K.leftUnitCell a).symm).symm⟩
  rightUnitCell a := ⟨(BicatSquare.isCompatible_changeEnds (H.rightUnitCell a).symm
    (K.rightUnitCell a).symm _).symm⟩
  braidingCell a b := ⟨(BicatSquare.isCompatible_paste_solveLeft
    (WeakInverse.ofEquivalence (H.tensorComparison a b)) (D.tensorCell a b) _
    (H.braidingCell a b).symm (K.braidingCell a b).symm).symm⟩

/-- The unit of a comparison of tensor products is compatible. -/
instance tensorComparison_unit (a b : P.Free) :
    IsCompatiblePair ((D.pairData σ).tensorComparison a b).unit.hom :=
  IsCompatiblePair.inv ((D.pairData σ).tensorComparison a b).unit.symm
    (he := ⟨BicatSquare.isCompatible_paste_mate (D.tensorCell a b)⟩)

/-- The counit of a comparison of tensor products is compatible. -/
instance tensorComparison_counit (a b : P.Free) :
    IsCompatiblePair ((D.pairData σ).tensorComparison a b).counit.hom :=
  ⟨BicatSquare.isCompatible_mate_paste (D.tensorCell a b)⟩

/-- The unit of the comparison of units is compatible. -/
instance unitComparison_unit : IsCompatiblePair (D.pairData σ).unitComparison.unit.hom :=
  IsCompatiblePair.inv (D.pairData σ).unitComparison.unit.symm
    (he := ⟨BicatSquare.isCompatible_paste_mate D.unitSquare⟩)

/-- The counit of the comparison of units is compatible. -/
instance unitComparison_counit : IsCompatiblePair (D.pairData σ).unitComparison.counit.hom :=
  ⟨BicatSquare.isCompatible_mate_paste D.unitSquare⟩

variable {D} {σ}

namespace IsSquareCompatible

/-- An identity is compatible. -/
instance id {a b : P.Free} (f : a ⟶ b) : D.IsSquareCompatible σ (𝟙 f) :=
  ⟨by rw [PrelaxFunctor.map₂_id]; infer_instance⟩

/-- Compatible 2-morphisms compose. -/
instance comp {a b : P.Free} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h)
    [D.IsSquareCompatible σ η] [D.IsSquareCompatible σ θ] : D.IsSquareCompatible σ (η ≫ θ) :=
  ⟨by rw [PrelaxFunctor.map₂_comp]; infer_instance⟩

/-- The inverse of a compatible invertible 2-morphism is compatible. -/
instance inv {a b : P.Free} {f g : a ⟶ b} (e : f ≅ g) [he : D.IsSquareCompatible σ e.hom] :
    D.IsSquareCompatible σ e.inv :=
  ⟨IsCompatiblePair.inv ((D.pairData σ).map₂Iso e) (he := he.isCompatiblePair)⟩

/-- An identity isomorphism is compatible. -/
instance refl {a b : P.Free} (f : a ⟶ b) : D.IsSquareCompatible σ (Iso.refl f).hom :=
  IsSquareCompatible.id f

/-- A composite of compatible isomorphisms is compatible. -/
instance trans {a b : P.Free} {f g h : a ⟶ b} (e : f ≅ g) (e' : g ≅ h)
    [D.IsSquareCompatible σ e.hom] [D.IsSquareCompatible σ e'.hom] :
    D.IsSquareCompatible σ (e ≪≫ e').hom :=
  IsSquareCompatible.comp e.hom e'.hom

/-- The reverse of a compatible isomorphism is compatible. -/
instance symm {a b : P.Free} {f g : a ⟶ b} (e : f ≅ g) [D.IsSquareCompatible σ e.hom] :
    D.IsSquareCompatible σ e.symm.hom :=
  IsSquareCompatible.inv e

/-- Whiskering on the left preserves compatibility. -/
instance whiskerLeft {a b c : P.Free} (k : a ⟶ b) {f g : b ⟶ c} (η : f ⟶ g)
    [D.IsSquareCompatible σ η] : D.IsSquareCompatible σ (k ◁ η) :=
  ⟨by rw [(D.pairData σ).map₂_whisker_left]
      exact (inferInstance : IsCompatiblePair (((D.pairData σ).mapComp k f).hom ≫
        (D.pairData σ).map k ◁ (D.pairData σ).map₂ η ≫ ((D.pairData σ).mapComp k g).inv))⟩

/-- Whiskering on the right preserves compatibility. -/
instance whiskerRight {a b c : P.Free} {f g : a ⟶ b} (η : f ⟶ g) (k : b ⟶ c)
    [D.IsSquareCompatible σ η] : D.IsSquareCompatible σ (η ▷ k) :=
  ⟨by rw [(D.pairData σ).map₂_whisker_right]
      exact (inferInstance : IsCompatiblePair (((D.pairData σ).mapComp f k).hom ≫
        (D.pairData σ).map₂ η ▷ (D.pairData σ).map k ≫ ((D.pairData σ).mapComp g k).inv))⟩

/-- Whiskering a compatible isomorphism on the left preserves compatibility. -/
instance whiskerLeft_iso {a b c : P.Free} (k : a ⟶ b) {f g : b ⟶ c} (e : f ≅ g)
    [D.IsSquareCompatible σ e.hom] :
    D.IsSquareCompatible σ (whiskerLeftIso k e).hom :=
  IsSquareCompatible.whiskerLeft k e.hom

/-- Whiskering a compatible isomorphism on the right preserves compatibility. -/
instance whiskerRight_iso {a b c : P.Free} {f g : a ⟶ b} (e : f ≅ g) (k : b ⟶ c)
    [D.IsSquareCompatible σ e.hom] :
    D.IsSquareCompatible σ (whiskerRightIso e k).hom :=
  IsSquareCompatible.whiskerRight e.hom k

/-- Tensor products of compatible 2-morphisms are compatible. -/
instance tensor₂ {a a' b b' : P.Free} {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} (η : f ⟶ f₁) (θ : g ⟶ g₁)
    [D.IsSquareCompatible σ η] [D.IsSquareCompatible σ θ] :
    D.IsSquareCompatible σ (tensorHom₂ η θ) := by
  have eq := ((D.pairData σ).tensorComparisonNat_natural η θ).symm
  have h := (congrArg IsCompatiblePair eq).mpr inferInstance
  rw [IsCompatiblePair.comp_left_iff] at h
  exact ⟨h.of_whiskerLeft ((D.pairData σ).tensorComparison a b).counit⟩

/-- Tensor products of compatible isomorphisms are compatible. -/
instance tensor_iso {a a' b b' : P.Free} {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} (e : f ≅ f₁)
    (e' : g ≅ g₁) [D.IsSquareCompatible σ e.hom] [D.IsSquareCompatible σ e'.hom] :
    D.IsSquareCompatible σ (tensorIso e e').hom :=
  IsSquareCompatible.tensor₂ e.hom e'.hom

/-- An invertible compatible first factor cancels. -/
theorem comp_left_iff {a b : P.Free} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) [IsIso η]
    [hη : D.IsSquareCompatible σ η] :
    D.IsSquareCompatible σ (η ≫ θ) ↔ D.IsSquareCompatible σ θ := by
  refine ⟨fun hθ => ⟨?_⟩, fun hθ => inferInstance⟩
  have h' := hθ.isCompatiblePair
  rw [PrelaxFunctor.map₂_comp, IsCompatiblePair.comp_left_iff] at h'
  exact h'

/-- An invertible compatible second factor cancels. -/
theorem comp_right_iff {a b : P.Free} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) [IsIso θ]
    [hθ : D.IsSquareCompatible σ θ] :
    D.IsSquareCompatible σ (η ≫ θ) ↔ D.IsSquareCompatible σ η := by
  refine ⟨fun hη => ⟨?_⟩, fun hη => inferInstance⟩
  have h' := hη.isCompatiblePair
  rw [PrelaxFunctor.map₂_comp, IsCompatiblePair.comp_right_iff] at h'
  exact h'

/-- Whiskering on the left by a 1-morphism with an inverse reflects compatibility. -/
theorem of_whiskerLeft {a b c : P.Free} {k : a ⟶ b} {k₀ : b ⟶ a}
    (i : WeakInverse k k₀) {f g : b ⟶ c} {η : f ⟶ g}
    (hη : D.IsSquareCompatible σ (k ◁ η)) : D.IsSquareCompatible σ η := by
  have h : IsCompatiblePair (((D.pairData σ).mapComp k f).hom ≫
      (D.pairData σ).map k ◁ (D.pairData σ).map₂ η ≫ ((D.pairData σ).mapComp k g).inv) := by
    rw [← (D.pairData σ).map₂_whisker_left]; exact hη.isCompatiblePair
  rw [IsCompatiblePair.comp_left_iff, IsCompatiblePair.comp_right_iff] at h
  exact ⟨h.of_whiskerLeft (i.map (D.pairData σ).toPseudofunctor).counit⟩

/-- Whiskering on the right by a 1-morphism with an inverse reflects compatibility. -/
theorem of_whiskerRight {a b c : P.Free} {f g : a ⟶ b} {η : f ⟶ g}
    {k : b ⟶ c} {k₀ : c ⟶ b} (i : WeakInverse k k₀)
    (hη : D.IsSquareCompatible σ (η ▷ k)) : D.IsSquareCompatible σ η := by
  have h : IsCompatiblePair (((D.pairData σ).mapComp f k).hom ≫
      (D.pairData σ).map₂ η ▷ (D.pairData σ).map k ≫ ((D.pairData σ).mapComp g k).inv) := by
    rw [← (D.pairData σ).map₂_whisker_right]; exact hη.isCompatiblePair
  rw [IsCompatiblePair.comp_left_iff, IsCompatiblePair.comp_right_iff] at h
  exact ⟨h.of_whiskerRight (i.map (D.pairData σ).toPseudofunctor).unit.symm⟩

end IsSquareCompatible

end SymmetricMonoidalPresentation.Free.Components

end Canon
