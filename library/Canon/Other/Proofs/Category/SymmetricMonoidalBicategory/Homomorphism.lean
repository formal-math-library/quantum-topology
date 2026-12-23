import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Homomorphisms of symmetric monoidal bicategories

A homomorphism is a pseudofunctor with comparison equivalences for the tensor product and the
unit and four families of 2-cells relating them to the associator, the two unitors and the
braiding. Each equation compares two pastings with the same boundary; as in
`Canon.Category.SymmetricMonoidalBicategory`, `⊗≫` inserts the coherence cells of the bicategory
and the tensorator cells are written out.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

/-- The image of a square under a pseudofunctor. -/
abbrev BicatSquare.mapPseudofunctor {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂}
    [Bicategory.{w₂, v₂} C] (F : B ⥤ᵖ C) {a a' b b' : B} {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'}
    {g : b ⟶ b'} (s : BicatSquare u v f g) :
    BicatSquare (F.map u) (F.map v) (F.map f) (F.map g) :=
  (F.mapComp f v).symm ≪≫ F.map₂Iso s ≪≫ F.mapComp u g

/-- The square of a 1-morphism `v` into an image over the identity, by the unitors and the identity
cell of the pseudofunctor. -/
abbrev unitorSquare {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
    (F : B ⥤ᵖ C) {x : C} {a : B} (v : x ⟶ F.obj a) :
    BicatSquare v v (𝟙 x) (F.map (𝟙 a)) :=
  λ_ _ ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ (F.mapId a).symm

variable (B : Type u₁) [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
  (C : Type u₂) [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategoryData C]

/-- The data of a symmetric monoidal homomorphism: a pseudofunctor `H`, transformations `χ` of
tensor products and `ι` of units, which are adjoint equivalences, and invertible modifications
`ω`, `γ`, `δ`, `u`.

The braiding comparison at `(a, b)` starts from `χ` at `(a, b)` followed by the image of the
braiding of `a` and `b`. The equations between the modifications are those of
`SymmetricMonoidalHomomorphism`. -/
structure SymmetricMonoidalHomomorphismData extends Pseudofunctor B C where
  /-- The comparison `χ` of tensor products, with a chosen adjoint inverse. -/
  tensorComparison (a b : B) : (tensorObj (obj a) (obj b)) ≌ obj (tensorObj a b)
  /-- Naturality of `χ`. -/
  tensorComparisonNat {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare (tensorComparison a b).hom (tensorComparison a' b').hom (tensorHom (map f) (map g))
      (map (tensorHom f g))
  /-- The comparison `ι` of units, with a chosen adjoint inverse. -/
  unitComparison : (unit : C) ≌ obj unit
  /-- The associativity 2-cell `ω`. -/
  associativityCell (a b c : B) :
    (associator (obj a) (obj b) (obj c)).hom ≫ (tensorHom (𝟙 (obj a)) (tensorComparison b c).hom) ≫
        (tensorComparison a (tensorObj b c)).hom ≅
      (tensorHom (tensorComparison a b).hom (𝟙 (obj c))) ≫ (tensorComparison (tensorObj a b)
          c).hom ≫
        map (associator a b c).hom
  /-- The left unit 2-cell `γ`. -/
  leftUnitCell (a : B) :
    (tensorHom unitComparison.hom (𝟙 (obj a))) ≫ (tensorComparison unit a).hom ≫
        map (leftUnitor a).hom ≅
      (leftUnitor (obj a)).hom
  /-- The right unit 2-cell `δ`. -/
  rightUnitCell (a : B) :
    map (rightUnitor a).hom ≅
      (rightUnitor (obj a)).hom ≫ (tensorHom (𝟙 (obj a)) unitComparison.hom) ≫
        (tensorComparison a unit).hom
  /-- The braiding 2-cell `u`. -/
  braidingCell (a b : B) :
    (tensorComparison a b).hom ≫ map (braiding a b) ≅
      braiding (obj a) (obj b) ≫ (tensorComparison b a).hom
  /-- Naturality of the squares of `χ` in 2-cells. -/
  tensorComparisonNat_natural : ∀ {a a' b b' : B} {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'}
    (η : f ⟶ f₁) (θ : g ⟶ g₁),
    (tensorHom₂ (map₂ η) (map₂ θ)) ▷ (tensorComparison a' b').hom ≫
        (tensorComparisonNat f₁ g₁).hom =
      (tensorComparisonNat f g).hom ≫ (tensorComparison a b).hom ◁ map₂ (tensorHom₂ η θ)
  /-- The squares of `χ` respect identities. -/
  tensorComparisonNat_id : ∀ a b : B,
    tensorComparisonNat (𝟙 a) (𝟙 b) ≪≫
        whiskerLeftIso _ (toPseudofunctor.map₂Iso (tensorId a b) ≪≫ mapId (tensorObj a b)) =
      whiskerRightIso (tensorIso (mapId a) (mapId b) ≪≫ tensorId (obj a) (obj b)) _ ≪≫
        λ_ _ ≪≫ (ρ_ _).symm
  /-- The squares of `χ` respect composites. -/
  tensorComparisonNat_comp : ∀ {a a' a'' b b' b'' : B} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') (g' : b' ⟶ b''),
    whiskerRightIso (tensorComp (map f) (map g) (map f') (map g') ≪≫
          tensorIso (mapComp f f').symm (mapComp g g').symm) _ ≪≫
        tensorComparisonNat (f ≫ f') (g ≫ g') =
      BicatSquare.comp (tensorComparisonNat f g) (tensorComparisonNat f' g') ≪≫
        whiskerLeftIso _ ((mapComp _ _).symm ≪≫ toPseudofunctor.map₂Iso (tensorComp f g f' g'))
  /-- `ω` is a modification. -/
  associativityCell_natural : ∀ {a a' b b' c c' : B} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c'),
    BicatSquare.IsCompatible
      (BicatSquare.paste (associatorNat (map f) (map g) (map h))
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (map f)) (tensorComparisonNat g h))
          (tensorComparisonNat f (tensorHom g h))))
      (BicatSquare.paste
        (BicatSquare.tensor (tensorComparisonNat f g) (BicatSquare.id (map h)))
        (BicatSquare.paste (tensorComparisonNat (tensorHom f g) h)
          (BicatSquare.mapPseudofunctor toPseudofunctor (associatorNat f g h))))
      (associativityCell a b c) (associativityCell a' b' c')
  /-- `γ` is a modification. -/
  leftUnitCell_natural : ∀ {a a' : B} (f : a ⟶ a'),
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (unitorSquare toPseudofunctor unitComparison.hom)
          (BicatSquare.id (map f)))
        (BicatSquare.paste (tensorComparisonNat (𝟙 unit) f)
          (BicatSquare.mapPseudofunctor toPseudofunctor (leftUnitorNat f))))
      (leftUnitorNat (map f)) (leftUnitCell a) (leftUnitCell a')
  /-- `δ` is a modification. -/
  rightUnitCell_natural : ∀ {a a' : B} (f : a ⟶ a'),
    BicatSquare.IsCompatible
      (BicatSquare.mapPseudofunctor toPseudofunctor (rightUnitorNat f))
      (BicatSquare.paste (rightUnitorNat (map f))
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (map f))
            (unitorSquare toPseudofunctor unitComparison.hom))
          (tensorComparisonNat f (𝟙 unit))))
      (rightUnitCell a) (rightUnitCell a')
  /-- `u` is a modification. -/
  braidingCell_natural : ∀ {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
    BicatSquare.IsCompatible
      (BicatSquare.paste (tensorComparisonNat f g)
        (BicatSquare.mapPseudofunctor toPseudofunctor (braidingNat f g)))
      (BicatSquare.paste (braidingNat (map f) (map g)) (tensorComparisonNat g f))
      (braidingCell a b) (braidingCell a' b')

namespace SymmetricMonoidalHomomorphismData

variable {B C} (H : SymmetricMonoidalHomomorphismData B C)

/-- The naturality square of the comparison of units at the identity of the unit. -/
abbrev unitComparisonSquare :
    BicatSquare H.unitComparison.hom H.unitComparison.hom (𝟙 unit) (H.map (𝟙 unit)) :=
  unitorSquare H.toPseudofunctor H.unitComparison.hom

/-- The naturality square of `χ` for a 1-morphism in the first variable. -/
abbrev tensorComparisonNatFirst {a a' : B} (f : a ⟶ a') (c : B) :
    (tensorHom (H.map f) (𝟙 (H.obj c))) ≫ (H.tensorComparison a' c).hom ≅
      (H.tensorComparison a c).hom ≫ H.map (tensorHom f (𝟙 c)) :=
  whiskerRightIso (tensorIso (Iso.refl _) (H.mapId c).symm) _ ≪≫ H.tensorComparisonNat f (𝟙 c)

/-- The naturality square of `χ` for a 1-morphism in the second variable. -/
abbrev tensorComparisonNatSecond (c : B) {a a' : B} (f : a ⟶ a') :
    (tensorHom (𝟙 (H.obj c)) (H.map f)) ≫ (H.tensorComparison c a').hom ≅
      (H.tensorComparison c a).hom ≫ H.map (tensorHom (𝟙 c) f) :=
  whiskerRightIso (tensorIso (H.mapId c).symm (Iso.refl _)) _ ≪≫ H.tensorComparisonNat (𝟙 c) f

/-- The image of a composite of three. -/
abbrev mapComp₃ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    H.map (f ≫ g ≫ h) ≅ H.map f ≫ H.map g ≫ H.map h :=
  H.mapComp f (g ≫ h) ≪≫ whiskerLeftIso _ (H.mapComp g h)

/-- `ω` with the associators reversed. -/
abbrev associativityCellInv (a b c : B) :
    (associator (H.obj a) (H.obj b) (H.obj c)).inv ≫
        (tensorHom (H.tensorComparison a b).hom (𝟙 (H.obj c))) ≫ (H.tensorComparison (tensorObj a
            b) c).hom ≅
      (tensorHom (𝟙 (H.obj a)) (H.tensorComparison b c).hom) ≫ (H.tensorComparison a (tensorObj b
          c)).hom ≫
        H.map (associator a b c).inv :=
  whiskerLeftIso _ (whiskerLeftIso _ ((ρ_ _).symm ≪≫ whiskerLeftIso _ ((H.mapId _).symm ≪≫
      H.map₂Iso (associator a b c).unit ≪≫ H.mapComp _ _))) ≪⊗≫
    whiskerLeftIso (associator (H.obj a) (H.obj b) (H.obj c)).inv
      (whiskerRightIso (H.associativityCell a b c).symm (H.map (associator a b c).inv)) ≪⊗≫
    whiskerRightIso (associator (H.obj a) (H.obj b) (H.obj c)).counit
      ((tensorHom (𝟙 (H.obj a)) (H.tensorComparison b c).hom) ≫ (H.tensorComparison a (tensorObj b
          c)).hom ≫
        H.map (associator a b c).inv) ≪≫ λ_ _

/-- The equation (HTA1): the two pastings of `ω` along the pentagon agree. -/
def HTA1 (a b c d : B) : Prop :=
  let x := fun e : B => H.obj e
  let χ := fun e e' : B => (H.tensorComparison e e').hom
  let u₁ := (tensorHom (associator (x a) (x b) (x c)).hom (𝟙 (x d)))
  let u₂ := (associator (x a) (tensorObj (x b) (x c)) (x d)).hom
  let u₃ := (tensorHom (𝟙 (x a)) (associator (x b) (x c) (x d)).hom)
  let u₄ := (tensorHom (𝟙 (x a)) (tensorHom (𝟙 (x b)) (χ c d)))
  let u₅ := (tensorHom (𝟙 (x a)) (χ b (tensorObj c d)))
  let u₆ := χ a (tensorObj b (tensorObj c d))
  let t₁ := (tensorHom (tensorHom (χ a b) (𝟙 (x c))) (𝟙 (x d)))
  let t₂ := (tensorHom (χ (tensorObj a b) c) (𝟙 (x d)))
  let t₃ := χ (tensorObj (tensorObj a b) c) d
  let t₄ := H.map (associator (tensorObj a b) c d).hom
  let t₅ := H.map (associator a b (tensorObj c d)).hom
  𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅ ≫ u₆) ⊗≫
      (pentagonator (x a) (x b) (x c) (x d)).hom ▷ (u₄ ≫ u₅ ≫ u₆) ⊗≫
      (associator (tensorObj (x a) (x b)) (x c) (x d)).hom ◁
        (associatorNatThird (x a) (x b) (χ c d)).inv ▷ (u₅ ≫ u₆) ⊗≫
      (associator (tensorObj (x a) (x b)) (x c) (x d)).hom ◁ (tensorHom (𝟙 (tensorObj (x a) (x
          b))) (χ c d)) ◁
        (H.associativityCell a b (tensorObj c d)).hom ⊗≫
      (associator (tensorObj (x a) (x b)) (x c) (x d)).hom ◁ (interchange (χ a b) (χ c d)).inv ▷
        (χ (tensorObj a b) (tensorObj c d) ≫ t₅) ⊗≫
      (associatorNatFirst (χ a b) (x c) (x d)).inv ▷
        ((tensorHom (𝟙 (x (tensorObj a b))) (χ c d)) ≫ χ (tensorObj a b) (tensorObj c d) ≫ t₅) ⊗≫
      t₁ ◁ (H.associativityCell (tensorObj a b) c d).hom ▷ t₅ ⊗≫ 𝟙 (t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅) =
    𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅ ≫ u₆) ⊗≫
      u₁ ◁ u₂ ◁ ((comp₃TensorLeft (x a) (associator (x b) (x c) (x d)).hom
            (tensorHom (𝟙 (x b)) (χ c d)) (χ b (tensorObj c d))).hom ≫
          (tensorHom₂ (𝟙 (𝟙 (x a))) (H.associativityCell b c d).hom) ≫
          (comp₃TensorLeft (x a) (tensorHom (χ b c) (𝟙 (x d))) (χ (tensorObj b c) d)
            (H.map (associator b c d).hom)).inv) ▷ u₆ ⊗≫
      u₁ ◁ u₂ ◁ (tensorHom (𝟙 (x a)) (tensorHom (χ b c) (𝟙 (x d)))) ◁ (tensorHom (𝟙 (x a)) (χ
          (tensorObj b c) d)) ◁
        (H.tensorComparisonNatSecond a (associator b c d).hom).hom ⊗≫
      u₁ ◁ (associatorNatSecond (x a) (χ b c) (x d)).inv ▷
        ((tensorHom (𝟙 (x a)) (χ (tensorObj b c) d)) ≫ χ a (tensorObj (tensorObj b c) d) ≫
          H.map (tensorHom (𝟙 a) (associator b c d).hom)) ⊗≫
      u₁ ◁ (tensorHom (tensorHom (𝟙 (x a)) (χ b c)) (𝟙 (x d))) ◁ (H.associativityCell a (tensorObj
          b c) d).hom ▷
        H.map (tensorHom (𝟙 a) (associator b c d).hom) ⊗≫
      ((comp₃TensorRight (associator (x a) (x b) (x c)).hom (tensorHom (𝟙 (x a)) (χ b c))
            (χ a (tensorObj b c)) (x d)).hom ≫
          (tensorHom₂ (H.associativityCell a b c).hom (𝟙 (𝟙 (x d)))) ≫
          (comp₃TensorRight (tensorHom (χ a b) (𝟙 (x c))) (χ (tensorObj a b) c)
            (H.map (associator a b c).hom) (x d)).inv) ▷
        (χ (tensorObj a (tensorObj b c)) d ≫ H.map (associator a (tensorObj b c) d).hom ≫
          H.map (tensorHom (𝟙 a) (associator b c d).hom)) ⊗≫
      t₁ ◁ t₂ ◁ (H.tensorComparisonNatFirst (associator a b c).hom d).hom ▷
        (H.map (associator a (tensorObj b c) d).hom ≫ H.map (tensorHom (𝟙 a) (associator b c
            d).hom)) ⊗≫
      t₁ ◁ t₂ ◁ t₃ ◁ ((H.mapComp₃ (tensorHom (associator a b c).hom (𝟙 d))
            (associator a (tensorObj b c) d).hom (tensorHom (𝟙 a) (associator b c d).hom)).inv ≫
          H.map₂ (pentagonator a b c d).hom ≫
          (H.mapComp _ _).hom) ⊗≫ 𝟙 (t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅)

/-- The equation (HTA2): `ω` at a unit is determined by `γ`, `δ` and the middle unit 2-cells. -/
def HTA2 (a b : B) : Prop :=
  let x := fun e : B => H.obj e
  let χ := fun e e' : B => (H.tensorComparison e e').hom
  let ι := H.unitComparison.hom
  let u₁ := (tensorHom (rightUnitor (x a)).hom (𝟙 (x b)))
  let u₂ := (associator (x a) unit (x b)).hom
  let u₃ := (tensorHom (𝟙 (x a)) (leftUnitor (x b)).hom)
  𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ χ a b) ⊗≫ (middleUnit (x a) (x b)).hom ▷ χ a b ⊗≫ 𝟙 (χ a b) =
    𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ χ a b) ⊗≫
      u₁ ◁ u₂ ◁ ((tensorHom₂ (𝟙 (𝟙 (x a))) (H.leftUnitCell b).inv) ≫
          (comp₃TensorLeft (x a) (tensorHom ι (𝟙 (x b))) (χ unit b)
            (H.map (leftUnitor b).hom)).inv) ▷ χ a b ⊗≫
      u₁ ◁ u₂ ◁ (tensorHom (𝟙 (x a)) (tensorHom ι (𝟙 (x b)))) ◁ (tensorHom (𝟙 (x a)) (χ unit b)) ◁
        (H.tensorComparisonNatSecond a (leftUnitor b).hom).hom ⊗≫
      u₁ ◁ (associatorNatSecond (x a) ι (x b)).inv ▷
        ((tensorHom (𝟙 (x a)) (χ unit b)) ≫ χ a (tensorObj unit b) ≫ H.map (tensorHom (𝟙 a)
            (leftUnitor b).hom)) ⊗≫
      u₁ ◁ (tensorHom (tensorHom (𝟙 (x a)) ι) (𝟙 (x b))) ◁ (H.associativityCell a unit b).hom ▷
        H.map (tensorHom (𝟙 a) (leftUnitor b).hom) ⊗≫
      ((comp₃TensorRight (rightUnitor (x a)).hom (tensorHom (𝟙 (x a)) ι) (χ a unit) (x b)).hom ≫
          (tensorHom₂ (H.rightUnitCell a).inv (𝟙 (𝟙 (x b))))) ▷
        (χ (tensorObj a unit) b ≫ H.map (associator a unit b).hom ≫
          H.map (tensorHom (𝟙 a) (leftUnitor b).hom)) ⊗≫
      (H.tensorComparisonNatFirst (rightUnitor a).hom b).hom ▷
        (H.map (associator a unit b).hom ≫ H.map (tensorHom (𝟙 a) (leftUnitor b).hom)) ⊗≫
      χ a b ◁ ((H.mapComp₃ (tensorHom (rightUnitor a).hom (𝟙 b)) (associator a unit b).hom
            (tensorHom (𝟙 a) (leftUnitor b).hom)).inv ≫
          H.map₂ (middleUnit a b).hom ≫ (H.mapId (tensorObj a b)).hom) ⊗≫ 𝟙 (χ a b)

/-- The equation (BHA1): `u` is compatible with the hexagonators `R`. -/
def BHA1 (a b c : B) : Prop :=
  let x := fun e : B => H.obj e
  let χ := fun e e' : B => (H.tensorComparison e e').hom
  let u₁ := (associator (x a) (x b) (x c)).hom
  let u₂ := braiding (x a) (tensorObj (x b) (x c))
  let u₃ := (associator (x b) (x c) (x a)).hom
  let u₄ := (tensorHom (𝟙 (x b)) (χ c a))
  let u₅ := χ b (tensorObj c a)
  let t₁ := (tensorHom (χ a b) (𝟙 (x c)))
  let t₂ := χ (tensorObj a b) c
  let t₃ := H.map (associator a b c).hom
  let t₄ := H.map (braiding a (tensorObj b c))
  let t₅ := H.map (associator b c a).hom
  𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫
      u₁ ◁ u₂ ◁ (H.associativityCell b c a).hom ⊗≫
      u₁ ◁ (braidingNat (𝟙 (x a)) (χ b c)).inv ▷ (χ (tensorObj b c) a ≫ t₅) ⊗≫
      u₁ ◁ (tensorHom (𝟙 (x a)) (χ b c)) ◁ (H.braidingCell a (tensorObj b c)).inv ▷ t₅ ⊗≫
      (H.associativityCell a b c).hom ▷ (t₄ ≫ t₅) ⊗≫ 𝟙 (t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅) =
    𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫
      (hexagonatorForward (x a) (x b) (x c)).hom ▷ (u₄ ≫ u₅) ⊗≫
      (tensorHom (braiding (x a) (x b)) (𝟙 (x c))) ◁ (associator (x b) (x a) (x c)).hom ◁
        ((compTensorLeft (x b) (braiding (x a) (x c)) (χ c a)).hom ≫
          (tensorHom₂ (𝟙 (𝟙 (x b))) (H.braidingCell a c).inv) ≫
          (compTensorLeft (x b) (χ a c) (H.map (braiding a c))).inv) ▷ u₅ ⊗≫
      (tensorHom (braiding (x a) (x b)) (𝟙 (x c))) ◁ (associator (x b) (x a) (x c)).hom ◁
        (tensorHom (𝟙 (x b)) (χ a c)) ◁ (H.tensorComparisonNatSecond b (braiding a c)).hom ⊗≫
      (tensorHom (braiding (x a) (x b)) (𝟙 (x c))) ◁ (H.associativityCell b a c).hom ▷
        H.map (tensorHom (𝟙 b) (braiding a c)) ⊗≫
      ((compTensorRight (braiding (x a) (x b)) (χ b a) (x c)).hom ≫
          (tensorHom₂ (H.braidingCell a b).inv (𝟙 (𝟙 (x c)))) ≫
          (compTensorRight (χ a b) (H.map (braiding a b)) (x c)).inv) ▷
        (χ (tensorObj b a) c ≫ H.map (associator b a c).hom ≫ H.map (tensorHom (𝟙 b) (braiding a
            c))) ⊗≫
      t₁ ◁ (H.tensorComparisonNatFirst (braiding a b) c).hom ▷
        (H.map (associator b a c).hom ≫ H.map (tensorHom (𝟙 b) (braiding a c))) ⊗≫
      t₁ ◁ t₂ ◁ ((H.mapComp₃ (tensorHom (braiding a b) (𝟙 c)) (associator b a c).hom
            (tensorHom (𝟙 b) (braiding a c))).inv ≫
          H.map₂ (hexagonatorForward a b c).inv ≫
          (H.mapComp₃ _ _ _).hom) ⊗≫ 𝟙 (t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅)

/-- The equation (BHA2): `u` is compatible with the hexagonators `S`. -/
def BHA2 (a b c : B) : Prop :=
  let x := fun e : B => H.obj e
  let χ := fun e e' : B => (H.tensorComparison e e').hom
  let u₁ := (associator (x a) (x b) (x c)).inv
  let u₂ := braiding (tensorObj (x a) (x b)) (x c)
  let u₃ := (associator (x c) (x a) (x b)).inv
  let u₄ := (tensorHom (χ c a) (𝟙 (x b)))
  let u₅ := χ (tensorObj c a) b
  let t₁ := (tensorHom (𝟙 (x a)) (χ b c))
  let t₂ := χ a (tensorObj b c)
  let t₃ := H.map (associator a b c).inv
  let t₄ := H.map (braiding (tensorObj a b) c)
  let t₅ := H.map (associator c a b).inv
  𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫
      u₁ ◁ u₂ ◁ (H.associativityCellInv c a b).hom ⊗≫
      u₁ ◁ (braidingNat (χ a b) (𝟙 (x c))).inv ▷ (χ c (tensorObj a b) ≫ t₅) ⊗≫
      u₁ ◁ (tensorHom (χ a b) (𝟙 (x c))) ◁ (H.braidingCell (tensorObj a b) c).inv ▷ t₅ ⊗≫
      (H.associativityCellInv a b c).hom ▷ (t₄ ≫ t₅) ⊗≫ 𝟙 (t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅) =
    𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫
      (hexagonatorReverse (x a) (x b) (x c)).hom ▷ (u₄ ≫ u₅) ⊗≫
      (tensorHom (𝟙 (x a)) (braiding (x b) (x c))) ◁ (associator (x a) (x c) (x b)).inv ◁
        ((compTensorRight (braiding (x a) (x c)) (χ c a) (x b)).hom ≫
          (tensorHom₂ (H.braidingCell a c).inv (𝟙 (𝟙 (x b)))) ≫
          (compTensorRight (χ a c) (H.map (braiding a c)) (x b)).inv) ▷ u₅ ⊗≫
      (tensorHom (𝟙 (x a)) (braiding (x b) (x c))) ◁ (associator (x a) (x c) (x b)).inv ◁
        (tensorHom (χ a c) (𝟙 (x b))) ◁ (H.tensorComparisonNatFirst (braiding a c) b).hom ⊗≫
      (tensorHom (𝟙 (x a)) (braiding (x b) (x c))) ◁ (H.associativityCellInv a c b).hom ▷
        H.map (tensorHom (braiding a c) (𝟙 b)) ⊗≫
      ((compTensorLeft (x a) (braiding (x b) (x c)) (χ c b)).hom ≫
          (tensorHom₂ (𝟙 (𝟙 (x a))) (H.braidingCell b c).inv) ≫
          (compTensorLeft (x a) (χ b c) (H.map (braiding b c))).inv) ▷
        (χ a (tensorObj c b) ≫ H.map (associator a c b).inv ≫ H.map (tensorHom (braiding a c) (𝟙
            b))) ⊗≫
      t₁ ◁ (H.tensorComparisonNatSecond a (braiding b c)).hom ▷
        (H.map (associator a c b).inv ≫ H.map (tensorHom (braiding a c) (𝟙 b))) ⊗≫
      t₁ ◁ t₂ ◁ ((H.mapComp₃ (tensorHom (𝟙 a) (braiding b c)) (associator a c b).inv
            (tensorHom (braiding a c) (𝟙 b))).inv ≫
          H.map₂ (hexagonatorReverse a b c).inv ≫
          (H.mapComp₃ _ _ _).hom) ⊗≫ 𝟙 (t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅)

/-- The equation (SHA1): `u` is compatible with the syllepses. -/
def SHA1 (a b : B) : Prop :=
  let x := fun e : B => H.obj e
  let χ := fun e e' : B => (H.tensorComparison e e').hom
  let t := braiding (x a) (x b) ≫ braiding (x b) (x a) ≫ χ a b
  𝟙 (χ a b) ⊗≫ (syllepsis (x a) (x b)).hom ▷ χ a b ⊗≫ 𝟙 t =
    𝟙 (χ a b) ⊗≫
      χ a b ◁ ((H.mapId (tensorObj a b)).inv ≫ H.map₂ (syllepsis a b).hom ≫ (H.mapComp _ _).hom) ⊗≫
      (H.braidingCell a b).hom ▷ H.map (braiding b a) ⊗≫
      braiding (x a) (x b) ◁ (H.braidingCell b a).hom ⊗≫ 𝟙 t

end SymmetricMonoidalHomomorphismData

open SymmetricMonoidalHomomorphismData in
/-- A symmetric monoidal homomorphism: homomorphism data whose modifications `ω`, `γ`, `δ`, `u`
satisfy the equations (HTA1), (HTA2), (BHA1), (BHA2) and (SHA1).




The book takes the equations from Gordon–Power–Street and McCrudden. -/
structure SymmetricMonoidalHomomorphism extends SymmetricMonoidalHomomorphismData B C where
  /-- The equation (HTA1). -/
  hta1 : ∀ a b c d : B, HTA1 toSymmetricMonoidalHomomorphismData a b c d
  /-- The equation (HTA2). -/
  hta2 : ∀ a b : B, HTA2 toSymmetricMonoidalHomomorphismData a b
  /-- The equation (BHA1). -/
  bha1 : ∀ a b c : B, BHA1 toSymmetricMonoidalHomomorphismData a b c
  /-- The equation (BHA2). -/
  bha2 : ∀ a b c : B, BHA2 toSymmetricMonoidalHomomorphismData a b c
  /-- The equation (SHA1). -/
  sha1 : ∀ a b : B, SHA1 toSymmetricMonoidalHomomorphismData a b

end Canon
