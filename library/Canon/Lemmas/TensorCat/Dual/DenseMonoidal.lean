/-
A monoidal structure on a category from its values on a monoidal category of generators.
-/
import Mathlib.CategoryTheory.Functor.Trifunctor
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Monoidal structures determined on generators

Let `X` be a monoidal category and `U : X ⥤ P` a functor such that every object of `P` is a
quotient of an object `U x`. Suppose given a functor of two variables `tens` on `P` that
preserves epimorphisms in each variable, an object `unit`, natural isomorphisms
`tens (U x, U y) ≅ U (x ⊗ y)` and `U (𝟙_ X) ≅ unit`, and natural isomorphisms on `P` for
associativity and for the two unit laws whose components at the objects `U x` are the images
of the associator and the unitors of `X` (`TensorCat.DenseMonoidalData U`). Then:

* `DenseMonoidalData.monoidalCategory`: these data form a monoidal structure on `P`; the
  pentagon and triangle identities hold on the objects `U x` because they hold in `X`, and
  on all objects because both sides are natural and the objects `U x` generate;
* `DenseMonoidalData.monoidal`: the functor `U` is monoidal for this structure.

The construction follows the one of the monoidal structure on a localized category in
Mathlib, where the objects `U x` exhaust `P` up to isomorphism; here they do so up to
quotients.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v₁ u₁ v u

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {P : Type u} [Category.{v} P]

/-- The data of a monoidal structure on `P` given on the objects `U x` for a functor
`U : X ⥤ P` from a monoidal category whose image generates `P` under quotients: a tensor
product functor, a unit object, isomorphisms `tens (U x, U y) ≅ U (x ⊗ y)` and
`U (𝟙_ X) ≅ unit`, and associativity and unit isomorphisms on `P` that are the images of
those of `X` on the objects `U x`. -/
structure DenseMonoidalData (U : X ⥤ P) where
  /-- The tensor product, as a functor of two variables. -/
  tens : P ⥤ P ⥤ P
  /-- The unit object. -/
  unit : P
  /-- The comparison of the image of the unit object of `X` with the unit object. -/
  ε : U.obj (𝟙_ X) ≅ unit
  /-- The comparison of the tensor product of two objects `U x`, `U y` with `U (x ⊗ y)`. -/
  μ (x y : X) : (tens.obj (U.obj x)).obj (U.obj y) ≅ U.obj (x ⊗ y)
  /-- The comparison isomorphism is natural in its first variable. -/
  μ_natural_left {x x' : X} (f : x ⟶ x') (y : X) :
    (tens.map (U.map f)).app (U.obj y) ≫ (μ x' y).hom = (μ x y).hom ≫ U.map (f ▷ y)
  /-- The comparison isomorphism is natural in its second variable. -/
  μ_natural_right (x : X) {y y' : X} (g : y ⟶ y') :
    (tens.obj (U.obj x)).map (U.map g) ≫ (μ x y').hom = (μ x y).hom ≫ U.map (x ◁ g)
  /-- The associativity isomorphism, natural in three variables. -/
  assoc : bifunctorComp₁₂ tens tens ≅ bifunctorComp₂₃ tens tens
  /-- On the objects `U x`, `U y`, `U z` the associativity isomorphism is the image of the
  associator of `X`. -/
  assoc_hom_app (x y z : X) :
    ((assoc.hom.app (U.obj x)).app (U.obj y)).app (U.obj z) =
      (tens.map (μ x y).hom).app (U.obj z) ≫ (μ (x ⊗ y) z).hom ≫ U.map (α_ x y z).hom ≫
        (μ x (y ⊗ z)).inv ≫ (tens.obj (U.obj x)).map (μ y z).inv
  /-- The left unit isomorphism. -/
  leftUnitor : tens.obj unit ≅ 𝟭 P
  /-- On an object `U x` the left unit isomorphism is the image of the left unitor of `X`. -/
  leftUnitor_hom_app (x : X) :
    leftUnitor.hom.app (U.obj x) =
      (tens.map ε.inv).app (U.obj x) ≫ (μ (𝟙_ X) x).hom ≫ U.map (λ_ x).hom
  /-- The right unit isomorphism. -/
  rightUnitor : tens.flip.obj unit ≅ 𝟭 P
  /-- On an object `U x` the right unit isomorphism is the image of the right unitor of
  `X`. -/
  rightUnitor_hom_app (x : X) :
    rightUnitor.hom.app (U.obj x) =
      (tens.obj (U.obj x)).map ε.inv ≫ (μ x (𝟙_ X)).hom ≫ U.map (ρ_ x).hom
  /-- Every object of `P` is a quotient of an object `U x`. -/
  exists_epi (p : P) : ∃ (x : X) (π : U.obj x ⟶ p), Epi π
  /-- The tensor product preserves epimorphisms in its first variable. -/
  epi_app {p p' : P} (f : p ⟶ p') (hf : Epi f) (q : P) : Epi ((tens.map f).app q)
  /-- The tensor product preserves epimorphisms in its second variable. -/
  epi_map (p : P) {q q' : P} (g : q ⟶ q') (hg : Epi g) : Epi ((tens.obj p).map g)

namespace DenseMonoidalData

variable {U : X ⥤ P}

/-- The category `P`, as the carrier of the monoidal structure given by the data `d`. -/
@[nolint unusedArguments]
def Carrier (_ : DenseMonoidalData U) : Type u := P

variable (d : DenseMonoidalData U)

/-- The carrier of the monoidal structure has the category structure of `P`. -/
instance : Category.{v} d.Carrier := inferInstanceAs (Category.{v} P)

/-- The functor `U`, with values in the carrier of the monoidal structure. -/
def toCarrier : X ⥤ d.Carrier := U

/-- The tensor product, the unit object, the associator and the unitors given by the data `d`. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct d.Carrier where
  tensorObj p q := (d.tens.obj p).obj q
  whiskerLeft p _ _ g := (d.tens.obj p).map g
  whiskerRight f q := (d.tens.map f).app q
  tensorUnit := d.unit
  associator p q r := ((d.assoc.app p).app q).app r
  leftUnitor p := d.leftUnitor.app p
  rightUnitor p := d.rightUnitor.app p

/-- Tensoring on the left with a fixed object takes identities to identities. -/
theorem whiskerLeft_id' (p q : d.Carrier) : p ◁ 𝟙 q = 𝟙 (p ⊗ q) :=
  (d.tens.obj p).map_id q

/-- Tensoring on the right with a fixed object takes identities to identities. -/
theorem id_whiskerRight' (p q : d.Carrier) : 𝟙 p ▷ q = 𝟙 (p ⊗ q) :=
  congrArg (fun t => t.app q) (d.tens.map_id p)

/-- Tensoring on the left with a fixed object is compatible with composition. -/
@[reassoc]
theorem whiskerLeft_comp' (p : d.Carrier) {q r s : d.Carrier} (f : q ⟶ r) (g : r ⟶ s) :
    p ◁ (f ≫ g) = p ◁ f ≫ p ◁ g :=
  (d.tens.obj p).map_comp f g

/-- Tensoring on the right with a fixed object is compatible with composition. -/
@[reassoc]
theorem comp_whiskerRight' {p q r : d.Carrier} (f : p ⟶ q) (g : q ⟶ r) (s : d.Carrier) :
    (f ≫ g) ▷ s = f ▷ s ≫ g ▷ s :=
  congrArg (fun t => t.app s) (d.tens.map_comp f g)

/-- Tensoring with a morphism on the left commutes with tensoring with a morphism on the
right: the tensor product is a functor of two variables. -/
@[reassoc]
theorem whisker_exchange' {p p' q q' : d.Carrier} (f : p ⟶ p') (g : q ⟶ q') :
    p ◁ g ≫ f ▷ q' = f ▷ q ≫ p' ◁ g :=
  (d.tens.map f).naturality g

/-- The associator is natural in its first variable. -/
@[reassoc]
theorem associator_naturality₁ {p p' : d.Carrier} (f : p ⟶ p') (q r : d.Carrier) :
    (f ▷ q) ▷ r ≫ (α_ p' q r).hom = (α_ p q r).hom ≫ f ▷ (q ⊗ r) :=
  congrArg (fun t => (t.app q).app r) (d.assoc.hom.naturality f)

/-- The associator is natural in its second variable. -/
@[reassoc]
theorem associator_naturality₂ (p : d.Carrier) {q q' : d.Carrier} (g : q ⟶ q')
    (r : d.Carrier) :
    (p ◁ g) ▷ r ≫ (α_ p q' r).hom = (α_ p q r).hom ≫ p ◁ (g ▷ r) :=
  congrArg (fun t => t.app r) ((d.assoc.hom.app p).naturality g)

/-- The associator is natural in its third variable. -/
@[reassoc]
theorem associator_naturality₃ (p q : d.Carrier) {r r' : d.Carrier} (h : r ⟶ r') :
    (p ⊗ q) ◁ h ≫ (α_ p q r').hom = (α_ p q r).hom ≫ p ◁ (q ◁ h) :=
  ((d.assoc.hom.app p).app q).naturality h

/-- The left unitor is natural. -/
theorem leftUnitor_naturality' {p q : d.Carrier} (f : p ⟶ q) :
    𝟙_ d.Carrier ◁ f ≫ (λ_ q).hom = (λ_ p).hom ≫ f :=
  d.leftUnitor.hom.naturality f

/-- The right unitor is natural. -/
theorem rightUnitor_naturality' {p q : d.Carrier} (f : p ⟶ q) :
    f ▷ 𝟙_ d.Carrier ≫ (ρ_ q).hom = (ρ_ p).hom ≫ f :=
  d.rightUnitor.hom.naturality f

/-- The comparison isomorphism of the tensor product of `U x` and `U y` with `U (x ⊗ y)`. -/
def μ' (x y : X) : d.toCarrier.obj x ⊗ d.toCarrier.obj y ≅ d.toCarrier.obj (x ⊗ y) :=
  d.μ x y

/-- The comparison isomorphism of the image of the unit object with the unit object. -/
def ε' : d.toCarrier.obj (𝟙_ X) ≅ 𝟙_ d.Carrier := d.ε

/-- The comparison isomorphism `U x ⊗ U y ≅ U (x ⊗ y)` is natural in `x`. -/
@[reassoc]
theorem μ'_natural_left {x x' : X} (f : x ⟶ x') (y : X) :
    d.toCarrier.map f ▷ d.toCarrier.obj y ≫ (d.μ' x' y).hom =
      (d.μ' x y).hom ≫ d.toCarrier.map (f ▷ y) :=
  d.μ_natural_left f y

/-- The comparison isomorphism `U x ⊗ U y ≅ U (x ⊗ y)` is natural in `y`. -/
theorem μ'_natural_right (x : X) {y y' : X} (g : y ⟶ y') :
    d.toCarrier.obj x ◁ d.toCarrier.map g ≫ (d.μ' x y').hom =
      (d.μ' x y).hom ≫ d.toCarrier.map (x ◁ g) :=
  d.μ_natural_right x g

/-- On the objects `U x`, `U y`, `U z` the associator is the image under `U` of the
associator of `X`, conjugated by the comparison isomorphisms. -/
theorem associator_hom_app (x y z : X) :
    (α_ (d.toCarrier.obj x) (d.toCarrier.obj y) (d.toCarrier.obj z)).hom =
      (d.μ' x y).hom ▷ d.toCarrier.obj z ≫ (d.μ' (x ⊗ y) z).hom ≫
        d.toCarrier.map (α_ x y z).hom ≫ (d.μ' x (y ⊗ z)).inv ≫
          d.toCarrier.obj x ◁ (d.μ' y z).inv :=
  d.assoc_hom_app x y z

/-- On an object `U x` the left unitor is the image under `U` of the left unitor of `X`,
composed with the comparison isomorphisms. -/
theorem leftUnitor_hom_app' (x : X) :
    (λ_ (d.toCarrier.obj x)).hom =
      (d.ε').inv ▷ d.toCarrier.obj x ≫ (d.μ' (𝟙_ X) x).hom ≫ d.toCarrier.map (λ_ x).hom :=
  d.leftUnitor_hom_app x

/-- On an object `U x` the right unitor is the image under `U` of the right unitor of `X`,
composed with the comparison isomorphisms. -/
theorem rightUnitor_hom_app' (x : X) :
    (ρ_ (d.toCarrier.obj x)).hom =
      d.toCarrier.obj x ◁ (d.ε').inv ≫ (d.μ' x (𝟙_ X)).hom ≫ d.toCarrier.map (ρ_ x).hom :=
  d.rightUnitor_hom_app x

/-- The hexagon relating the associator on the objects `U x`, `U y`, `U z`, the comparison
isomorphisms and the image of the associator of `X`: the associativity law of a monoidal
functor for `U`. -/
@[reassoc]
theorem associator_hom_app_comp (x y z : X) :
    (α_ (d.toCarrier.obj x) (d.toCarrier.obj y) (d.toCarrier.obj z)).hom ≫
        d.toCarrier.obj x ◁ (d.μ' y z).hom ≫ (d.μ' x (y ⊗ z)).hom =
      (d.μ' x y).hom ▷ d.toCarrier.obj z ≫ (d.μ' (x ⊗ y) z).hom ≫
        d.toCarrier.map (α_ x y z).hom := by
  rw [associator_hom_app]
  simp only [Category.assoc]
  rw [← d.whiskerLeft_comp'_assoc, Iso.inv_hom_id, d.whiskerLeft_id', Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

/-- Tensoring on the right with a fixed object preserves epimorphisms. -/
instance epi_whiskerRight {p p' : d.Carrier} (f : p ⟶ p') [Epi f] (q : d.Carrier) :
    Epi (f ▷ q) :=
  d.epi_app f ‹Epi f› q

/-- Tensoring on the left with a fixed object preserves epimorphisms. -/
instance epi_whiskerLeft (p : d.Carrier) {q q' : d.Carrier} (g : q ⟶ q') [Epi g] :
    Epi (p ◁ g) :=
  d.epi_map p g ‹Epi g›

/-- The pentagon identity passes to a quotient of the first object. -/
theorem pentagon_of_epi₁ {p p' : d.Carrier} (π : p ⟶ p') [Epi π] (q r s : d.Carrier)
    (h : Pentagon p q r s) : Pentagon p' q r s := by
  dsimp only [Pentagon] at h ⊢
  rw [← cancel_epi (((π ▷ q) ▷ r) ▷ s)]
  calc ((π ▷ q) ▷ r) ▷ s ≫ (α_ p' q r).hom ▷ s ≫ (α_ p' (q ⊗ r) s).hom ≫ p' ◁ (α_ q r s).hom
      = ((α_ p q r).hom ▷ s ≫ (α_ p (q ⊗ r) s).hom ≫ p ◁ (α_ q r s).hom) ≫
          π ▷ (q ⊗ (r ⊗ s)) := by
        rw [← d.comp_whiskerRight'_assoc, d.associator_naturality₁, d.comp_whiskerRight'_assoc,
          d.associator_naturality₁_assoc, ← d.whisker_exchange', Category.assoc, Category.assoc]
    _ = ((α_ (p ⊗ q) r s).hom ≫ (α_ p q (r ⊗ s)).hom) ≫ π ▷ (q ⊗ (r ⊗ s)) := by rw [h]
    _ = ((π ▷ q) ▷ r) ▷ s ≫ (α_ (p' ⊗ q) r s).hom ≫ (α_ p' q (r ⊗ s)).hom := by
        rw [d.associator_naturality₁_assoc, d.associator_naturality₁, Category.assoc]

/-- The pentagon identity passes to a quotient of the second object. -/
theorem pentagon_of_epi₂ (p : d.Carrier) {q q' : d.Carrier} (π : q ⟶ q') [Epi π]
    (r s : d.Carrier) (h : Pentagon p q r s) : Pentagon p q' r s := by
  dsimp only [Pentagon] at h ⊢
  rw [← cancel_epi (((p ◁ π) ▷ r) ▷ s)]
  calc ((p ◁ π) ▷ r) ▷ s ≫ (α_ p q' r).hom ▷ s ≫ (α_ p (q' ⊗ r) s).hom ≫ p ◁ (α_ q' r s).hom
      = ((α_ p q r).hom ▷ s ≫ (α_ p (q ⊗ r) s).hom ≫ p ◁ (α_ q r s).hom) ≫
          p ◁ (π ▷ (r ⊗ s)) := by
        rw [← d.comp_whiskerRight'_assoc, d.associator_naturality₂, d.comp_whiskerRight'_assoc,
          d.associator_naturality₂_assoc, ← d.whiskerLeft_comp', d.associator_naturality₁,
          d.whiskerLeft_comp', Category.assoc, Category.assoc]
    _ = ((α_ (p ⊗ q) r s).hom ≫ (α_ p q (r ⊗ s)).hom) ≫ p ◁ (π ▷ (r ⊗ s)) := by rw [h]
    _ = ((p ◁ π) ▷ r) ▷ s ≫ (α_ (p ⊗ q') r s).hom ≫ (α_ p q' (r ⊗ s)).hom := by
        rw [d.associator_naturality₁_assoc, d.associator_naturality₂, Category.assoc]

/-- The pentagon identity passes to a quotient of the third object. -/
theorem pentagon_of_epi₃ (p q : d.Carrier) {r r' : d.Carrier} (π : r ⟶ r') [Epi π]
    (s : d.Carrier) (h : Pentagon p q r s) : Pentagon p q r' s := by
  dsimp only [Pentagon] at h ⊢
  rw [← cancel_epi (((p ⊗ q) ◁ π) ▷ s)]
  calc ((p ⊗ q) ◁ π) ▷ s ≫ (α_ p q r').hom ▷ s ≫ (α_ p (q ⊗ r') s).hom ≫ p ◁ (α_ q r' s).hom
      = ((α_ p q r).hom ▷ s ≫ (α_ p (q ⊗ r) s).hom ≫ p ◁ (α_ q r s).hom) ≫
          p ◁ (q ◁ (π ▷ s)) := by
        rw [← d.comp_whiskerRight'_assoc, d.associator_naturality₃, d.comp_whiskerRight'_assoc,
          d.associator_naturality₂_assoc, ← d.whiskerLeft_comp', d.associator_naturality₂,
          d.whiskerLeft_comp', Category.assoc, Category.assoc]
    _ = ((α_ (p ⊗ q) r s).hom ≫ (α_ p q (r ⊗ s)).hom) ≫ p ◁ (q ◁ (π ▷ s)) := by rw [h]
    _ = ((p ⊗ q) ◁ π) ▷ s ≫ (α_ (p ⊗ q) r' s).hom ≫ (α_ p q (r' ⊗ s)).hom := by
        rw [d.associator_naturality₂_assoc, d.associator_naturality₃, Category.assoc]

/-- The pentagon identity passes to a quotient of the fourth object. -/
theorem pentagon_of_epi₄ (p q r : d.Carrier) {s s' : d.Carrier} (π : s ⟶ s') [Epi π]
    (h : Pentagon p q r s) : Pentagon p q r s' := by
  dsimp only [Pentagon] at h ⊢
  rw [← cancel_epi (((p ⊗ q) ⊗ r) ◁ π)]
  calc ((p ⊗ q) ⊗ r) ◁ π ≫ (α_ p q r).hom ▷ s' ≫ (α_ p (q ⊗ r) s').hom ≫ p ◁ (α_ q r s').hom
      = ((α_ p q r).hom ▷ s ≫ (α_ p (q ⊗ r) s).hom ≫ p ◁ (α_ q r s).hom) ≫
          p ◁ (q ◁ (r ◁ π)) := by
        rw [d.whisker_exchange'_assoc, d.associator_naturality₃_assoc, ← d.whiskerLeft_comp',
          d.associator_naturality₃, d.whiskerLeft_comp', Category.assoc, Category.assoc]
    _ = ((α_ (p ⊗ q) r s).hom ≫ (α_ p q (r ⊗ s)).hom) ≫ p ◁ (q ◁ (r ◁ π)) := by rw [h]
    _ = ((p ⊗ q) ⊗ r) ◁ π ≫ (α_ (p ⊗ q) r s').hom ≫ (α_ p q (r ⊗ s')).hom := by
        rw [d.associator_naturality₃_assoc, d.associator_naturality₃, Category.assoc]

/-- The tensor product with a fixed object on the left, applied to an isomorphism. -/
def whiskerLeftIso' (p : d.Carrier) {q r : d.Carrier} (f : q ≅ r) : p ⊗ q ≅ p ⊗ r :=
  (d.tens.obj p).mapIso f

/-- The tensor product with a fixed object on the right, applied to an isomorphism. -/
def whiskerRightIso' {p q : d.Carrier} (f : p ≅ q) (r : d.Carrier) : p ⊗ r ≅ q ⊗ r :=
  (d.tens.mapIso f).app r

/-- The pentagon identity holds on objects of the form `U x`, as the image of the pentagon
identity of `X`. -/
theorem pentagon_app (x₁ x₂ x₃ x₄ : X) :
    Pentagon (d.toCarrier.obj x₁) (d.toCarrier.obj x₂) (d.toCarrier.obj x₃)
      (d.toCarrier.obj x₄) := by
  dsimp only [Pentagon]
  have hR : ((α_ (d.toCarrier.obj x₁ ⊗ d.toCarrier.obj x₂) (d.toCarrier.obj x₃)
        (d.toCarrier.obj x₄)).hom ≫
      (α_ (d.toCarrier.obj x₁) (d.toCarrier.obj x₂)
        (d.toCarrier.obj x₃ ⊗ d.toCarrier.obj x₄)).hom) ≫
        d.toCarrier.obj x₁ ◁ (d.toCarrier.obj x₂ ◁ (d.μ' x₃ x₄).hom) ≫
          d.toCarrier.obj x₁ ◁ (d.μ' x₂ (x₃ ⊗ x₄)).hom ≫ (d.μ' x₁ (x₂ ⊗ (x₃ ⊗ x₄))).hom =
      (((d.μ' x₁ x₂).hom ▷ d.toCarrier.obj x₃) ▷ d.toCarrier.obj x₄ ≫
        (d.μ' (x₁ ⊗ x₂) x₃).hom ▷ d.toCarrier.obj x₄ ≫ (d.μ' ((x₁ ⊗ x₂) ⊗ x₃) x₄).hom) ≫
        d.toCarrier.map ((α_ (x₁ ⊗ x₂) x₃ x₄).hom ≫ (α_ x₁ x₂ (x₃ ⊗ x₄)).hom) := by
    simp only [Category.assoc]
    rw [← d.associator_naturality₃_assoc, d.associator_hom_app_comp,
      d.whisker_exchange'_assoc, ← d.associator_naturality₁_assoc,
      d.associator_hom_app_comp_assoc, Functor.map_comp]
  have hL : ((α_ (d.toCarrier.obj x₁) (d.toCarrier.obj x₂) (d.toCarrier.obj x₃)).hom ▷
        d.toCarrier.obj x₄ ≫
      (α_ (d.toCarrier.obj x₁) (d.toCarrier.obj x₂ ⊗ d.toCarrier.obj x₃)
        (d.toCarrier.obj x₄)).hom ≫
      d.toCarrier.obj x₁ ◁ (α_ (d.toCarrier.obj x₂) (d.toCarrier.obj x₃)
        (d.toCarrier.obj x₄)).hom) ≫
        d.toCarrier.obj x₁ ◁ (d.toCarrier.obj x₂ ◁ (d.μ' x₃ x₄).hom) ≫
          d.toCarrier.obj x₁ ◁ (d.μ' x₂ (x₃ ⊗ x₄)).hom ≫ (d.μ' x₁ (x₂ ⊗ (x₃ ⊗ x₄))).hom =
      (((d.μ' x₁ x₂).hom ▷ d.toCarrier.obj x₃) ▷ d.toCarrier.obj x₄ ≫
        (d.μ' (x₁ ⊗ x₂) x₃).hom ▷ d.toCarrier.obj x₄ ≫ (d.μ' ((x₁ ⊗ x₂) ⊗ x₃) x₄).hom) ≫
        d.toCarrier.map ((α_ x₁ x₂ x₃).hom ▷ x₄ ≫ (α_ x₁ (x₂ ⊗ x₃) x₄).hom ≫
          x₁ ◁ (α_ x₂ x₃ x₄).hom) := by
    simp only [Category.assoc]
    rw [← d.whiskerLeft_comp'_assoc, ← d.whiskerLeft_comp'_assoc]
    simp only [Category.assoc]
    rw [d.associator_hom_app_comp, d.whiskerLeft_comp', d.whiskerLeft_comp']
    simp only [Category.assoc]
    rw [d.μ'_natural_right, ← d.associator_naturality₂_assoc, d.associator_hom_app_comp_assoc,
      ← d.comp_whiskerRight'_assoc, ← d.comp_whiskerRight'_assoc]
    simp only [Category.assoc]
    rw [d.associator_hom_app_comp, d.comp_whiskerRight', d.comp_whiskerRight']
    simp only [Category.assoc]
    rw [d.μ'_natural_left_assoc, Functor.map_comp, Functor.map_comp]
  let Φ := d.whiskerLeftIso' (d.toCarrier.obj x₁)
      (d.whiskerLeftIso' (d.toCarrier.obj x₂) (d.μ' x₃ x₄)) ≪≫
    d.whiskerLeftIso' (d.toCarrier.obj x₁) (d.μ' x₂ (x₃ ⊗ x₄)) ≪≫ d.μ' x₁ (x₂ ⊗ (x₃ ⊗ x₄))
  rw [← cancel_mono Φ.hom]
  refine (hL.trans ?_).trans hR.symm
  rw [MonoidalCategory.pentagon]

/-- The pentagon identity holds for all objects of `P`: every object is a quotient of an
object `U x`. -/
theorem pentagon' (p q r s : d.Carrier) : Pentagon p q r s := by
  obtain ⟨x₁, π₁, h₁⟩ := d.exists_epi p
  obtain ⟨x₂, π₂, h₂⟩ := d.exists_epi q
  obtain ⟨x₃, π₃, h₃⟩ := d.exists_epi r
  obtain ⟨x₄, π₄, h₄⟩ := d.exists_epi s
  have e₁ : @Epi d.Carrier _ _ _ π₁ := h₁
  have e₂ : @Epi d.Carrier _ _ _ π₂ := h₂
  have e₃ : @Epi d.Carrier _ _ _ π₃ := h₃
  have e₄ : @Epi d.Carrier _ _ _ π₄ := h₄
  exact d.pentagon_of_epi₄ _ _ _ π₄ (d.pentagon_of_epi₃ _ _ π₃ _
    (d.pentagon_of_epi₂ _ π₂ _ _ (d.pentagon_of_epi₁ π₁ _ _ _ (d.pentagon_app x₁ x₂ x₃ x₄))))

/-- The triangle identity passes to a quotient of the first object. -/
theorem triangle_of_epi₁ {p p' : d.Carrier} (π : p ⟶ p') [Epi π] (q : d.Carrier)
    (h : (α_ p (𝟙_ d.Carrier) q).hom ≫ p ◁ (λ_ q).hom = (ρ_ p).hom ▷ q) :
    (α_ p' (𝟙_ d.Carrier) q).hom ≫ p' ◁ (λ_ q).hom = (ρ_ p').hom ▷ q := by
  rw [← cancel_epi ((π ▷ 𝟙_ d.Carrier) ▷ q), d.associator_naturality₁_assoc,
    ← d.whisker_exchange', reassoc_of% h, ← d.comp_whiskerRight', ← d.comp_whiskerRight',
    d.rightUnitor_naturality']

/-- The triangle identity passes to a quotient of the second object. -/
theorem triangle_of_epi₂ (p : d.Carrier) {q q' : d.Carrier} (π : q ⟶ q') [Epi π]
    (h : (α_ p (𝟙_ d.Carrier) q).hom ≫ p ◁ (λ_ q).hom = (ρ_ p).hom ▷ q) :
    (α_ p (𝟙_ d.Carrier) q').hom ≫ p ◁ (λ_ q').hom = (ρ_ p).hom ▷ q' := by
  rw [← cancel_epi ((p ⊗ 𝟙_ d.Carrier) ◁ π), d.associator_naturality₃_assoc,
    ← d.whiskerLeft_comp', d.leftUnitor_naturality', d.whiskerLeft_comp', reassoc_of% h,
    d.whisker_exchange']

/-- The triangle identity holds on objects of the form `U x`, as the image of the triangle
identity of `X`. -/
theorem triangle_app (x y : X) :
    (α_ (d.toCarrier.obj x) (𝟙_ d.Carrier) (d.toCarrier.obj y)).hom ≫
        d.toCarrier.obj x ◁ (λ_ (d.toCarrier.obj y)).hom =
      (ρ_ (d.toCarrier.obj x)).hom ▷ d.toCarrier.obj y := by
  have hl : (d.ε').hom ▷ d.toCarrier.obj y ≫ (λ_ (d.toCarrier.obj y)).hom =
      (d.μ' (𝟙_ X) y).hom ≫ d.toCarrier.map (λ_ y).hom := by
    rw [leftUnitor_hom_app', ← d.comp_whiskerRight'_assoc, Iso.hom_inv_id, d.id_whiskerRight',
      Category.id_comp]
  have hr : d.toCarrier.obj x ◁ (d.ε').hom ≫ (ρ_ (d.toCarrier.obj x)).hom =
      (d.μ' x (𝟙_ X)).hom ≫ d.toCarrier.map (ρ_ x).hom := by
    rw [rightUnitor_hom_app', ← d.whiskerLeft_comp'_assoc, Iso.hom_inv_id, d.whiskerLeft_id',
      Category.id_comp]
  let Ψ := d.whiskerRightIso' (d.whiskerLeftIso' (d.toCarrier.obj x) d.ε') (d.toCarrier.obj y)
  rw [← cancel_epi Ψ.hom, ← cancel_mono (d.μ' x y).hom]
  change ((d.toCarrier.obj x ◁ (d.ε').hom) ▷ d.toCarrier.obj y ≫ _) ≫ _ =
    ((d.toCarrier.obj x ◁ (d.ε').hom) ▷ d.toCarrier.obj y ≫ _) ≫ _
  rw [d.associator_naturality₂_assoc, ← d.whiskerLeft_comp', hl, d.whiskerLeft_comp',
    ← d.comp_whiskerRight', hr, d.comp_whiskerRight']
  simp only [Category.assoc]
  rw [d.μ'_natural_right, d.associator_hom_app_comp_assoc, d.μ'_natural_left,
    ← Functor.map_comp, MonoidalCategory.triangle]

/-- The triangle identity holds for all objects of `P`: every object is a quotient of an
object `U x`. -/
theorem triangle' (p q : d.Carrier) :
    (α_ p (𝟙_ d.Carrier) q).hom ≫ p ◁ (λ_ q).hom = (ρ_ p).hom ▷ q := by
  obtain ⟨x₁, π₁, h₁⟩ := d.exists_epi p
  obtain ⟨x₂, π₂, h₂⟩ := d.exists_epi q
  have e₁ : @Epi d.Carrier _ _ _ π₁ := h₁
  have e₂ : @Epi d.Carrier _ _ _ π₂ := h₂
  exact d.triangle_of_epi₂ _ π₂ (d.triangle_of_epi₁ π₁ _ (d.triangle_app x₁ x₂))

/-- The tensor product of two morphisms is the composite of the two whiskerings. -/
theorem tensorHom_def' {p p' q q' : d.Carrier} (f : p ⟶ p') (g : q ⟶ q') :
    f ⊗ₘ g = f ▷ q ≫ p' ◁ g :=
  rfl

/-- The data `d` form a monoidal structure: the pentagon and triangle identities hold on
the objects `U x`, which generate under quotients. -/
instance : MonoidalCategory d.Carrier where
  tensorHom_def _ _ := rfl
  id_tensorHom_id p q := by
    rw [tensorHom_def', d.id_whiskerRight', d.whiskerLeft_id', Category.id_comp]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    rw [tensorHom_def', tensorHom_def', tensorHom_def', d.comp_whiskerRight',
      d.whiskerLeft_comp', Category.assoc, Category.assoc, d.whisker_exchange'_assoc]
  whiskerLeft_id := d.whiskerLeft_id'
  id_whiskerRight := d.id_whiskerRight'
  associator_naturality f₁ f₂ f₃ := by
    simp only [tensorHom_def', d.comp_whiskerRight', d.whiskerLeft_comp', Category.assoc]
    rw [d.associator_naturality₃, d.associator_naturality₂_assoc,
      d.associator_naturality₁_assoc]
  leftUnitor_naturality := d.leftUnitor_naturality'
  rightUnitor_naturality := d.rightUnitor_naturality'
  pentagon := d.pentagon'
  triangle := d.triangle'

/-- The functor `U` is monoidal, with the comparison isomorphisms of `d` as its structure. -/
instance : d.toCarrier.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := d.ε'.symm
      μIso := d.μ'
      μIso_hom_natural_left := fun f y => d.μ'_natural_left f y
      μIso_hom_natural_right := fun x f => d.μ'_natural_right x f
      associativity := fun x y z => (d.associator_hom_app_comp x y z).symm
      left_unitality := d.leftUnitor_hom_app'
      right_unitality := d.rightUnitor_hom_app' }

/-- The monoidal structure on `P` given by the data `d`: the tensor product is `d.tens` and
the unit object is `d.unit`. -/
@[instance_reducible]
def monoidalCategory : MonoidalCategory P :=
  inferInstanceAs (MonoidalCategory d.Carrier)

/-- The functor `U` is monoidal for the monoidal structure on `P` given by the data `d`,
with the isomorphisms `d.μ` and `d.ε` as its structure. -/
@[instance_reducible]
def monoidal : @Functor.Monoidal X _ _ P _ d.monoidalCategory U :=
  inferInstanceAs d.toCarrier.Monoidal

end DenseMonoidalData

end TensorCat
