/-
A left action of a monoidal category on a category from its values on generators.
-/
import Mathlib.CategoryTheory.Functor.Trifunctor
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Left actions determined on generators

Let `X` be a monoidal category acting on the left on a category `Y`, let `U : X ⥤ A` be a
monoidal functor such that every object of `A` is a quotient of an object `U x`, and let
`V : Y ⥤ P` be a functor such that every object of `P` is a quotient of an object `V y`.
Suppose given a functor of two variables `act : A ⥤ P ⥤ P` that preserves epimorphisms in
each variable, natural isomorphisms `act (U x, V y) ≅ V (x ⊙ₗ y)`, and natural isomorphisms
`act (a ⊗ b, p) ≅ act (a, act (b, p))` and `act (𝟙, p) ≅ p` whose components at the objects
`U x` and `V y` are the images under `V` of the associator and the unit isomorphism of the
action of `X` on `Y` (`TensorCat.DenseLeftActionData U V`). Then:

* `DenseLeftActionData.monoidalLeftAction`: these data form a left action of `A` on `P`; the
  pentagon and the two unit identities hold on the objects `U x` and `V y` because they hold
  for the action of `X` on `Y`, and on all objects because both sides are natural and these
  objects generate;
* `DenseLeftActionData.actionAssocIso_hom_app_comp`, `DenseLeftActionData.actionUnitIso_hom_app`:
  for this action the functor `V` is a module functor over `U`, with the given isomorphisms
  `U x ⊙ₗ V y ≅ V (x ⊙ₗ y)` as its structure.

The case `V = 𝟭` gives the extension of an action of `X` on `P` along `U`; the case where
`U` and `V` are the universal functors of two Deligne tensor products gives the action of a
product of tensor categories on a product of module categories.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxMonoidal

universe v₁ u₁ v₂ u₂ v₃ u₃ v u

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {A : Type u₂} [Category.{v₂} A] [MonoidalCategory A]
  {Y : Type u₃} [Category.{v₃} Y] [MonoidalLeftAction X Y]
  {P : Type u} [Category.{v} P]

/-- The data of a left action of a monoidal category `A` on a category `P`, given on
generators: for a monoidal functor `U : X ⥤ A` and a functor `V : Y ⥤ P` from a category
with a left action of `X`, whose images generate `A` and `P` under quotients, an action
functor `act : A ⥤ P ⥤ P`, isomorphisms `act (U x, V y) ≅ V (x ⊙ₗ y)`, and associativity
and unit isomorphisms for `act` that are the images under `V` of those of the action of `X`
on `Y` at the objects `U x` and `V y`. -/
structure DenseLeftActionData (U : X ⥤ A) [U.Monoidal] (V : Y ⥤ P) where
  /-- The action, as a functor of two variables. -/
  act : A ⥤ P ⥤ P
  /-- The comparison of the action of `U x` on `V y` with `V (x ⊙ₗ y)`. -/
  φ (x : X) (y : Y) : (act.obj (U.obj x)).obj (V.obj y) ≅ V.obj (x ⊙ₗ y)
  /-- The comparison isomorphism is natural in its first variable. -/
  φ_natural_left {x x' : X} (f : x ⟶ x') (y : Y) :
    (act.map (U.map f)).app (V.obj y) ≫ (φ x' y).hom = (φ x y).hom ≫ V.map (f ⊵ₗ y)
  /-- The comparison isomorphism is natural in its second variable. -/
  φ_natural_right (x : X) {y y' : Y} (g : y ⟶ y') :
    (act.obj (U.obj x)).map (V.map g) ≫ (φ x y').hom = (φ x y).hom ≫ V.map (x ⊴ₗ g)
  /-- The associativity isomorphism of the action, natural in three variables. -/
  assoc : bifunctorComp₁₂ (curriedTensor A) act ≅ bifunctorComp₂₃ act act
  /-- On the objects `U x`, `U x'`, `V y` the associativity isomorphism is the image of the
  associativity isomorphism of the action of `X` on `Y`. -/
  assoc_hom_app (x x' : X) (y : Y) :
    ((assoc.hom.app (U.obj x)).app (U.obj x')).app (V.obj y) =
      (act.map (μ U x x')).app (V.obj y) ≫ (φ (x ⊗ x') y).hom ≫ V.map (αₗ x x' y).hom ≫
        (φ x (x' ⊙ₗ y)).inv ≫ (act.obj (U.obj x)).map (φ x' y).inv
  /-- The unit isomorphism of the action. -/
  unitIso : act.obj (𝟙_ A) ≅ 𝟭 P
  /-- On an object `V y` the unit isomorphism is the image of the unit isomorphism of the
  action of `X` on `Y`. -/
  unitIso_hom_app (y : Y) :
    unitIso.hom.app (V.obj y) =
      (act.map (ε U)).app (V.obj y) ≫ (φ (𝟙_ X) y).hom ≫ V.map (λₗ y).hom
  /-- Every object of `A` is a quotient of an object `U x`. -/
  exists_epi_left (a : A) : ∃ (x : X) (π : U.obj x ⟶ a), Epi π
  /-- Every object of `P` is a quotient of an object `V y`. -/
  exists_epi_right (p : P) : ∃ (y : Y) (π : V.obj y ⟶ p), Epi π
  /-- The tensor product of `A` preserves epimorphisms in its first variable. -/
  epi_whiskerRight {a a' : A} (f : a ⟶ a') (hf : Epi f) (b : A) : Epi (f ▷ b)
  /-- The tensor product of `A` preserves epimorphisms in its second variable. -/
  epi_whiskerLeft (a : A) {b b' : A} (g : b ⟶ b') (hg : Epi g) : Epi (a ◁ g)
  /-- The action preserves epimorphisms in its first variable. -/
  epi_app {a a' : A} (f : a ⟶ a') (hf : Epi f) (p : P) : Epi ((act.map f).app p)
  /-- The action preserves epimorphisms in its second variable. -/
  epi_map (a : A) {p p' : P} (g : p ⟶ p') (hg : Epi g) : Epi ((act.obj a).map g)

namespace DenseLeftActionData

variable {U : X ⥤ A} [U.Monoidal] {V : Y ⥤ P}

/-- The category `P`, as the carrier of the action given by the data `d`. -/
@[nolint unusedArguments]
def Carrier (_ : DenseLeftActionData U V) : Type u := P

variable (d : DenseLeftActionData U V)

/-- The carrier of the action has the category structure of `P`. -/
instance : Category.{v} d.Carrier := inferInstanceAs (Category.{v} P)

/-- The functor `V`, with values in the carrier of the action. -/
def toCarrier : Y ⥤ d.Carrier := V

/-- The action, the associativity isomorphism and the unit isomorphism given by the data
`d`. -/
instance monoidalLeftActionStruct : MonoidalLeftActionStruct A d.Carrier where
  actionObj a p := (d.act.obj a).obj p
  actionHomLeft f p := (d.act.map f).app p
  actionHomRight a _ _ g := (d.act.obj a).map g
  actionAssocIso a b p := ((d.assoc.app a).app b).app p
  actionUnitIso p := d.unitIso.app p

/-- Acting with a fixed object takes identities to identities. -/
theorem actionHomRight_id' (a : A) (p : d.Carrier) : a ⊴ₗ 𝟙 p = 𝟙 (a ⊙ₗ p) :=
  (d.act.obj a).map_id p

/-- Acting on a fixed object takes identities to identities. -/
theorem id_actionHomLeft' (a : A) (p : d.Carrier) : 𝟙 a ⊵ₗ p = 𝟙 (a ⊙ₗ p) :=
  congrArg (fun t => t.app p) (d.act.map_id a)

/-- Acting with a fixed object is compatible with composition. -/
@[reassoc]
theorem actionHomRight_comp' (a : A) {p q r : d.Carrier} (f : p ⟶ q) (g : q ⟶ r) :
    a ⊴ₗ (f ≫ g) = a ⊴ₗ f ≫ a ⊴ₗ g :=
  (d.act.obj a).map_comp f g

/-- Acting on a fixed object is compatible with composition. -/
@[reassoc]
theorem comp_actionHomLeft' {a b c : A} (f : a ⟶ b) (g : b ⟶ c) (p : d.Carrier) :
    (f ≫ g) ⊵ₗ p = f ⊵ₗ p ≫ g ⊵ₗ p :=
  congrArg (fun t => t.app p) (d.act.map_comp f g)

/-- Acting with a morphism of `A` commutes with acting on a morphism of `P`: the action is
a functor of two variables. -/
@[reassoc]
theorem action_exchange' {a a' : A} (f : a ⟶ a') {p q : d.Carrier} (g : p ⟶ q) :
    a ⊴ₗ g ≫ f ⊵ₗ q = f ⊵ₗ p ≫ a' ⊴ₗ g :=
  (d.act.map f).naturality g

/-- The associativity isomorphism is natural in its first variable. -/
@[reassoc]
theorem actionAssocIso_naturality₁ {a a' : A} (f : a ⟶ a') (b : A) (p : d.Carrier) :
    (f ▷ b) ⊵ₗ p ≫ (αₗ a' b p).hom = (αₗ a b p).hom ≫ f ⊵ₗ (b ⊙ₗ p) :=
  congrArg (fun t => (t.app b).app p) (d.assoc.hom.naturality f)

/-- The associativity isomorphism is natural in its second variable. -/
@[reassoc]
theorem actionAssocIso_naturality₂ (a : A) {b b' : A} (g : b ⟶ b') (p : d.Carrier) :
    (a ◁ g) ⊵ₗ p ≫ (αₗ a b' p).hom = (αₗ a b p).hom ≫ a ⊴ₗ (g ⊵ₗ p) :=
  congrArg (fun t => t.app p) ((d.assoc.hom.app a).naturality g)

/-- The associativity isomorphism is natural in its third variable. -/
@[reassoc]
theorem actionAssocIso_naturality₃ (a b : A) {p q : d.Carrier} (h : p ⟶ q) :
    (a ⊗ b) ⊴ₗ h ≫ (αₗ a b q).hom = (αₗ a b p).hom ≫ a ⊴ₗ (b ⊴ₗ h) :=
  ((d.assoc.hom.app a).app b).naturality h

/-- The unit isomorphism is natural. -/
theorem actionUnitIso_naturality' {p q : d.Carrier} (f : p ⟶ q) :
    𝟙_ A ⊴ₗ f ≫ (λₗ q).hom = (λₗ p).hom ≫ f :=
  d.unitIso.hom.naturality f

/-- The comparison isomorphism of the action of `U x` on `V y` with `V (x ⊙ₗ y)`. -/
def φ' (x : X) (y : Y) : U.obj x ⊙ₗ d.toCarrier.obj y ≅ d.toCarrier.obj (x ⊙ₗ y) :=
  d.φ x y

/-- The comparison isomorphism `U x ⊙ₗ V y ≅ V (x ⊙ₗ y)` is natural in `x`. -/
@[reassoc]
theorem φ'_natural_left {x x' : X} (f : x ⟶ x') (y : Y) :
    U.map f ⊵ₗ d.toCarrier.obj y ≫ (d.φ' x' y).hom =
      (d.φ' x y).hom ≫ d.toCarrier.map (f ⊵ₗ y) :=
  d.φ_natural_left f y

/-- The comparison isomorphism `U x ⊙ₗ V y ≅ V (x ⊙ₗ y)` is natural in `y`. -/
@[reassoc]
theorem φ'_natural_right (x : X) {y y' : Y} (g : y ⟶ y') :
    U.obj x ⊴ₗ d.toCarrier.map g ≫ (d.φ' x y').hom =
      (d.φ' x y).hom ≫ d.toCarrier.map (x ⊴ₗ g) :=
  d.φ_natural_right x g

/-- On the objects `U x`, `U x'`, `V y` the associativity isomorphism of the action is the
image under `V` of that of the action of `X` on `Y`, conjugated by the comparison
isomorphisms. -/
theorem actionAssocIso_hom_app (x x' : X) (y : Y) :
    (αₗ (U.obj x) (U.obj x') (d.toCarrier.obj y)).hom =
      μ U x x' ⊵ₗ d.toCarrier.obj y ≫ (d.φ' (x ⊗ x') y).hom ≫
        d.toCarrier.map (αₗ x x' y).hom ≫ (d.φ' x (x' ⊙ₗ y)).inv ≫
          U.obj x ⊴ₗ (d.φ' x' y).inv :=
  d.assoc_hom_app x x' y

/-- On an object `V y` the unit isomorphism of the action is the image under `V` of that of
the action of `X` on `Y`, composed with the comparison isomorphisms. -/
theorem actionUnitIso_hom_app (y : Y) :
    (λₗ (d.toCarrier.obj y)).hom =
      ε U ⊵ₗ d.toCarrier.obj y ≫ (d.φ' (𝟙_ X) y).hom ≫ d.toCarrier.map (λₗ y).hom :=
  d.unitIso_hom_app y

/-- The hexagon relating the associativity isomorphism of the action on the objects `U x`,
`U x'`, `V y`, the comparison isomorphisms and the image of the associativity isomorphism of
the action of `X` on `Y`: the associativity law of a module functor for `V`. -/
@[reassoc]
theorem actionAssocIso_hom_app_comp (x x' : X) (y : Y) :
    (αₗ (U.obj x) (U.obj x') (d.toCarrier.obj y)).hom ≫
        U.obj x ⊴ₗ (d.φ' x' y).hom ≫ (d.φ' x (x' ⊙ₗ y)).hom =
      μ U x x' ⊵ₗ d.toCarrier.obj y ≫ (d.φ' (x ⊗ x') y).hom ≫
        d.toCarrier.map (αₗ x x' y).hom := by
  rw [actionAssocIso_hom_app]
  simp only [Category.assoc]
  rw [← d.actionHomRight_comp'_assoc, Iso.inv_hom_id, d.actionHomRight_id', Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

/-- The associativity law of a module functor for `V`, in terms of the inverses of the
comparison isomorphisms and of the comultiplication of the monoidal functor `U`. -/
theorem actionAssocIso_inv_app_comp (x x' : X) (y : Y) :
    d.toCarrier.map (αₗ x x' y).hom ≫ (d.φ' x (x' ⊙ₗ y)).inv ≫ U.obj x ⊴ₗ (d.φ' x' y).inv =
      (d.φ' (x ⊗ x') y).inv ≫ Functor.OplaxMonoidal.δ U x x' ⊵ₗ d.toCarrier.obj y ≫
        (αₗ (U.obj x) (U.obj x') (d.toCarrier.obj y)).hom := by
  rw [actionAssocIso_hom_app, ← d.comp_actionHomLeft'_assoc, Functor.Monoidal.δ_μ,
    d.id_actionHomLeft', Category.id_comp, Iso.inv_hom_id_assoc]

/-- The unit law of a module functor for `V`, in terms of the inverse of the comparison
isomorphism and of the counit of the monoidal functor `U`. -/
theorem actionUnitIso_inv_app_comp (y : Y) :
    (d.φ' (𝟙_ X) y).inv ≫ Functor.OplaxMonoidal.η U ⊵ₗ d.toCarrier.obj y ≫
        (λₗ (d.toCarrier.obj y)).hom =
      d.toCarrier.map (λₗ y).hom := by
  rw [actionUnitIso_hom_app, ← d.comp_actionHomLeft'_assoc, Functor.Monoidal.η_ε,
    d.id_actionHomLeft', Category.id_comp, Iso.inv_hom_id_assoc]

/-- Acting on a fixed object preserves epimorphisms. -/
instance epi_actionHomLeft {a a' : A} (f : a ⟶ a') [Epi f] (p : d.Carrier) : Epi (f ⊵ₗ p) :=
  d.epi_app f ‹Epi f› p

/-- Acting with a fixed object preserves epimorphisms. -/
instance epi_actionHomRight (a : A) {p q : d.Carrier} (g : p ⟶ q) [Epi g] : Epi (a ⊴ₗ g) :=
  d.epi_map a g ‹Epi g›

/-- The pentagon identity of the action passes to a quotient of the first object. -/
theorem pentagon_of_epi₁ {a₁ a₁' : A} (π : a₁ ⟶ a₁') [Epi π] (a₂ a₃ : A) (p : d.Carrier)
    (h : (α_ a₁ a₂ a₃).hom ⊵ₗ p ≫ (αₗ a₁ (a₂ ⊗ a₃) p).hom ≫ a₁ ⊴ₗ (αₗ a₂ a₃ p).hom =
      (αₗ (a₁ ⊗ a₂) a₃ p).hom ≫ (αₗ a₁ a₂ (a₃ ⊙ₗ p)).hom) :
    (α_ a₁' a₂ a₃).hom ⊵ₗ p ≫ (αₗ a₁' (a₂ ⊗ a₃) p).hom ≫ a₁' ⊴ₗ (αₗ a₂ a₃ p).hom =
      (αₗ (a₁' ⊗ a₂) a₃ p).hom ≫ (αₗ a₁' a₂ (a₃ ⊙ₗ p)).hom := by
  have e₁ : Epi (π ▷ a₂) := d.epi_whiskerRight π ‹Epi π› a₂
  have e₂ : Epi ((π ▷ a₂) ▷ a₃) := d.epi_whiskerRight _ e₁ a₃
  rw [← cancel_epi (((π ▷ a₂) ▷ a₃) ⊵ₗ p)]
  calc ((π ▷ a₂) ▷ a₃) ⊵ₗ p ≫ (α_ a₁' a₂ a₃).hom ⊵ₗ p ≫ (αₗ a₁' (a₂ ⊗ a₃) p).hom ≫
        a₁' ⊴ₗ (αₗ a₂ a₃ p).hom
      = ((α_ a₁ a₂ a₃).hom ⊵ₗ p ≫ (αₗ a₁ (a₂ ⊗ a₃) p).hom ≫ a₁ ⊴ₗ (αₗ a₂ a₃ p).hom) ≫
          π ⊵ₗ (a₂ ⊙ₗ a₃ ⊙ₗ p) := by
        rw [← d.comp_actionHomLeft'_assoc, associator_naturality_left,
          d.comp_actionHomLeft'_assoc, d.actionAssocIso_naturality₁_assoc,
          ← d.action_exchange', Category.assoc, Category.assoc]
    _ = ((αₗ (a₁ ⊗ a₂) a₃ p).hom ≫ (αₗ a₁ a₂ (a₃ ⊙ₗ p)).hom) ≫ π ⊵ₗ (a₂ ⊙ₗ a₃ ⊙ₗ p) := by
        rw [h]
    _ = ((π ▷ a₂) ▷ a₃) ⊵ₗ p ≫ (αₗ (a₁' ⊗ a₂) a₃ p).hom ≫ (αₗ a₁' a₂ (a₃ ⊙ₗ p)).hom := by
        rw [d.actionAssocIso_naturality₁_assoc, d.actionAssocIso_naturality₁, Category.assoc]

/-- The pentagon identity of the action passes to a quotient of the second object. -/
theorem pentagon_of_epi₂ (a₁ : A) {a₂ a₂' : A} (π : a₂ ⟶ a₂') [Epi π] (a₃ : A) (p : d.Carrier)
    (h : (α_ a₁ a₂ a₃).hom ⊵ₗ p ≫ (αₗ a₁ (a₂ ⊗ a₃) p).hom ≫ a₁ ⊴ₗ (αₗ a₂ a₃ p).hom =
      (αₗ (a₁ ⊗ a₂) a₃ p).hom ≫ (αₗ a₁ a₂ (a₃ ⊙ₗ p)).hom) :
    (α_ a₁ a₂' a₃).hom ⊵ₗ p ≫ (αₗ a₁ (a₂' ⊗ a₃) p).hom ≫ a₁ ⊴ₗ (αₗ a₂' a₃ p).hom =
      (αₗ (a₁ ⊗ a₂') a₃ p).hom ≫ (αₗ a₁ a₂' (a₃ ⊙ₗ p)).hom := by
  have e₁ : Epi (a₁ ◁ π) := d.epi_whiskerLeft a₁ π ‹Epi π›
  have e₂ : Epi ((a₁ ◁ π) ▷ a₃) := d.epi_whiskerRight _ e₁ a₃
  rw [← cancel_epi (((a₁ ◁ π) ▷ a₃) ⊵ₗ p)]
  calc ((a₁ ◁ π) ▷ a₃) ⊵ₗ p ≫ (α_ a₁ a₂' a₃).hom ⊵ₗ p ≫ (αₗ a₁ (a₂' ⊗ a₃) p).hom ≫
        a₁ ⊴ₗ (αₗ a₂' a₃ p).hom
      = ((α_ a₁ a₂ a₃).hom ⊵ₗ p ≫ (αₗ a₁ (a₂ ⊗ a₃) p).hom ≫ a₁ ⊴ₗ (αₗ a₂ a₃ p).hom) ≫
          a₁ ⊴ₗ (π ⊵ₗ (a₃ ⊙ₗ p)) := by
        rw [← d.comp_actionHomLeft'_assoc, associator_naturality_middle,
          d.comp_actionHomLeft'_assoc, d.actionAssocIso_naturality₂_assoc,
          ← d.actionHomRight_comp', d.actionAssocIso_naturality₁, d.actionHomRight_comp',
          Category.assoc, Category.assoc]
    _ = ((αₗ (a₁ ⊗ a₂) a₃ p).hom ≫ (αₗ a₁ a₂ (a₃ ⊙ₗ p)).hom) ≫ a₁ ⊴ₗ (π ⊵ₗ (a₃ ⊙ₗ p)) := by
        rw [h]
    _ = ((a₁ ◁ π) ▷ a₃) ⊵ₗ p ≫ (αₗ (a₁ ⊗ a₂') a₃ p).hom ≫ (αₗ a₁ a₂' (a₃ ⊙ₗ p)).hom := by
        rw [d.actionAssocIso_naturality₁_assoc, d.actionAssocIso_naturality₂, Category.assoc]

/-- The pentagon identity of the action passes to a quotient of the third object. -/
theorem pentagon_of_epi₃ (a₁ a₂ : A) {a₃ a₃' : A} (π : a₃ ⟶ a₃') [Epi π] (p : d.Carrier)
    (h : (α_ a₁ a₂ a₃).hom ⊵ₗ p ≫ (αₗ a₁ (a₂ ⊗ a₃) p).hom ≫ a₁ ⊴ₗ (αₗ a₂ a₃ p).hom =
      (αₗ (a₁ ⊗ a₂) a₃ p).hom ≫ (αₗ a₁ a₂ (a₃ ⊙ₗ p)).hom) :
    (α_ a₁ a₂ a₃').hom ⊵ₗ p ≫ (αₗ a₁ (a₂ ⊗ a₃') p).hom ≫ a₁ ⊴ₗ (αₗ a₂ a₃' p).hom =
      (αₗ (a₁ ⊗ a₂) a₃' p).hom ≫ (αₗ a₁ a₂ (a₃' ⊙ₗ p)).hom := by
  have e₁ : Epi ((a₁ ⊗ a₂) ◁ π) := d.epi_whiskerLeft _ π ‹Epi π›
  rw [← cancel_epi (((a₁ ⊗ a₂) ◁ π) ⊵ₗ p)]
  calc ((a₁ ⊗ a₂) ◁ π) ⊵ₗ p ≫ (α_ a₁ a₂ a₃').hom ⊵ₗ p ≫ (αₗ a₁ (a₂ ⊗ a₃') p).hom ≫
        a₁ ⊴ₗ (αₗ a₂ a₃' p).hom
      = ((α_ a₁ a₂ a₃).hom ⊵ₗ p ≫ (αₗ a₁ (a₂ ⊗ a₃) p).hom ≫ a₁ ⊴ₗ (αₗ a₂ a₃ p).hom) ≫
          a₁ ⊴ₗ (a₂ ⊴ₗ (π ⊵ₗ p)) := by
        rw [← d.comp_actionHomLeft'_assoc, associator_naturality_right,
          d.comp_actionHomLeft'_assoc, d.actionAssocIso_naturality₂_assoc,
          ← d.actionHomRight_comp', d.actionAssocIso_naturality₂, d.actionHomRight_comp',
          Category.assoc, Category.assoc]
    _ = ((αₗ (a₁ ⊗ a₂) a₃ p).hom ≫ (αₗ a₁ a₂ (a₃ ⊙ₗ p)).hom) ≫ a₁ ⊴ₗ (a₂ ⊴ₗ (π ⊵ₗ p)) := by
        rw [h]
    _ = ((a₁ ⊗ a₂) ◁ π) ⊵ₗ p ≫ (αₗ (a₁ ⊗ a₂) a₃' p).hom ≫ (αₗ a₁ a₂ (a₃' ⊙ₗ p)).hom := by
        rw [d.actionAssocIso_naturality₂_assoc, d.actionAssocIso_naturality₃, Category.assoc]

/-- The pentagon identity of the action passes to a quotient of the object acted on. -/
theorem pentagon_of_epi₄ (a₁ a₂ a₃ : A) {p p' : d.Carrier} (π : p ⟶ p') [Epi π]
    (h : (α_ a₁ a₂ a₃).hom ⊵ₗ p ≫ (αₗ a₁ (a₂ ⊗ a₃) p).hom ≫ a₁ ⊴ₗ (αₗ a₂ a₃ p).hom =
      (αₗ (a₁ ⊗ a₂) a₃ p).hom ≫ (αₗ a₁ a₂ (a₃ ⊙ₗ p)).hom) :
    (α_ a₁ a₂ a₃).hom ⊵ₗ p' ≫ (αₗ a₁ (a₂ ⊗ a₃) p').hom ≫ a₁ ⊴ₗ (αₗ a₂ a₃ p').hom =
      (αₗ (a₁ ⊗ a₂) a₃ p').hom ≫ (αₗ a₁ a₂ (a₃ ⊙ₗ p')).hom := by
  rw [← cancel_epi (((a₁ ⊗ a₂) ⊗ a₃) ⊴ₗ π)]
  calc ((a₁ ⊗ a₂) ⊗ a₃) ⊴ₗ π ≫ (α_ a₁ a₂ a₃).hom ⊵ₗ p' ≫ (αₗ a₁ (a₂ ⊗ a₃) p').hom ≫
        a₁ ⊴ₗ (αₗ a₂ a₃ p').hom
      = ((α_ a₁ a₂ a₃).hom ⊵ₗ p ≫ (αₗ a₁ (a₂ ⊗ a₃) p).hom ≫ a₁ ⊴ₗ (αₗ a₂ a₃ p).hom) ≫
          a₁ ⊴ₗ (a₂ ⊴ₗ (a₃ ⊴ₗ π)) := by
        rw [d.action_exchange'_assoc, d.actionAssocIso_naturality₃_assoc,
          ← d.actionHomRight_comp', d.actionAssocIso_naturality₃, d.actionHomRight_comp',
          Category.assoc, Category.assoc]
    _ = ((αₗ (a₁ ⊗ a₂) a₃ p).hom ≫ (αₗ a₁ a₂ (a₃ ⊙ₗ p)).hom) ≫ a₁ ⊴ₗ (a₂ ⊴ₗ (a₃ ⊴ₗ π)) := by
        rw [h]
    _ = ((a₁ ⊗ a₂) ⊗ a₃) ⊴ₗ π ≫ (αₗ (a₁ ⊗ a₂) a₃ p').hom ≫ (αₗ a₁ a₂ (a₃ ⊙ₗ p')).hom := by
        rw [d.actionAssocIso_naturality₃_assoc, d.actionAssocIso_naturality₃, Category.assoc]

/-- Acting with a fixed object, applied to an isomorphism. -/
def actionHomRightIso (a : A) {p q : d.Carrier} (f : p ≅ q) : a ⊙ₗ p ≅ a ⊙ₗ q :=
  (d.act.obj a).mapIso f

/-- The pentagon identity of the action holds on objects of the form `U x` and `V y`, as the
image of the pentagon identity of the action of `X` on `Y`. -/
theorem pentagon_app (x₁ x₂ x₃ : X) (y : Y) :
    (α_ (U.obj x₁) (U.obj x₂) (U.obj x₃)).hom ⊵ₗ d.toCarrier.obj y ≫
        (αₗ (U.obj x₁) (U.obj x₂ ⊗ U.obj x₃) (d.toCarrier.obj y)).hom ≫
          U.obj x₁ ⊴ₗ (αₗ (U.obj x₂) (U.obj x₃) (d.toCarrier.obj y)).hom =
      (αₗ (U.obj x₁ ⊗ U.obj x₂) (U.obj x₃) (d.toCarrier.obj y)).hom ≫
        (αₗ (U.obj x₁) (U.obj x₂) (U.obj x₃ ⊙ₗ d.toCarrier.obj y)).hom := by
  have hR : ((αₗ (U.obj x₁ ⊗ U.obj x₂) (U.obj x₃) (d.toCarrier.obj y)).hom ≫
        (αₗ (U.obj x₁) (U.obj x₂) (U.obj x₃ ⊙ₗ d.toCarrier.obj y)).hom) ≫
        U.obj x₁ ⊴ₗ (U.obj x₂ ⊴ₗ (d.φ' x₃ y).hom) ≫
          U.obj x₁ ⊴ₗ (d.φ' x₂ (x₃ ⊙ₗ y)).hom ≫ (d.φ' x₁ (x₂ ⊙ₗ x₃ ⊙ₗ y)).hom =
      ((μ U x₁ x₂ ▷ U.obj x₃) ⊵ₗ d.toCarrier.obj y ≫ μ U (x₁ ⊗ x₂) x₃ ⊵ₗ d.toCarrier.obj y ≫
        (d.φ' ((x₁ ⊗ x₂) ⊗ x₃) y).hom) ≫
        d.toCarrier.map ((αₗ (x₁ ⊗ x₂) x₃ y).hom ≫ (αₗ x₁ x₂ (x₃ ⊙ₗ y)).hom) := by
    simp only [Category.assoc]
    rw [← d.actionAssocIso_naturality₃_assoc, d.actionAssocIso_hom_app_comp,
      d.action_exchange'_assoc, ← d.actionAssocIso_naturality₁_assoc,
      d.actionAssocIso_hom_app_comp_assoc, Functor.map_comp]
  have hL : ((α_ (U.obj x₁) (U.obj x₂) (U.obj x₃)).hom ⊵ₗ d.toCarrier.obj y ≫
        (αₗ (U.obj x₁) (U.obj x₂ ⊗ U.obj x₃) (d.toCarrier.obj y)).hom ≫
          U.obj x₁ ⊴ₗ (αₗ (U.obj x₂) (U.obj x₃) (d.toCarrier.obj y)).hom) ≫
        U.obj x₁ ⊴ₗ (U.obj x₂ ⊴ₗ (d.φ' x₃ y).hom) ≫
          U.obj x₁ ⊴ₗ (d.φ' x₂ (x₃ ⊙ₗ y)).hom ≫ (d.φ' x₁ (x₂ ⊙ₗ x₃ ⊙ₗ y)).hom =
      ((μ U x₁ x₂ ▷ U.obj x₃) ⊵ₗ d.toCarrier.obj y ≫ μ U (x₁ ⊗ x₂) x₃ ⊵ₗ d.toCarrier.obj y ≫
        (d.φ' ((x₁ ⊗ x₂) ⊗ x₃) y).hom) ≫
        d.toCarrier.map ((α_ x₁ x₂ x₃).hom ⊵ₗ y ≫ (αₗ x₁ (x₂ ⊗ x₃) y).hom ≫
          x₁ ⊴ₗ (αₗ x₂ x₃ y).hom) := by
    simp only [Category.assoc]
    rw [← d.actionHomRight_comp'_assoc, ← d.actionHomRight_comp'_assoc]
    simp only [Category.assoc]
    rw [d.actionAssocIso_hom_app_comp, d.actionHomRight_comp', d.actionHomRight_comp']
    simp only [Category.assoc]
    rw [d.φ'_natural_right, ← d.actionAssocIso_naturality₂_assoc,
      d.actionAssocIso_hom_app_comp_assoc, ← d.comp_actionHomLeft'_assoc,
      ← d.comp_actionHomLeft'_assoc]
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.associativity, d.comp_actionHomLeft', d.comp_actionHomLeft']
    simp only [Category.assoc]
    rw [d.φ'_natural_left_assoc, Functor.map_comp, Functor.map_comp]
  let Φ := d.actionHomRightIso (U.obj x₁) (d.actionHomRightIso (U.obj x₂) (d.φ' x₃ y)) ≪≫
    d.actionHomRightIso (U.obj x₁) (d.φ' x₂ (x₃ ⊙ₗ y)) ≪≫ d.φ' x₁ (x₂ ⊙ₗ x₃ ⊙ₗ y)
  rw [← cancel_mono Φ.hom]
  refine (hL.trans ?_).trans hR.symm
  rw [MonoidalLeftAction.associator_actionHom]

/-- The pentagon identity of the action holds for all objects: every object of `A` is a
quotient of an object `U x` and every object of `P` is a quotient of an object `V y`. -/
theorem pentagon' (a₁ a₂ a₃ : A) (p : d.Carrier) :
    (α_ a₁ a₂ a₃).hom ⊵ₗ p ≫ (αₗ a₁ (a₂ ⊗ a₃) p).hom ≫ a₁ ⊴ₗ (αₗ a₂ a₃ p).hom =
      (αₗ (a₁ ⊗ a₂) a₃ p).hom ≫ (αₗ a₁ a₂ (a₃ ⊙ₗ p)).hom := by
  obtain ⟨x₁, π₁, h₁⟩ := d.exists_epi_left a₁
  obtain ⟨x₂, π₂, h₂⟩ := d.exists_epi_left a₂
  obtain ⟨x₃, π₃, h₃⟩ := d.exists_epi_left a₃
  obtain ⟨y, π₄, h₄⟩ := d.exists_epi_right p
  have e₄ : @Epi d.Carrier _ _ _ π₄ := h₄
  exact d.pentagon_of_epi₄ _ _ _ π₄ (d.pentagon_of_epi₃ _ _ π₃ _
    (d.pentagon_of_epi₂ _ π₂ _ _ (d.pentagon_of_epi₁ π₁ _ _ _ (d.pentagon_app x₁ x₂ x₃ y))))

/-- The compatibility of the action with the left unitor of `A` passes to a quotient of the
acting object. -/
theorem leftUnitor_of_epi₁ {a a' : A} (π : a ⟶ a') [Epi π] (p : d.Carrier)
    (h : (λ_ a).hom ⊵ₗ p = (αₗ (𝟙_ A) a p).hom ≫ (λₗ (a ⊙ₗ p)).hom) :
    (λ_ a').hom ⊵ₗ p = (αₗ (𝟙_ A) a' p).hom ≫ (λₗ (a' ⊙ₗ p)).hom := by
  have e₁ : Epi (𝟙_ A ◁ π) := d.epi_whiskerLeft _ π ‹Epi π›
  rw [← cancel_epi ((𝟙_ A ◁ π) ⊵ₗ p), ← d.comp_actionHomLeft', leftUnitor_naturality,
    d.comp_actionHomLeft', h, d.actionAssocIso_naturality₂_assoc, d.actionUnitIso_naturality',
    Category.assoc]

/-- The compatibility of the action with the left unitor of `A` passes to a quotient of the
object acted on. -/
theorem leftUnitor_of_epi₂ (a : A) {p p' : d.Carrier} (π : p ⟶ p') [Epi π]
    (h : (λ_ a).hom ⊵ₗ p = (αₗ (𝟙_ A) a p).hom ≫ (λₗ (a ⊙ₗ p)).hom) :
    (λ_ a).hom ⊵ₗ p' = (αₗ (𝟙_ A) a p').hom ≫ (λₗ (a ⊙ₗ p')).hom := by
  rw [← cancel_epi ((𝟙_ A ⊗ a) ⊴ₗ π), d.action_exchange', h,
    d.actionAssocIso_naturality₃_assoc, d.actionUnitIso_naturality', Category.assoc]

/-- The compatibility of the action with the left unitor of `A` holds on objects of the
form `U x` and `V y`, as the image of that of the action of `X` on `Y`. -/
theorem leftUnitor_app (x : X) (y : Y) :
    (λ_ (U.obj x)).hom ⊵ₗ d.toCarrier.obj y =
      (αₗ (𝟙_ A) (U.obj x) (d.toCarrier.obj y)).hom ≫
        (λₗ (U.obj x ⊙ₗ d.toCarrier.obj y)).hom := by
  rw [← cancel_mono (d.φ' x y).hom, Functor.LaxMonoidal.left_unitality,
    d.comp_actionHomLeft', d.comp_actionHomLeft', Category.assoc, Category.assoc,
    d.φ'_natural_left, MonoidalLeftAction.leftUnitor_actionHom, Functor.map_comp,
    ← d.actionAssocIso_hom_app_comp_assoc, d.actionAssocIso_naturality₁_assoc,
    ← d.action_exchange'_assoc, ← d.actionUnitIso_hom_app, d.actionUnitIso_naturality',
    Category.assoc]

/-- The compatibility of the action with the left unitor of `A` holds for all objects. -/
theorem leftUnitor' (a : A) (p : d.Carrier) :
    (λ_ a).hom ⊵ₗ p = (αₗ (𝟙_ A) a p).hom ≫ (λₗ (a ⊙ₗ p)).hom := by
  obtain ⟨x, π₁, h₁⟩ := d.exists_epi_left a
  obtain ⟨y, π₂, h₂⟩ := d.exists_epi_right p
  have e₂ : @Epi d.Carrier _ _ _ π₂ := h₂
  exact d.leftUnitor_of_epi₂ _ π₂ (d.leftUnitor_of_epi₁ π₁ _ (d.leftUnitor_app x y))

/-- The compatibility of the action with the right unitor of `A` passes to a quotient of
the acting object. -/
theorem rightUnitor_of_epi₁ {a a' : A} (π : a ⟶ a') [Epi π] (p : d.Carrier)
    (h : (ρ_ a).hom ⊵ₗ p = (αₗ a (𝟙_ A) p).hom ≫ a ⊴ₗ (λₗ p).hom) :
    (ρ_ a').hom ⊵ₗ p = (αₗ a' (𝟙_ A) p).hom ≫ a' ⊴ₗ (λₗ p).hom := by
  have e₁ : Epi (π ▷ 𝟙_ A) := d.epi_whiskerRight π ‹Epi π› _
  rw [← cancel_epi ((π ▷ 𝟙_ A) ⊵ₗ p), ← d.comp_actionHomLeft', rightUnitor_naturality,
    d.comp_actionHomLeft', h, d.actionAssocIso_naturality₁_assoc, ← d.action_exchange',
    Category.assoc]

/-- The compatibility of the action with the right unitor of `A` passes to a quotient of
the object acted on. -/
theorem rightUnitor_of_epi₂ (a : A) {p p' : d.Carrier} (π : p ⟶ p') [Epi π]
    (h : (ρ_ a).hom ⊵ₗ p = (αₗ a (𝟙_ A) p).hom ≫ a ⊴ₗ (λₗ p).hom) :
    (ρ_ a).hom ⊵ₗ p' = (αₗ a (𝟙_ A) p').hom ≫ a ⊴ₗ (λₗ p').hom := by
  rw [← cancel_epi ((a ⊗ 𝟙_ A) ⊴ₗ π), d.action_exchange', h,
    d.actionAssocIso_naturality₃_assoc, ← d.actionHomRight_comp',
    d.actionUnitIso_naturality', d.actionHomRight_comp', Category.assoc]

/-- The compatibility of the action with the right unitor of `A` holds on objects of the
form `U x` and `V y`, as the image of that of the action of `X` on `Y`. -/
theorem rightUnitor_app (x : X) (y : Y) :
    (ρ_ (U.obj x)).hom ⊵ₗ d.toCarrier.obj y =
      (αₗ (U.obj x) (𝟙_ A) (d.toCarrier.obj y)).hom ≫
        U.obj x ⊴ₗ (λₗ (d.toCarrier.obj y)).hom := by
  rw [← cancel_mono (d.φ' x y).hom, Functor.LaxMonoidal.right_unitality,
    d.comp_actionHomLeft', d.comp_actionHomLeft', Category.assoc, Category.assoc,
    d.φ'_natural_left, MonoidalLeftAction.rightUnitor_actionHom, Functor.map_comp,
    ← d.actionAssocIso_hom_app_comp_assoc, d.actionAssocIso_naturality₂_assoc,
    ← d.φ'_natural_right, ← d.actionHomRight_comp'_assoc, ← d.actionHomRight_comp'_assoc,
    Category.assoc, ← d.actionUnitIso_hom_app, Category.assoc]

/-- The compatibility of the action with the right unitor of `A` holds for all objects. -/
theorem rightUnitor' (a : A) (p : d.Carrier) :
    (ρ_ a).hom ⊵ₗ p = (αₗ a (𝟙_ A) p).hom ≫ a ⊴ₗ (λₗ p).hom := by
  obtain ⟨x, π₁, h₁⟩ := d.exists_epi_left a
  obtain ⟨y, π₂, h₂⟩ := d.exists_epi_right p
  have e₂ : @Epi d.Carrier _ _ _ π₂ := h₂
  exact d.rightUnitor_of_epi₂ _ π₂ (d.rightUnitor_of_epi₁ π₁ _ (d.rightUnitor_app x y))

/-- Acting with a pair of morphisms is acting with the first and then with the second. -/
theorem actionHom_def' {a a' : A} {p q : d.Carrier} (f : a ⟶ a') (g : p ⟶ q) :
    f ⊙ₗₘ g = f ⊵ₗ p ≫ a' ⊴ₗ g :=
  rfl

/-- The data `d` form a left action of `A` on `P`: the pentagon identity and the two unit
identities hold on the objects `U x` and `V y`, which generate under quotients. -/
instance : MonoidalLeftAction A d.Carrier where
  actionHom_def _ _ := rfl
  actionHomRight_id := d.actionHomRight_id'
  id_actionHomLeft := d.id_actionHomLeft'
  actionHom_comp f₁ f₂ g₁ g₂ := by
    rw [actionHom_def', actionHom_def', actionHom_def', d.comp_actionHomLeft',
      d.actionHomRight_comp', Category.assoc, Category.assoc, d.action_exchange'_assoc]
  actionAssocIso_hom_naturality f g h := by
    simp only [actionHom_def', tensorHom_def, d.comp_actionHomLeft', d.actionHomRight_comp',
      Category.assoc]
    rw [d.actionAssocIso_naturality₃, d.actionAssocIso_naturality₂_assoc,
      d.actionAssocIso_naturality₁_assoc]
  actionUnitIso_hom_naturality f := (d.actionUnitIso_naturality' f).symm
  whiskerLeft_actionHomLeft a _ _ f p := by
    rw [← d.actionAssocIso_naturality₂_assoc, Iso.hom_inv_id, Category.comp_id]
  whiskerRight_actionHomLeft b f p := by
    rw [← d.actionAssocIso_naturality₁_assoc, Iso.hom_inv_id, Category.comp_id]
  associator_actionHom := d.pentagon'
  leftUnitor_actionHom := d.leftUnitor'
  rightUnitor_actionHom := d.rightUnitor'

/-- The left action of `A` on `P` given by the data `d`: the action functor is `d.act`. -/
@[instance_reducible]
def monoidalLeftAction : MonoidalLeftAction A P :=
  inferInstanceAs (MonoidalLeftAction A d.Carrier)

end DenseLeftActionData

end TensorCat
