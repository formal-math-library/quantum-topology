/-
A right action of a monoidal category on a category from its values on generators.
-/
import Mathlib.CategoryTheory.Functor.Trifunctor
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Right actions determined on generators

Let `X` be a monoidal category acting on the right on a category `Y`, let `U : X ⥤ B` be a
monoidal functor such that every object of `B` is a quotient of an object `U x`, and let
`V : Y ⥤ P` be a functor such that every object of `P` is a quotient of an object `V y`.
Suppose given a functor of two variables `act : B ⥤ P ⥤ P`, written `(b, p) ↦ p ⊙ᵣ b`, that
preserves epimorphisms in each variable, natural isomorphisms `V y ⊙ᵣ U x ≅ V (y ⊙ᵣ x)`,
and natural isomorphisms `p ⊙ᵣ (b ⊗ b') ≅ (p ⊙ᵣ b) ⊙ᵣ b'` and `p ⊙ᵣ 𝟙 ≅ p` whose components
at the objects `U x` and `V y` are the images under `V` of the associator and the unit
isomorphism of the action of `X` on `Y` (`TensorCat.DenseRightActionData U V`). Then:

* `DenseRightActionData.monoidalRightAction`: these data form a right action of `B` on `P`;
  the pentagon and the two unit identities hold on the objects `U x` and `V y` because they
  hold for the action of `X` on `Y`, and on all objects because both sides are natural and
  these objects generate;
* `DenseRightActionData.actionAssocIso_hom_app_comp`,
  `DenseRightActionData.actionUnitIso_hom_app`: for this action the functor `V` is a module
  functor over `U`, with the given isomorphisms `V y ⊙ᵣ U x ≅ V (y ⊙ᵣ x)` as its structure.

This is the mirror image of `TensorCat.DenseLeftActionData`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalRightAction

open Functor.LaxMonoidal

universe v₁ u₁ v₂ u₂ v₃ u₃ v u

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B]
  {Y : Type u₃} [Category.{v₃} Y] [MonoidalRightAction X Y]
  {P : Type u} [Category.{v} P]

/-- The data of a right action of a monoidal category `B` on a category `P`, given on
generators: for a monoidal functor `U : X ⥤ B` and a functor `V : Y ⥤ P` from a category
with a right action of `X`, whose images generate `B` and `P` under quotients, an action
functor `act : B ⥤ P ⥤ P`, `(b, p) ↦ p ⊙ᵣ b`, isomorphisms `V y ⊙ᵣ U x ≅ V (y ⊙ᵣ x)`, and
associativity and unit isomorphisms for `act` that are the images under `V` of those of the
action of `X` on `Y` at the objects `U x` and `V y`. -/
structure DenseRightActionData (U : X ⥤ B) [U.Monoidal] (V : Y ⥤ P) where
  /-- The action, as a functor of two variables: `(act.obj b).obj p` is `p ⊙ᵣ b`. -/
  act : B ⥤ P ⥤ P
  /-- The comparison of the action of `U x` on `V y` with `V (y ⊙ᵣ x)`. -/
  φ (y : Y) (x : X) : (act.obj (U.obj x)).obj (V.obj y) ≅ V.obj (y ⊙ᵣ x)
  /-- The comparison isomorphism is natural in the object acted on. -/
  φ_natural_left {y y' : Y} (g : y ⟶ y') (x : X) :
    (act.obj (U.obj x)).map (V.map g) ≫ (φ y' x).hom = (φ y x).hom ≫ V.map (g ⊵ᵣ x)
  /-- The comparison isomorphism is natural in the acting object. -/
  φ_natural_right (y : Y) {x x' : X} (f : x ⟶ x') :
    (act.map (U.map f)).app (V.obj y) ≫ (φ y x').hom = (φ y x).hom ≫ V.map (y ⊴ᵣ f)
  /-- The associativity isomorphism of the action, natural in three variables. -/
  assoc : bifunctorComp₁₂ (curriedTensor B) act ≅ (bifunctorComp₂₃ act act).flip
  /-- On the objects `V y`, `U x`, `U x'` the associativity isomorphism is the image of the
  associativity isomorphism of the action of `X` on `Y`. -/
  assoc_hom_app (y : Y) (x x' : X) :
    ((assoc.hom.app (U.obj x)).app (U.obj x')).app (V.obj y) =
      (act.map (μ U x x')).app (V.obj y) ≫ (φ y (x ⊗ x')).hom ≫ V.map (αᵣ y x x').hom ≫
        (φ (y ⊙ᵣ x) x').inv ≫ (act.obj (U.obj x')).map (φ y x).inv
  /-- The unit isomorphism of the action. -/
  unitIso : act.obj (𝟙_ B) ≅ 𝟭 P
  /-- On an object `V y` the unit isomorphism is the image of the unit isomorphism of the
  action of `X` on `Y`. -/
  unitIso_hom_app (y : Y) :
    unitIso.hom.app (V.obj y) =
      (act.map (ε U)).app (V.obj y) ≫ (φ y (𝟙_ X)).hom ≫ V.map (ρᵣ y).hom
  /-- Every object of `B` is a quotient of an object `U x`. -/
  exists_epi_left (b : B) : ∃ (x : X) (π : U.obj x ⟶ b), Epi π
  /-- Every object of `P` is a quotient of an object `V y`. -/
  exists_epi_right (p : P) : ∃ (y : Y) (π : V.obj y ⟶ p), Epi π
  /-- The tensor product of `B` preserves epimorphisms in its first variable. -/
  epi_whiskerRight {b b' : B} (f : b ⟶ b') (hf : Epi f) (c : B) : Epi (f ▷ c)
  /-- The tensor product of `B` preserves epimorphisms in its second variable. -/
  epi_whiskerLeft (b : B) {c c' : B} (g : c ⟶ c') (hg : Epi g) : Epi (b ◁ g)
  /-- The action preserves epimorphisms in the acting object. -/
  epi_app {b b' : B} (f : b ⟶ b') (hf : Epi f) (p : P) : Epi ((act.map f).app p)
  /-- The action preserves epimorphisms in the object acted on. -/
  epi_map (b : B) {p p' : P} (g : p ⟶ p') (hg : Epi g) : Epi ((act.obj b).map g)

namespace DenseRightActionData

variable {U : X ⥤ B} [U.Monoidal] {V : Y ⥤ P}

/-- The category `P`, as the carrier of the action given by the data `d`. -/
@[nolint unusedArguments]
def Carrier (_ : DenseRightActionData U V) : Type u := P

variable (d : DenseRightActionData U V)

/-- The carrier of the action has the category structure of `P`. -/
instance : Category.{v} d.Carrier := inferInstanceAs (Category.{v} P)

/-- The functor `V`, with values in the carrier of the action. -/
def toCarrier : Y ⥤ d.Carrier := V

/-- The action, the associativity isomorphism and the unit isomorphism given by the data
`d`. -/
instance monoidalRightActionStruct : MonoidalRightActionStruct B d.Carrier where
  actionObj p b := (d.act.obj b).obj p
  actionHomRight p _ _ f := (d.act.map f).app p
  actionHomLeft g b := (d.act.obj b).map g
  actionAssocIso p b b' := ((d.assoc.app b).app b').app p
  actionUnitIso p := d.unitIso.app p

/-- Acting on a fixed object takes identities to identities. -/
theorem actionHomRight_id' (p : d.Carrier) (b : B) : p ⊴ᵣ 𝟙 b = 𝟙 (p ⊙ᵣ b) :=
  congrArg (fun t => t.app p) (d.act.map_id b)

/-- Acting with a fixed object takes identities to identities. -/
theorem id_actionHomLeft' (p : d.Carrier) (b : B) : 𝟙 p ⊵ᵣ b = 𝟙 (p ⊙ᵣ b) :=
  (d.act.obj b).map_id p

/-- Acting on a fixed object is compatible with composition. -/
@[reassoc]
theorem actionHomRight_comp' (p : d.Carrier) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    p ⊴ᵣ (f ≫ g) = p ⊴ᵣ f ≫ p ⊴ᵣ g :=
  congrArg (fun t => t.app p) (d.act.map_comp f g)

/-- Acting with a fixed object is compatible with composition. -/
@[reassoc]
theorem comp_actionHomLeft' {p q r : d.Carrier} (f : p ⟶ q) (g : q ⟶ r) (b : B) :
    (f ≫ g) ⊵ᵣ b = f ⊵ᵣ b ≫ g ⊵ᵣ b :=
  (d.act.obj b).map_comp f g

/-- Acting with a morphism of `B` commutes with acting on a morphism of `P`: the action is
a functor of two variables. -/
@[reassoc]
theorem action_exchange' {p q : d.Carrier} (f : p ⟶ q) {b b' : B} (g : b ⟶ b') :
    p ⊴ᵣ g ≫ f ⊵ᵣ b' = f ⊵ᵣ b ≫ q ⊴ᵣ g :=
  ((d.act.map g).naturality f).symm

/-- The associativity isomorphism is natural in the first acting object. -/
@[reassoc]
theorem actionAssocIso_naturality₁ (p : d.Carrier) {b₁ b₂ : B} (f : b₁ ⟶ b₂) (b' : B) :
    p ⊴ᵣ (f ▷ b') ≫ (αᵣ p b₂ b').hom = (αᵣ p b₁ b').hom ≫ (p ⊴ᵣ f) ⊵ᵣ b' :=
  congrArg (fun t => (t.app b').app p) (d.assoc.hom.naturality f)

/-- The associativity isomorphism is natural in the second acting object. -/
@[reassoc]
theorem actionAssocIso_naturality₂ (p : d.Carrier) (b : B) {b₁' b₂' : B} (g : b₁' ⟶ b₂') :
    p ⊴ᵣ (b ◁ g) ≫ (αᵣ p b b₂').hom = (αᵣ p b b₁').hom ≫ (p ⊙ᵣ b) ⊴ᵣ g :=
  congrArg (fun t => t.app p) ((d.assoc.hom.app b).naturality g)

/-- The associativity isomorphism is natural in the object acted on. -/
@[reassoc]
theorem actionAssocIso_naturality₃ {p q : d.Carrier} (h : p ⟶ q) (b b' : B) :
    h ⊵ᵣ (b ⊗ b') ≫ (αᵣ q b b').hom = (αᵣ p b b').hom ≫ (h ⊵ᵣ b) ⊵ᵣ b' :=
  ((d.assoc.hom.app b).app b').naturality h

/-- The unit isomorphism is natural. -/
theorem actionUnitIso_naturality' {p q : d.Carrier} (f : p ⟶ q) :
    f ⊵ᵣ 𝟙_ B ≫ (ρᵣ q).hom = (ρᵣ p).hom ≫ f :=
  d.unitIso.hom.naturality f

/-- The comparison isomorphism of the action of `U x` on `V y` with `V (y ⊙ᵣ x)`. -/
def φ' (y : Y) (x : X) : d.toCarrier.obj y ⊙ᵣ U.obj x ≅ d.toCarrier.obj (y ⊙ᵣ x) :=
  d.φ y x

/-- The comparison isomorphism `V y ⊙ᵣ U x ≅ V (y ⊙ᵣ x)` is natural in `y`. -/
@[reassoc]
theorem φ'_natural_left {y y' : Y} (g : y ⟶ y') (x : X) :
    d.toCarrier.map g ⊵ᵣ U.obj x ≫ (d.φ' y' x).hom =
      (d.φ' y x).hom ≫ d.toCarrier.map (g ⊵ᵣ x) :=
  d.φ_natural_left g x

/-- The comparison isomorphism `V y ⊙ᵣ U x ≅ V (y ⊙ᵣ x)` is natural in `x`. -/
@[reassoc]
theorem φ'_natural_right (y : Y) {x x' : X} (f : x ⟶ x') :
    d.toCarrier.obj y ⊴ᵣ U.map f ≫ (d.φ' y x').hom =
      (d.φ' y x).hom ≫ d.toCarrier.map (y ⊴ᵣ f) :=
  d.φ_natural_right y f

/-- On the objects `V y`, `U x`, `U x'` the associativity isomorphism of the action is the
image under `V` of that of the action of `X` on `Y`, conjugated by the comparison
isomorphisms. -/
theorem actionAssocIso_hom_app (y : Y) (x x' : X) :
    (αᵣ (d.toCarrier.obj y) (U.obj x) (U.obj x')).hom =
      d.toCarrier.obj y ⊴ᵣ μ U x x' ≫ (d.φ' y (x ⊗ x')).hom ≫
        d.toCarrier.map (αᵣ y x x').hom ≫ (d.φ' (y ⊙ᵣ x) x').inv ≫
          (d.φ' y x).inv ⊵ᵣ U.obj x' :=
  d.assoc_hom_app y x x'

/-- On an object `V y` the unit isomorphism of the action is the image under `V` of that of
the action of `X` on `Y`, composed with the comparison isomorphisms. -/
theorem actionUnitIso_hom_app (y : Y) :
    (ρᵣ (d.toCarrier.obj y)).hom =
      d.toCarrier.obj y ⊴ᵣ ε U ≫ (d.φ' y (𝟙_ X)).hom ≫ d.toCarrier.map (ρᵣ y).hom :=
  d.unitIso_hom_app y

/-- The hexagon relating the associativity isomorphism of the action on the objects `V y`,
`U x`, `U x'`, the comparison isomorphisms and the image of the associativity isomorphism of
the action of `X` on `Y`: the associativity law of a module functor for `V`. -/
@[reassoc]
theorem actionAssocIso_hom_app_comp (y : Y) (x x' : X) :
    (αᵣ (d.toCarrier.obj y) (U.obj x) (U.obj x')).hom ≫
        (d.φ' y x).hom ⊵ᵣ U.obj x' ≫ (d.φ' (y ⊙ᵣ x) x').hom =
      d.toCarrier.obj y ⊴ᵣ μ U x x' ≫ (d.φ' y (x ⊗ x')).hom ≫
        d.toCarrier.map (αᵣ y x x').hom := by
  rw [actionAssocIso_hom_app]
  simp only [Category.assoc]
  rw [← d.comp_actionHomLeft'_assoc, Iso.inv_hom_id, d.id_actionHomLeft', Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

/-- The associativity law of a module functor for `V`, in terms of the inverses of the
comparison isomorphisms and of the comultiplication of the monoidal functor `U`. -/
theorem actionAssocIso_inv_app_comp (y : Y) (x x' : X) :
    d.toCarrier.map (αᵣ y x x').hom ≫ (d.φ' (y ⊙ᵣ x) x').inv ≫ (d.φ' y x).inv ⊵ᵣ U.obj x' =
      (d.φ' y (x ⊗ x')).inv ≫ d.toCarrier.obj y ⊴ᵣ Functor.OplaxMonoidal.δ U x x' ≫
        (αᵣ (d.toCarrier.obj y) (U.obj x) (U.obj x')).hom := by
  rw [actionAssocIso_hom_app, ← d.actionHomRight_comp'_assoc, Functor.Monoidal.δ_μ,
    d.actionHomRight_id', Category.id_comp, Iso.inv_hom_id_assoc]

/-- The unit law of a module functor for `V`, in terms of the inverse of the comparison
isomorphism and of the counit of the monoidal functor `U`. -/
theorem actionUnitIso_inv_app_comp (y : Y) :
    (d.φ' y (𝟙_ X)).inv ≫ d.toCarrier.obj y ⊴ᵣ Functor.OplaxMonoidal.η U ≫
        (ρᵣ (d.toCarrier.obj y)).hom =
      d.toCarrier.map (ρᵣ y).hom := by
  rw [actionUnitIso_hom_app, ← d.actionHomRight_comp'_assoc, Functor.Monoidal.η_ε,
    d.actionHomRight_id', Category.id_comp, Iso.inv_hom_id_assoc]

/-- Acting on a fixed object preserves epimorphisms. -/
instance epi_actionHomRight (p : d.Carrier) {b b' : B} (f : b ⟶ b') [Epi f] : Epi (p ⊴ᵣ f) :=
  d.epi_app f ‹Epi f› p

/-- Acting with a fixed object preserves epimorphisms. -/
instance epi_actionHomLeft {p q : d.Carrier} (g : p ⟶ q) [Epi g] (b : B) : Epi (g ⊵ᵣ b) :=
  d.epi_map b g ‹Epi g›

/-- The pentagon identity of the action passes to a quotient of the first acting object. -/
theorem pentagon_of_epi₁ (p : d.Carrier) {b₁ b₁' : B} (π : b₁ ⟶ b₁') [Epi π] (b₂ b₃ : B)
    (h : p ⊴ᵣ (α_ b₁ b₂ b₃).hom ≫ (αᵣ p b₁ (b₂ ⊗ b₃)).hom ≫ (αᵣ (p ⊙ᵣ b₁) b₂ b₃).hom =
      (αᵣ p (b₁ ⊗ b₂) b₃).hom ≫ (αᵣ p b₁ b₂).hom ⊵ᵣ b₃) :
    p ⊴ᵣ (α_ b₁' b₂ b₃).hom ≫ (αᵣ p b₁' (b₂ ⊗ b₃)).hom ≫ (αᵣ (p ⊙ᵣ b₁') b₂ b₃).hom =
      (αᵣ p (b₁' ⊗ b₂) b₃).hom ≫ (αᵣ p b₁' b₂).hom ⊵ᵣ b₃ := by
  have e₁ : Epi (π ▷ b₂) := d.epi_whiskerRight π ‹Epi π› b₂
  have e₂ : Epi ((π ▷ b₂) ▷ b₃) := d.epi_whiskerRight _ e₁ b₃
  rw [← cancel_epi (p ⊴ᵣ ((π ▷ b₂) ▷ b₃))]
  calc p ⊴ᵣ ((π ▷ b₂) ▷ b₃) ≫ p ⊴ᵣ (α_ b₁' b₂ b₃).hom ≫ (αᵣ p b₁' (b₂ ⊗ b₃)).hom ≫
        (αᵣ (p ⊙ᵣ b₁') b₂ b₃).hom
      = (p ⊴ᵣ (α_ b₁ b₂ b₃).hom ≫ (αᵣ p b₁ (b₂ ⊗ b₃)).hom ≫ (αᵣ (p ⊙ᵣ b₁) b₂ b₃).hom) ≫
          ((p ⊴ᵣ π) ⊵ᵣ b₂) ⊵ᵣ b₃ := by
        rw [← d.actionHomRight_comp'_assoc, associator_naturality_left,
          d.actionHomRight_comp'_assoc, d.actionAssocIso_naturality₁_assoc,
          d.actionAssocIso_naturality₃, Category.assoc, Category.assoc]
    _ = ((αᵣ p (b₁ ⊗ b₂) b₃).hom ≫ (αᵣ p b₁ b₂).hom ⊵ᵣ b₃) ≫ ((p ⊴ᵣ π) ⊵ᵣ b₂) ⊵ᵣ b₃ := by
        rw [h]
    _ = p ⊴ᵣ ((π ▷ b₂) ▷ b₃) ≫ (αᵣ p (b₁' ⊗ b₂) b₃).hom ≫ (αᵣ p b₁' b₂).hom ⊵ᵣ b₃ := by
        rw [d.actionAssocIso_naturality₁_assoc, ← d.comp_actionHomLeft',
          d.actionAssocIso_naturality₁, d.comp_actionHomLeft', Category.assoc]

/-- The pentagon identity of the action passes to a quotient of the second acting object. -/
theorem pentagon_of_epi₂ (p : d.Carrier) (b₁ : B) {b₂ b₂' : B} (π : b₂ ⟶ b₂') [Epi π] (b₃ : B)
    (h : p ⊴ᵣ (α_ b₁ b₂ b₃).hom ≫ (αᵣ p b₁ (b₂ ⊗ b₃)).hom ≫ (αᵣ (p ⊙ᵣ b₁) b₂ b₃).hom =
      (αᵣ p (b₁ ⊗ b₂) b₃).hom ≫ (αᵣ p b₁ b₂).hom ⊵ᵣ b₃) :
    p ⊴ᵣ (α_ b₁ b₂' b₃).hom ≫ (αᵣ p b₁ (b₂' ⊗ b₃)).hom ≫ (αᵣ (p ⊙ᵣ b₁) b₂' b₃).hom =
      (αᵣ p (b₁ ⊗ b₂') b₃).hom ≫ (αᵣ p b₁ b₂').hom ⊵ᵣ b₃ := by
  have e₁ : Epi (b₁ ◁ π) := d.epi_whiskerLeft b₁ π ‹Epi π›
  have e₂ : Epi ((b₁ ◁ π) ▷ b₃) := d.epi_whiskerRight _ e₁ b₃
  rw [← cancel_epi (p ⊴ᵣ ((b₁ ◁ π) ▷ b₃))]
  calc p ⊴ᵣ ((b₁ ◁ π) ▷ b₃) ≫ p ⊴ᵣ (α_ b₁ b₂' b₃).hom ≫ (αᵣ p b₁ (b₂' ⊗ b₃)).hom ≫
        (αᵣ (p ⊙ᵣ b₁) b₂' b₃).hom
      = (p ⊴ᵣ (α_ b₁ b₂ b₃).hom ≫ (αᵣ p b₁ (b₂ ⊗ b₃)).hom ≫ (αᵣ (p ⊙ᵣ b₁) b₂ b₃).hom) ≫
          ((p ⊙ᵣ b₁) ⊴ᵣ π) ⊵ᵣ b₃ := by
        rw [← d.actionHomRight_comp'_assoc, associator_naturality_middle,
          d.actionHomRight_comp'_assoc, d.actionAssocIso_naturality₂_assoc,
          d.actionAssocIso_naturality₁, Category.assoc, Category.assoc]
    _ = ((αᵣ p (b₁ ⊗ b₂) b₃).hom ≫ (αᵣ p b₁ b₂).hom ⊵ᵣ b₃) ≫ ((p ⊙ᵣ b₁) ⊴ᵣ π) ⊵ᵣ b₃ := by
        rw [h]
    _ = p ⊴ᵣ ((b₁ ◁ π) ▷ b₃) ≫ (αᵣ p (b₁ ⊗ b₂') b₃).hom ≫ (αᵣ p b₁ b₂').hom ⊵ᵣ b₃ := by
        rw [d.actionAssocIso_naturality₁_assoc, ← d.comp_actionHomLeft',
          d.actionAssocIso_naturality₂, d.comp_actionHomLeft', Category.assoc]

/-- The pentagon identity of the action passes to a quotient of the third acting object. -/
theorem pentagon_of_epi₃ (p : d.Carrier) (b₁ b₂ : B) {b₃ b₃' : B} (π : b₃ ⟶ b₃') [Epi π]
    (h : p ⊴ᵣ (α_ b₁ b₂ b₃).hom ≫ (αᵣ p b₁ (b₂ ⊗ b₃)).hom ≫ (αᵣ (p ⊙ᵣ b₁) b₂ b₃).hom =
      (αᵣ p (b₁ ⊗ b₂) b₃).hom ≫ (αᵣ p b₁ b₂).hom ⊵ᵣ b₃) :
    p ⊴ᵣ (α_ b₁ b₂ b₃').hom ≫ (αᵣ p b₁ (b₂ ⊗ b₃')).hom ≫ (αᵣ (p ⊙ᵣ b₁) b₂ b₃').hom =
      (αᵣ p (b₁ ⊗ b₂) b₃').hom ≫ (αᵣ p b₁ b₂).hom ⊵ᵣ b₃' := by
  have e₁ : Epi ((b₁ ⊗ b₂) ◁ π) := d.epi_whiskerLeft _ π ‹Epi π›
  rw [← cancel_epi (p ⊴ᵣ ((b₁ ⊗ b₂) ◁ π))]
  calc p ⊴ᵣ ((b₁ ⊗ b₂) ◁ π) ≫ p ⊴ᵣ (α_ b₁ b₂ b₃').hom ≫ (αᵣ p b₁ (b₂ ⊗ b₃')).hom ≫
        (αᵣ (p ⊙ᵣ b₁) b₂ b₃').hom
      = (p ⊴ᵣ (α_ b₁ b₂ b₃).hom ≫ (αᵣ p b₁ (b₂ ⊗ b₃)).hom ≫ (αᵣ (p ⊙ᵣ b₁) b₂ b₃).hom) ≫
          ((p ⊙ᵣ b₁) ⊙ᵣ b₂) ⊴ᵣ π := by
        rw [← d.actionHomRight_comp'_assoc, associator_naturality_right,
          d.actionHomRight_comp'_assoc, d.actionAssocIso_naturality₂_assoc,
          d.actionAssocIso_naturality₂, Category.assoc, Category.assoc]
    _ = ((αᵣ p (b₁ ⊗ b₂) b₃).hom ≫ (αᵣ p b₁ b₂).hom ⊵ᵣ b₃) ≫ ((p ⊙ᵣ b₁) ⊙ᵣ b₂) ⊴ᵣ π := by
        rw [h]
    _ = p ⊴ᵣ ((b₁ ⊗ b₂) ◁ π) ≫ (αᵣ p (b₁ ⊗ b₂) b₃').hom ≫ (αᵣ p b₁ b₂).hom ⊵ᵣ b₃' := by
        rw [d.actionAssocIso_naturality₂_assoc, d.action_exchange', Category.assoc]

/-- The pentagon identity of the action passes to a quotient of the object acted on. -/
theorem pentagon_of_epi₄ {p p' : d.Carrier} (π : p ⟶ p') [Epi π] (b₁ b₂ b₃ : B)
    (h : p ⊴ᵣ (α_ b₁ b₂ b₃).hom ≫ (αᵣ p b₁ (b₂ ⊗ b₃)).hom ≫ (αᵣ (p ⊙ᵣ b₁) b₂ b₃).hom =
      (αᵣ p (b₁ ⊗ b₂) b₃).hom ≫ (αᵣ p b₁ b₂).hom ⊵ᵣ b₃) :
    p' ⊴ᵣ (α_ b₁ b₂ b₃).hom ≫ (αᵣ p' b₁ (b₂ ⊗ b₃)).hom ≫ (αᵣ (p' ⊙ᵣ b₁) b₂ b₃).hom =
      (αᵣ p' (b₁ ⊗ b₂) b₃).hom ≫ (αᵣ p' b₁ b₂).hom ⊵ᵣ b₃ := by
  rw [← cancel_epi (π ⊵ᵣ ((b₁ ⊗ b₂) ⊗ b₃))]
  calc π ⊵ᵣ ((b₁ ⊗ b₂) ⊗ b₃) ≫ p' ⊴ᵣ (α_ b₁ b₂ b₃).hom ≫ (αᵣ p' b₁ (b₂ ⊗ b₃)).hom ≫
        (αᵣ (p' ⊙ᵣ b₁) b₂ b₃).hom
      = (p ⊴ᵣ (α_ b₁ b₂ b₃).hom ≫ (αᵣ p b₁ (b₂ ⊗ b₃)).hom ≫ (αᵣ (p ⊙ᵣ b₁) b₂ b₃).hom) ≫
          ((π ⊵ᵣ b₁) ⊵ᵣ b₂) ⊵ᵣ b₃ := by
        rw [← d.action_exchange'_assoc, d.actionAssocIso_naturality₃_assoc,
          d.actionAssocIso_naturality₃, Category.assoc, Category.assoc]
    _ = ((αᵣ p (b₁ ⊗ b₂) b₃).hom ≫ (αᵣ p b₁ b₂).hom ⊵ᵣ b₃) ≫ ((π ⊵ᵣ b₁) ⊵ᵣ b₂) ⊵ᵣ b₃ := by
        rw [h]
    _ = π ⊵ᵣ ((b₁ ⊗ b₂) ⊗ b₃) ≫ (αᵣ p' (b₁ ⊗ b₂) b₃).hom ≫ (αᵣ p' b₁ b₂).hom ⊵ᵣ b₃ := by
        rw [d.actionAssocIso_naturality₃_assoc, ← d.comp_actionHomLeft',
          d.actionAssocIso_naturality₃, d.comp_actionHomLeft', Category.assoc]

/-- Acting with a fixed object, applied to an isomorphism. -/
def actionHomLeftIso {p q : d.Carrier} (f : p ≅ q) (b : B) : p ⊙ᵣ b ≅ q ⊙ᵣ b :=
  (d.act.obj b).mapIso f

/-- The pentagon identity of the action holds on objects of the form `V y` and `U x`, as the
image of the pentagon identity of the action of `X` on `Y`. -/
theorem pentagon_app (y : Y) (x₁ x₂ x₃ : X) :
    d.toCarrier.obj y ⊴ᵣ (α_ (U.obj x₁) (U.obj x₂) (U.obj x₃)).hom ≫
        (αᵣ (d.toCarrier.obj y) (U.obj x₁) (U.obj x₂ ⊗ U.obj x₃)).hom ≫
          (αᵣ (d.toCarrier.obj y ⊙ᵣ U.obj x₁) (U.obj x₂) (U.obj x₃)).hom =
      (αᵣ (d.toCarrier.obj y) (U.obj x₁ ⊗ U.obj x₂) (U.obj x₃)).hom ≫
        (αᵣ (d.toCarrier.obj y) (U.obj x₁) (U.obj x₂)).hom ⊵ᵣ U.obj x₃ := by
  have hR : ((αᵣ (d.toCarrier.obj y) (U.obj x₁ ⊗ U.obj x₂) (U.obj x₃)).hom ≫
        (αᵣ (d.toCarrier.obj y) (U.obj x₁) (U.obj x₂)).hom ⊵ᵣ U.obj x₃) ≫
        ((d.φ' y x₁).hom ⊵ᵣ U.obj x₂) ⊵ᵣ U.obj x₃ ≫
          (d.φ' (y ⊙ᵣ x₁) x₂).hom ⊵ᵣ U.obj x₃ ≫ (d.φ' ((y ⊙ᵣ x₁) ⊙ᵣ x₂) x₃).hom =
      (d.toCarrier.obj y ⊴ᵣ (μ U x₁ x₂ ▷ U.obj x₃) ≫ d.toCarrier.obj y ⊴ᵣ μ U (x₁ ⊗ x₂) x₃ ≫
        (d.φ' y ((x₁ ⊗ x₂) ⊗ x₃)).hom) ≫
        d.toCarrier.map ((αᵣ y (x₁ ⊗ x₂) x₃).hom ≫ (αᵣ y x₁ x₂).hom ⊵ᵣ x₃) := by
    simp only [Category.assoc]
    rw [← d.comp_actionHomLeft'_assoc, ← d.comp_actionHomLeft'_assoc]
    simp only [Category.assoc]
    rw [d.actionAssocIso_hom_app_comp, d.comp_actionHomLeft', d.comp_actionHomLeft']
    simp only [Category.assoc]
    rw [d.φ'_natural_left, ← d.actionAssocIso_naturality₁_assoc,
      d.actionAssocIso_hom_app_comp_assoc, Functor.map_comp]
  have hL : (d.toCarrier.obj y ⊴ᵣ (α_ (U.obj x₁) (U.obj x₂) (U.obj x₃)).hom ≫
        (αᵣ (d.toCarrier.obj y) (U.obj x₁) (U.obj x₂ ⊗ U.obj x₃)).hom ≫
          (αᵣ (d.toCarrier.obj y ⊙ᵣ U.obj x₁) (U.obj x₂) (U.obj x₃)).hom) ≫
        ((d.φ' y x₁).hom ⊵ᵣ U.obj x₂) ⊵ᵣ U.obj x₃ ≫
          (d.φ' (y ⊙ᵣ x₁) x₂).hom ⊵ᵣ U.obj x₃ ≫ (d.φ' ((y ⊙ᵣ x₁) ⊙ᵣ x₂) x₃).hom =
      (d.toCarrier.obj y ⊴ᵣ (μ U x₁ x₂ ▷ U.obj x₃) ≫ d.toCarrier.obj y ⊴ᵣ μ U (x₁ ⊗ x₂) x₃ ≫
        (d.φ' y ((x₁ ⊗ x₂) ⊗ x₃)).hom) ≫
        d.toCarrier.map (y ⊴ᵣ (α_ x₁ x₂ x₃).hom ≫ (αᵣ y x₁ (x₂ ⊗ x₃)).hom ≫
          (αᵣ (y ⊙ᵣ x₁) x₂ x₃).hom) := by
    simp only [Category.assoc]
    rw [← d.actionAssocIso_naturality₃_assoc, d.actionAssocIso_hom_app_comp,
      ← d.action_exchange'_assoc, ← d.actionAssocIso_naturality₂_assoc,
      d.actionAssocIso_hom_app_comp_assoc, ← d.actionHomRight_comp'_assoc,
      ← d.actionHomRight_comp'_assoc]
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.associativity, d.actionHomRight_comp', d.actionHomRight_comp']
    simp only [Category.assoc]
    rw [d.φ'_natural_right_assoc, Functor.map_comp, Functor.map_comp]
  let Φ := d.actionHomLeftIso (d.actionHomLeftIso (d.φ' y x₁) (U.obj x₂)) (U.obj x₃) ≪≫
    d.actionHomLeftIso (d.φ' (y ⊙ᵣ x₁) x₂) (U.obj x₃) ≪≫ d.φ' ((y ⊙ᵣ x₁) ⊙ᵣ x₂) x₃
  rw [← cancel_mono Φ.hom]
  refine (hL.trans ?_).trans hR.symm
  rw [MonoidalRightAction.actionHom_associator]

/-- The pentagon identity of the action holds for all objects: every object of `B` is a
quotient of an object `U x` and every object of `P` is a quotient of an object `V y`. -/
theorem pentagon' (p : d.Carrier) (b₁ b₂ b₃ : B) :
    p ⊴ᵣ (α_ b₁ b₂ b₃).hom ≫ (αᵣ p b₁ (b₂ ⊗ b₃)).hom ≫ (αᵣ (p ⊙ᵣ b₁) b₂ b₃).hom =
      (αᵣ p (b₁ ⊗ b₂) b₃).hom ≫ (αᵣ p b₁ b₂).hom ⊵ᵣ b₃ := by
  obtain ⟨x₁, π₁, h₁⟩ := d.exists_epi_left b₁
  obtain ⟨x₂, π₂, h₂⟩ := d.exists_epi_left b₂
  obtain ⟨x₃, π₃, h₃⟩ := d.exists_epi_left b₃
  obtain ⟨y, π₄, h₄⟩ := d.exists_epi_right p
  have e₄ : @Epi d.Carrier _ _ _ π₄ := h₄
  exact d.pentagon_of_epi₄ π₄ _ _ _ (d.pentagon_of_epi₃ _ _ _ π₃
    (d.pentagon_of_epi₂ _ _ π₂ _ (d.pentagon_of_epi₁ _ π₁ _ _ (d.pentagon_app y x₁ x₂ x₃))))

/-- The compatibility of the action with the left unitor of `B` passes to a quotient of the
acting object. -/
theorem leftUnitor_of_epi₁ (p : d.Carrier) {b b' : B} (π : b ⟶ b') [Epi π]
    (h : p ⊴ᵣ (λ_ b).hom = (αᵣ p (𝟙_ B) b).hom ≫ (ρᵣ p).hom ⊵ᵣ b) :
    p ⊴ᵣ (λ_ b').hom = (αᵣ p (𝟙_ B) b').hom ≫ (ρᵣ p).hom ⊵ᵣ b' := by
  have e₁ : Epi (𝟙_ B ◁ π) := d.epi_whiskerLeft _ π ‹Epi π›
  rw [← cancel_epi (p ⊴ᵣ (𝟙_ B ◁ π)), ← d.actionHomRight_comp', leftUnitor_naturality,
    d.actionHomRight_comp', h, d.actionAssocIso_naturality₂_assoc, d.action_exchange',
    Category.assoc]

/-- The compatibility of the action with the left unitor of `B` passes to a quotient of the
object acted on. -/
theorem leftUnitor_of_epi₂ {p p' : d.Carrier} (π : p ⟶ p') [Epi π] (b : B)
    (h : p ⊴ᵣ (λ_ b).hom = (αᵣ p (𝟙_ B) b).hom ≫ (ρᵣ p).hom ⊵ᵣ b) :
    p' ⊴ᵣ (λ_ b).hom = (αᵣ p' (𝟙_ B) b).hom ≫ (ρᵣ p').hom ⊵ᵣ b := by
  rw [← cancel_epi (π ⊵ᵣ (𝟙_ B ⊗ b)), ← d.action_exchange', h,
    d.actionAssocIso_naturality₃_assoc, ← d.comp_actionHomLeft',
    d.actionUnitIso_naturality', d.comp_actionHomLeft', Category.assoc]

/-- The compatibility of the action with the left unitor of `B` holds on objects of the
form `V y` and `U x`, as the image of that of the action of `X` on `Y`. -/
theorem leftUnitor_app (y : Y) (x : X) :
    d.toCarrier.obj y ⊴ᵣ (λ_ (U.obj x)).hom =
      (αᵣ (d.toCarrier.obj y) (𝟙_ B) (U.obj x)).hom ≫
        (ρᵣ (d.toCarrier.obj y)).hom ⊵ᵣ U.obj x := by
  rw [← cancel_mono (d.φ' y x).hom, Functor.LaxMonoidal.left_unitality,
    d.actionHomRight_comp', d.actionHomRight_comp', Category.assoc, Category.assoc,
    d.φ'_natural_right, MonoidalRightAction.actionHom_leftUnitor, Functor.map_comp,
    ← d.actionAssocIso_hom_app_comp_assoc, d.actionAssocIso_naturality₁_assoc,
    ← d.φ'_natural_left, ← d.comp_actionHomLeft'_assoc, ← d.comp_actionHomLeft'_assoc,
    Category.assoc, ← d.actionUnitIso_hom_app, Category.assoc]

/-- The compatibility of the action with the left unitor of `B` holds for all objects. -/
theorem leftUnitor' (p : d.Carrier) (b : B) :
    p ⊴ᵣ (λ_ b).hom = (αᵣ p (𝟙_ B) b).hom ≫ (ρᵣ p).hom ⊵ᵣ b := by
  obtain ⟨x, π₁, h₁⟩ := d.exists_epi_left b
  obtain ⟨y, π₂, h₂⟩ := d.exists_epi_right p
  have e₂ : @Epi d.Carrier _ _ _ π₂ := h₂
  exact d.leftUnitor_of_epi₂ π₂ _ (d.leftUnitor_of_epi₁ _ π₁ (d.leftUnitor_app y x))

/-- The compatibility of the action with the right unitor of `B` passes to a quotient of
the acting object. -/
theorem rightUnitor_of_epi₁ (p : d.Carrier) {b b' : B} (π : b ⟶ b') [Epi π]
    (h : p ⊴ᵣ (ρ_ b).hom = (αᵣ p b (𝟙_ B)).hom ≫ (ρᵣ (p ⊙ᵣ b)).hom) :
    p ⊴ᵣ (ρ_ b').hom = (αᵣ p b' (𝟙_ B)).hom ≫ (ρᵣ (p ⊙ᵣ b')).hom := by
  have e₁ : Epi (π ▷ 𝟙_ B) := d.epi_whiskerRight π ‹Epi π› _
  rw [← cancel_epi (p ⊴ᵣ (π ▷ 𝟙_ B)), ← d.actionHomRight_comp', rightUnitor_naturality,
    d.actionHomRight_comp', h, d.actionAssocIso_naturality₁_assoc,
    d.actionUnitIso_naturality', Category.assoc]

/-- The compatibility of the action with the right unitor of `B` passes to a quotient of
the object acted on. -/
theorem rightUnitor_of_epi₂ {p p' : d.Carrier} (π : p ⟶ p') [Epi π] (b : B)
    (h : p ⊴ᵣ (ρ_ b).hom = (αᵣ p b (𝟙_ B)).hom ≫ (ρᵣ (p ⊙ᵣ b)).hom) :
    p' ⊴ᵣ (ρ_ b).hom = (αᵣ p' b (𝟙_ B)).hom ≫ (ρᵣ (p' ⊙ᵣ b)).hom := by
  rw [← cancel_epi (π ⊵ᵣ (b ⊗ 𝟙_ B)), ← d.action_exchange', h,
    d.actionAssocIso_naturality₃_assoc, d.actionUnitIso_naturality', Category.assoc]

/-- The compatibility of the action with the right unitor of `B` holds on objects of the
form `V y` and `U x`, as the image of that of the action of `X` on `Y`. -/
theorem rightUnitor_app (y : Y) (x : X) :
    d.toCarrier.obj y ⊴ᵣ (ρ_ (U.obj x)).hom =
      (αᵣ (d.toCarrier.obj y) (U.obj x) (𝟙_ B)).hom ≫
        (ρᵣ (d.toCarrier.obj y ⊙ᵣ U.obj x)).hom := by
  rw [← cancel_mono (d.φ' y x).hom, Functor.LaxMonoidal.right_unitality,
    d.actionHomRight_comp', d.actionHomRight_comp', Category.assoc, Category.assoc,
    d.φ'_natural_right, MonoidalRightAction.actionHom_rightUnitor, Functor.map_comp,
    ← d.actionAssocIso_hom_app_comp_assoc, d.actionAssocIso_naturality₂_assoc,
    d.action_exchange'_assoc, ← d.actionUnitIso_hom_app, d.actionUnitIso_naturality',
    Category.assoc]

/-- The compatibility of the action with the right unitor of `B` holds for all objects. -/
theorem rightUnitor' (p : d.Carrier) (b : B) :
    p ⊴ᵣ (ρ_ b).hom = (αᵣ p b (𝟙_ B)).hom ≫ (ρᵣ (p ⊙ᵣ b)).hom := by
  obtain ⟨x, π₁, h₁⟩ := d.exists_epi_left b
  obtain ⟨y, π₂, h₂⟩ := d.exists_epi_right p
  have e₂ : @Epi d.Carrier _ _ _ π₂ := h₂
  exact d.rightUnitor_of_epi₂ π₂ _ (d.rightUnitor_of_epi₁ _ π₁ (d.rightUnitor_app y x))

/-- Acting with a pair of morphisms is acting on the first and then with the second. -/
theorem actionHom_def' {p q : d.Carrier} {b b' : B} (f : p ⟶ q) (g : b ⟶ b') :
    f ⊙ᵣₘ g = f ⊵ᵣ b ≫ q ⊴ᵣ g :=
  rfl

/-- The data `d` form a right action of `B` on `P`: the pentagon identity and the two unit
identities hold on the objects `U x` and `V y`, which generate under quotients. -/
instance : MonoidalRightAction B d.Carrier where
  actionHom_def _ _ := rfl
  actionHomRight_id b p := d.actionHomRight_id' p b
  id_actionHomLeft b p := d.id_actionHomLeft' p b
  actionHom_comp f₁ f₂ g₁ g₂ := by
    rw [actionHom_def', actionHom_def', actionHom_def', d.comp_actionHomLeft',
      d.actionHomRight_comp', Category.assoc, Category.assoc, ← d.action_exchange'_assoc]
  actionAssocIso_hom_naturality f g h := by
    simp only [actionHom_def', tensorHom_def, d.comp_actionHomLeft', d.actionHomRight_comp',
      Category.assoc]
    rw [d.actionAssocIso_naturality₂, d.actionAssocIso_naturality₁_assoc,
      d.actionAssocIso_naturality₃_assoc]
  actionUnitIso_hom_naturality f := (d.actionUnitIso_naturality' f).symm
  actionHomRight_whiskerRight f b p := by
    rw [← d.actionAssocIso_naturality₁_assoc, Iso.hom_inv_id, Category.comp_id]
  whiskerRight_actionHomLeft b _ _ f p := by
    rw [← d.actionAssocIso_naturality₂_assoc, Iso.hom_inv_id, Category.comp_id]
  actionHom_associator b₁ b₂ b₃ p := d.pentagon' p b₁ b₂ b₃
  actionHom_leftUnitor b p := d.leftUnitor' p b
  actionHom_rightUnitor b p := d.rightUnitor' p b

/-- The right action of `B` on `P` given by the data `d`: the action functor is `d.act`. -/
@[instance_reducible]
def monoidalRightAction : MonoidalRightAction B P :=
  inferInstanceAs (MonoidalRightAction B d.Carrier)

end DenseRightActionData

end TensorCat
