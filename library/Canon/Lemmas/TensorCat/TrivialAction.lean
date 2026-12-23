/-
Trivial actions of a monoidal category, and the discrete monoidal category of a monoid with
morphisms in a chosen universe.
-/
import Mathlib.Algebra.Group.Defs
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Trivial actions and discrete monoidal categories

Two small constructions that give test cases for notions built on actions of monoidal
categories:

* `TensorCat.trivialLeftAction C D`, `TensorCat.trivialRightAction C D`: the action of a
  monoidal category `C` on any category `D` in which every object of `C` acts as the identity
  functor, with identities as structure isomorphisms;
* `TensorCat.DiscreteIn G`: the discrete category on a type `G` with its morphism types
  placed in a universe of one's choice (Mathlib's `Discrete G` has them in the universe of
  `G`), monoidal by the multiplication of `G` when `G` is a monoid.

For `C = DiscreteIn G` acting trivially, a structure that twists by the acting object is a
family indexed by the elements of `G`. For an empty type `G`, `DiscreteIn G` is the category
without objects, which is preadditive and linear in the only possible way.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u v' u'

section trivialAction

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] (D : Type u') [Category.{v'} D]

/-- The trivial left action of a monoidal category `C` on a category `D`: `c ⊙ₗ d = d` for
every object `c`, every morphism of `C` acts as an identity, and the associator and unitor
of the action are identities. -/
@[reducible]
def trivialLeftAction : MonoidalLeftAction C D where
  actionObj _ d := d
  actionHomLeft _ d := 𝟙 d
  actionHomRight _ _ _ f := f
  actionHom _ f := f
  actionAssocIso _ _ d := Iso.refl d
  actionUnitIso d := Iso.refl d

/-- The trivial right action of a monoidal category `C` on a category `D`: `d ⊙ᵣ c = d` for
every object `c`, every morphism of `C` acts as an identity, and the associator and unitor
of the action are identities. -/
@[reducible]
def trivialRightAction : MonoidalRightAction C D where
  actionObj d _ := d
  actionHomLeft f _ := f
  actionHomRight d _ _ _ := 𝟙 d
  actionHom f _ := f
  actionAssocIso d _ _ := Iso.refl d
  actionUnitIso d := Iso.refl d

end trivialAction

/-- The discrete category on a type `G` with morphisms in an arbitrary universe: a type
synonym of `G`, whose morphisms `a ⟶ b` are the proofs of `a = b`. -/
def DiscreteIn (G : Type u) : Type u :=
  G

namespace DiscreteIn

variable {G : Type u}

/-- The element of `G` underlying an object of `DiscreteIn G`. -/
def as (a : DiscreteIn G) : G :=
  a

/-- The object of `DiscreteIn G` given by an element of `G`. -/
def mk (g : G) : DiscreteIn G :=
  g

/-- The category structure of `DiscreteIn G`: a morphism `a ⟶ b` is a proof of `a = b`,
lifted to the universe `v`. -/
instance category : Category.{v} (DiscreteIn G) where
  Hom a b := ULift.{v} (PLift (a.as = b.as))
  id _ := ⟨⟨rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩

/-- There is at most one morphism between two objects of `DiscreteIn G`. -/
instance subsingleton_hom (a b : DiscreteIn G) : Subsingleton (a ⟶ b) :=
  ⟨fun f g => by
    cases f with | up f => cases g with | up g => cases f; cases g; rfl⟩

/-- A morphism of `DiscreteIn G` exists only between equal objects. -/
theorem eq_of_hom {a b : DiscreteIn G} (f : a ⟶ b) : a = b :=
  f.down.down

/-- The monoidal structure of `DiscreteIn G` for a monoid `G`: the tensor product is the
multiplication of `G` and the unit object is `1`. -/
instance monoidal [Monoid G] : MonoidalCategory.{v} (DiscreteIn G) where
  tensorObj a b := mk (a.as * b.as)
  tensorUnit := mk 1
  whiskerLeft a _ _ f := ⟨⟨congrArg (fun x => a.as * x) f.down.down⟩⟩
  whiskerRight f b := ⟨⟨congrArg (fun x => x * b.as) f.down.down⟩⟩
  tensorHom f g := ⟨⟨congrArg₂ (fun x y => x * y) f.down.down g.down.down⟩⟩
  associator a b c := eqToIso (mul_assoc a.as b.as c.as)
  leftUnitor a := eqToIso (one_mul a.as)
  rightUnitor a := eqToIso (mul_one a.as)
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- The tensor product of two objects of `DiscreteIn G` is their product in `G`. -/
theorem tensorObj_as [Monoid G] (a b : DiscreteIn G) :
    (MonoidalCategoryStruct.tensorObj a b : DiscreteIn G).as = a.as * b.as :=
  rfl

/-- The unit object of `DiscreteIn G` is the unit of `G`. -/
theorem tensorUnit_as [Monoid G] : (𝟙_ (DiscreteIn G)).as = 1 :=
  rfl

section empty

variable [IsEmpty G]

/-- `DiscreteIn G` has no objects when `G` is empty. -/
instance isEmpty : IsEmpty (DiscreteIn G) :=
  ‹IsEmpty G›

/-- The category without objects is preadditive: there is nothing to give. -/
instance preadditiveOfIsEmpty : Preadditive.{v} (DiscreteIn G) where
  homGroup a := isEmptyElim a
  add_comp a := isEmptyElim a
  comp_add a := isEmptyElim a

/-- The category without objects is linear over every ring: there is nothing to give. -/
instance linearOfIsEmpty (R : Type u') [Semiring R] : Linear.{u', v} R (DiscreteIn G) where
  homModule a := isEmptyElim a
  smul_comp a := isEmptyElim a
  comp_smul a := isEmptyElim a

/-- The functor from the category without objects to any category. -/
def emptyFunctor (D : Type u') [Category.{v'} D] : DiscreteIn G ⥤ D where
  obj a := isEmptyElim a
  map {a} := isEmptyElim a
  map_id a := isEmptyElim a
  map_comp {a} := isEmptyElim a

end empty

end DiscreteIn

end TensorCat
