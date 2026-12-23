import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Types.Basic

universe u

namespace ZFSet

/-- A set `U` of ZFC is a *Grothendieck universe* when
(U.I) it is transitive: a member of a member of `U` is a member of `U`;
(U.II) the pair `{x, y}` of two members of `U` is a member of `U`;
(U.III) the power set of a member of `U` is a member of `U`;
(U.IV) the union of a family of members of `U` indexed by the members of a member `I` of `U`
is a member of `U`.

No axiom asks for a member, so the empty set is a universe.

Original citation: Poonen (2017), Rational points on varieties, p.305.
See more: Shulman, Set theory for category theory, arXiv:0810.1279, §8; Loregian, Coend calculus,
arXiv:1501.02503 -/
structure IsGrothendieckUniverse (U : ZFSet.{u}) : Prop where
  /-- (U.I) A universe is a transitive set: every element of `U` is a subset of `U`. -/
  isTransitive : U.IsTransitive
  /-- (U.II) A universe contains the pair `{x, y}` of any two of its elements. -/
  pair_mem : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ U → y ∈ U → ({x, y} : ZFSet.{u}) ∈ U
  /-- (U.III) A universe contains the power set of each of its elements. -/
  powerset_mem : ∀ ⦃x : ZFSet.{u}⦄, x ∈ U → x.powerset ∈ U
  /-- (U.IV) A universe contains the union of any family of its elements indexed by one of
  its elements. -/
  iUnion_mem : ∀ ⦃I : ZFSet.{u}⦄, I ∈ U → ∀ f : I → ZFSet.{u}, (∀ i, f i ∈ U) →
    (⋃ i, f i) ∈ U

/-- A Grothendieck universe, bundled: a set of ZFC together with a proof that it satisfies the
four axioms (U.I) to (U.IV).

Original citation: Poonen (2017), Rational points on varieties, p.305.
See more: Shulman, Set theory for category theory, arXiv:0810.1279, §8; Loregian, Coend calculus,
arXiv:1501.02503 -/
structure GrothendieckUniverse where
  /-- The underlying set of the universe. -/
  carrier : ZFSet.{u}
  /-- The underlying set satisfies the universe axioms. -/
  isGrothendieckUniverse : carrier.IsGrothendieckUniverse

/-- The objects of `ZFSet.SetsIn U`: the sets that are elements of `U`.

Original citation: Poonen, Rational Points on Varieties.
See more: Shulman, Set theory for category theory, arXiv:0810.1279, §6; §8 (the convention that `Sets`
denotes the category of sets that are elements of the fixed universe `U`). -/
def SetsIn.Obj (U : ZFSet.{u}) : Type (u + 1) :=
  {x : ZFSet.{u} // x ∈ U}

/-- The underlying type of an object of `ZFSet.SetsIn U`: the type of elements of the set.

Original citation: Poonen, Rational Points on Varieties.
See more: Shulman, Set theory for category theory, arXiv:0810.1279, §6; §8 (the convention that `Sets`
denotes the category of sets that are elements of the fixed universe `U`). -/
def SetsIn.toType {U : ZFSet.{u}} (X : SetsIn.Obj U) : Type (u + 1) :=
  (X.1 : Set ZFSet.{u})

/-- The category of sets relative to a set `U`: its objects are the members of `U`, its
morphisms are all functions between the sets of members, with the usual composition. It is the
full subcategory of `Type (u + 1)` induced by the members of `U`. For `U` a universe this is
Poonen's category `Sets`; its set of objects is `U` itself, which is not a member of `U`.

Original citation: Poonen, Rational Points on Varieties.
See more: Shulman, Set theory for category theory, arXiv:0810.1279, §6, §8. -/
abbrev SetsIn (U : ZFSet.{u}) : Type (u + 1) :=
  CategoryTheory.InducedCategory (Type (u + 1)) (SetsIn.toType (U := U))

/-- The object of `Sets` relative to `U` given by a set `x ∈ U`.

Original citation: Poonen, Rational Points on Varieties.
See more: Shulman, Set theory for category theory, arXiv:0810.1279, §6; §8 (the convention that `Sets`
denotes the category of sets that are elements of the fixed universe `U`). -/
def SetsIn.of {U : ZFSet.{u}} (x : ZFSet.{u}) (hx : x ∈ U) : SetsIn U :=
  ⟨x, hx⟩

end ZFSet
