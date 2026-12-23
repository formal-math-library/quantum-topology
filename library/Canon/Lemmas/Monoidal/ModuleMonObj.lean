import Mathlib.CategoryTheory.Monoidal.Internal.Module

/-!
# Algebras as monoid objects of the category of modules

An algebra `A` over a commutative ring `k` is a monoid object of the monoidal category of
`k`-modules, with unit the structure map `k → A` and multiplication `a ⊗ b ↦ a * b`.  This file
names that structure and evaluates its unit and its multiplication, for use in examples.
-/

namespace CategoryTheory

universe u

open MonoidalCategory MonObj

/-- The monoid object structure of an algebra in the monoidal category of modules. -/
@[instance_reducible]
noncomputable def moduleMonObj (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A] :
    MonObj (ModuleCat.of k A) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)

/-- The unit of the monoid object of an algebra is its structure map. -/
theorem moduleMonObj_one (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A] :
    (moduleMonObj k A).one = ModuleCat.ofHom (Algebra.linearMap k A) :=
  rfl

/-- The multiplication of the monoid object of an algebra is `a ⊗ b ↦ a * b`. -/
theorem moduleMonObj_mul (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A] :
    (moduleMonObj k A).mul = ModuleCat.ofHom (LinearMap.mul' k A) :=
  rfl

end CategoryTheory
