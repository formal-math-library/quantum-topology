/-
The discrete monoidal category of the self-maps of a three-element set: one-sided ideals.
-/
import Mathlib.Algebra.Group.End
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Retract

/-!
# A monoidal category without braiding: self-maps of a three-element set

The self-maps of `Fin 3` form a monoid under composition, which is not commutative. Its discrete
monoidal category `ModifiedTrace.Example.SelfMap` has the self-maps as objects, only identity
morphisms, and composition as tensor product: `f ⊗ g = f ∘ g`. In it the two sides of the
tensor product can be told apart:

* the constant map `0` is absorbing on the left, `const 0 ∘ g = const 0`, but not on the right;
* the maps `f` with `f 0 = f 1` are stable under composition on the left, `g ∘ f`, but not on
  the right.

A retract of an object of a discrete category is the object itself
(`ModifiedTrace.Example.nonempty_retract_iff`).
-/

namespace ModifiedTrace

namespace Example

open CategoryTheory MonoidalCategory

/-- The discrete monoidal category of the monoid of self-maps of `Fin 3`. -/
abbrev SelfMap : Type := Discrete (Function.End (Fin 3))

/-- The object of a self-map. -/
def selfMap (f : Fin 3 → Fin 3) : SelfMap := ⟨f⟩

/-- The tensor product of the discrete monoidal category of self-maps is composition. -/
theorem selfMap_tensor (f g : Fin 3 → Fin 3) : selfMap f ⊗ selfMap g = selfMap (f ∘ g) := rfl

/-- The map underlying a tensor product is the composite of the underlying maps. -/
theorem as_tensor_apply (X Y : SelfMap) (i : Fin 3) : (X ⊗ Y).as i = X.as (Y.as i) := rfl

/-- In a discrete category, an object is a retract of another one only if they are equal. -/
theorem nonempty_retract_iff {α : Type} (P X : Discrete α) : Nonempty (Retract P X) ↔ P = X := by
  constructor
  · rintro ⟨h⟩
    exact Discrete.ext (Discrete.eq_of_hom h.i)
  · rintro rfl
    exact ⟨Retract.refl P⟩

/-- The constant self-map with value `0`. -/
def constZero : SelfMap := selfMap fun _ => 0

/-- The constant self-map with value `1`. -/
def constOne : SelfMap := selfMap fun _ => 1

/-- The self-map `0 ↦ 0, 1 ↦ 0, 2 ↦ 1`, which identifies `0` and `1`. -/
def fold : SelfMap := selfMap fun i => if i = 2 then 1 else 0

/-- The transposition of `1` and `2`. -/
def swap : SelfMap := selfMap fun i => if i = 1 then 2 else if i = 2 then 1 else 0

/-- Composing the constant map `0` with any map on the right gives the constant map `0`. -/
theorem constZero_tensor (Y : SelfMap) : constZero ⊗ Y = constZero := rfl

/-- Composing the constant map `0` with the constant map `1` on the left gives the constant
map `1`. -/
theorem constOne_tensor_constZero : constOne ⊗ constZero = constOne := rfl

/-- The constant maps `0` and `1` differ. -/
theorem constOne_ne_constZero : constOne ≠ constZero := by
  intro h
  have h' := congrFun (congrArg Discrete.as h) 0
  exact absurd h' (by decide)

/-- The composite `fold ∘ swap` takes different values at `0` and `1`. -/
theorem fold_tensor_swap_as : (fold ⊗ swap).as 0 ≠ (fold ⊗ swap).as 1 := by
  decide

/-- The class of the constant map `0` alone. -/
def constZeroClass : ObjectProperty SelfMap := fun X => X = constZero

/-- The class of the self-maps that take the same value at `0` and at `1`. -/
def foldClass : ObjectProperty SelfMap := fun X => X.as 0 = X.as 1

/-- A class of objects of a discrete category is closed under retracts. -/
theorem isStableUnderRetracts_discrete {α : Type} (I : ObjectProperty (Discrete α)) :
    I.IsStableUnderRetracts :=
  ⟨fun h hY => by rw [(nonempty_retract_iff _ _).1 ⟨h⟩]; exact hY⟩

end Example

end ModifiedTrace
