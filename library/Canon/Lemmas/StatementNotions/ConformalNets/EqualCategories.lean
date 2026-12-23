/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StatementNotions.ConformalNets.CellFunctors

/-!
# Functors between equal categories

The functor that names the objects and the morphisms of a category in an equal one is bijective on
both, and reflects the identities of equal objects.

## Main results

* `StatementNotions.ConformalNets.bijective_functorOfEq_obj`
* `StatementNotions.ConformalNets.bijective_functorOfEq_map`
-/

universe u v

open CategoryTheory FieldTheoryResults

namespace StatementNotions.ConformalNets

variable {A A' : Type u} [Category.{v} A] [Category.{v} A'] (h : Cat.of A = Cat.of A')

/-- The functor between equal categories is bijective on objects. -/
theorem bijective_functorOfEq_obj : Function.Bijective (functorOfEq h).obj := by
  cases h
  exact Function.bijective_id

/-- The functor between equal categories is bijective on morphisms. -/
theorem bijective_functorOfEq_map (x y : A') :
    Function.Bijective ((functorOfEq h).map : (x ⟶ y) → _) := by
  cases h
  exact Function.bijective_id

/-- The functor between equal categories reflects identities of equal objects. -/
theorem isEqToHom_of_functorOfEq {x y : A'} {f : x ⟶ y} (hf : IsEqToHom ((functorOfEq h).map f)) :
    IsEqToHom f := by
  cases h
  exact hf

end StatementNotions.ConformalNets
