import Mathlib.Algebra.Field.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Splitting families of linear categories

A family of objects splits a linear category over a field if the objects have only scalar
endomorphisms, there are no maps between distinct members and the identity of every object is a
linear combination of maps factoring through members.
-/

open CategoryTheory

namespace Canon

universe u v w

/-- The family `s` splits the linear category `C`: it is orthogonal, its members are nonzero with
only scalar endomorphisms, and every identity lies in the span of the maps that factor through a
member. In the additive idempotent complete case this says that `C` is semisimple with the members
as its absolutely simple objects, one in each class. -/
structure IsSplittingFamily (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] {ι : Type w} (s : ι → C) : Prop where
  eq_zero : ∀ i j, i ≠ j → ∀ f : s i ⟶ s j, f = 0
  exists_smul : ∀ i (f : s i ⟶ s i), ∃ c : k, f = c • 𝟙 (s i)
  id_ne_zero : ∀ i, 𝟙 (s i) ≠ 0
  id_mem_span : ∀ X : C,
    𝟙 X ∈ Submodule.span k {f | ∃ i, ∃ u : X ⟶ s i, ∃ v : s i ⟶ X, u ≫ v = f}

end Canon
