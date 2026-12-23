/-
Two homomorphisms whose values are conjugate one by one but not together.
-/
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Homomorphisms that are conjugate one value at a time

The permutations of six letters contain two four-groups of products of two transpositions.  One
keeps two letters, the other keeps none.  So these two embeddings of the four-group are not
conjugate, though their values at each element are.

## Main results

* `Supplements.FourGroup.isConj`, `Supplements.FourGroup.not_conj`
-/

open Equiv

namespace Supplements.FourGroup

/-- The four-group that keeps the letters `4` and `5`. -/
def short : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* Perm (Fin 6) where
  toFun p := (if p.1 = 1 then 1 else swap 0 1 * swap 2 3) *
    if p.2 = 1 then 1 else swap 0 2 * swap 1 3
  map_one' := by decide
  map_mul' := by decide

/-- A four-group that keeps no letter. -/
def long : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* Perm (Fin 6) where
  toFun p := (if p.1 = 1 then 1 else swap 0 1 * swap 2 3) *
    if p.2 = 1 then 1 else swap 0 1 * swap 4 5
  map_one' := by decide
  map_mul' := by decide

/-- The values at each element are conjugate. -/
theorem isConj (x) : IsConj (short x) (long x) := by
  have h : ∀ x, ∃ c ∈ [1, swap 0 3 * swap 0 4 * swap 2 5, swap 0 2 * swap 1 4 * swap 2 5],
      c * short x * c⁻¹ = long x := by decide
  exact isConj_iff.2 ((h x).imp fun _ h => h.2)

/-- No permutation conjugates all values at once. -/
theorem not_conj : ¬ ∃ c, ∀ x, long x = c * short x * c⁻¹ := by
  rintro ⟨c, hc⟩
  have h1 : ∀ x, short x 4 = 4 := by decide
  have h2 : ∀ i, ∃ x, long x i ≠ i := by decide
  obtain ⟨x, hx⟩ := h2 (c 4)
  exact hx (by simp [hc, h1])

end Supplements.FourGroup
