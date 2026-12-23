/-
A finite family of positive numbers has a positive lower bound.
-/
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Fintype.Lattice

/-!
# Positive lower bounds of finite families

* `Finite.exists_pos_forall_le`: finitely many positive elements of a linearly ordered semiring
  have a common positive lower bound.  For the empty family the bound is `1`.
-/

/-- Finitely many positive elements of a linearly ordered semiring have a common positive lower
bound. -/
theorem Finite.exists_pos_forall_le {ι α : Type*} [Finite ι] [Semiring α] [LinearOrder α]
    [IsStrictOrderedRing α] {f : ι → α} (hf : ∀ i, 0 < f i) : ∃ ρ : α, 0 < ρ ∧ ∀ i, ρ ≤ f i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩
