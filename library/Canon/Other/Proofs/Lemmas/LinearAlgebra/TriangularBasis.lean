import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Order.RelClasses

/-!
# Families which are unitriangular in a basis

A family that differs from a basis, index by index, by a combination of basis vectors of strictly
smaller degree is again a basis.
-/

namespace Module.Basis

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- A family unitriangular in a basis is linearly independent. -/
lemma linearIndependent_of_sub_mem_span (b : Basis ι R M) (deg : ι → ℕ) {w : ι → M}
    (hw : ∀ i, w i - b i ∈ Submodule.span R (b '' {j | deg j < deg i})) :
    LinearIndependent R w := by
  classical
  rw [linearIndependent_iff]
  intro x hx
  by_contra h
  obtain ⟨i, hi, hmax⟩ := x.support.exists_max_image deg (Finsupp.support_nonempty_iff.2 h)
  have key : ∀ j ∈ x.support, b.repr (w j) i = b.repr (b j) i := fun j hj => by
    have h0 : b.repr (w j - b j) i = 0 := by
      by_contra hne
      exact (hmax j hj).not_gt (b.repr_support_subset_of_mem_span _ (hw j)
        (Finsupp.mem_support_iff.2 hne))
    rwa [map_sub, Finsupp.sub_apply, sub_eq_zero] at h0
  have hzero : b.repr (Finsupp.linearCombination R w x) i = x i := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single i]
    · rw [map_smul, Finsupp.smul_apply, key i hi, b.repr_self, Finsupp.single_eq_same, smul_eq_mul,
        mul_one]
    · intro j hj hji
      rw [map_smul, Finsupp.smul_apply, key j hj, b.repr_self,
        Finsupp.single_eq_of_ne (Ne.symm hji), smul_zero]
    · exact fun hn => (hn hi).elim
  rw [hx, map_zero, Finsupp.zero_apply] at hzero
  exact Finsupp.mem_support_iff.1 hi hzero.symm

/-- A family unitriangular in a basis spans. -/
lemma span_eq_top_of_sub_mem_span (b : Basis ι R M) (deg : ι → ℕ) {w : ι → M}
    (hw : ∀ i, w i - b i ∈ Submodule.span R (b '' {j | deg j < deg i})) :
    Submodule.span R (Set.range w) = ⊤ := by
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro - ⟨i, rfl⟩
  suffices h : ∀ n i, deg i < n → b i ∈ Submodule.span R (Set.range w) from
    h _ i (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun i h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro i hi
    have hle : Submodule.span R (b '' {j | deg j < deg i}) ≤ Submodule.span R (Set.range w) := by
      rw [Submodule.span_le]
      rintro - ⟨j, hj, rfl⟩
      exact ih j (lt_of_lt_of_le hj (Nat.lt_succ_iff.1 hi))
    have := sub_mem (Submodule.subset_span (Set.mem_range_self (f := w) i)) (hle (hw i))
    rwa [sub_sub_cancel] at this

/-- A family unitriangular in a basis is itself a basis. -/
lemma exists_eq_of_sub_mem_span (b : Basis ι R M) (deg : ι → ℕ) {w : ι → M}
    (hw : ∀ i, w i - b i ∈ Submodule.span R (b '' {j | deg j < deg i})) :
    ∃ c : Basis ι R M, ∀ i, c i = w i :=
  ⟨.mk (b.linearIndependent_of_sub_mem_span deg hw) (b.span_eq_top_of_sub_mem_span deg hw).ge,
    fun i => Basis.mk_apply _ _ i⟩

end Module.Basis
