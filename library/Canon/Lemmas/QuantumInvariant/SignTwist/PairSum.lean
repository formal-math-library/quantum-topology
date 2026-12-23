/-
Sums of a bilinear pairing over the pairs of members of a sequence.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Sums of a bilinear pairing over the pairs of members of a sequence

For an integral bilinear pairing `B` on an abelian group and a sequence `u`, the sum of the values
`B (u j) (u k)` at `j < k < n`.  When two neighbouring members of the sequence are replaced by
others with the same sum, it changes by the change of the value of `B` at these two members.

## Main definitions

* `QuantumInvariant.SignTwist.pairSum`: the sum.

## Main results

* `QuantumInvariant.SignTwist.pairSum_sub_eq`: the replacement of two neighbours.
-/

namespace QuantumInvariant

namespace SignTwist

variable {A : Type*} [AddCommMonoid A] (B : A → A → ℤ)

/-- The sum of the values `B (u j) (u k)` of a bilinear pairing at the pairs `j < k < n`. -/
def pairSum (u : ℕ → A) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, B (∑ j ∈ Finset.range k, u j) (u k)

variable {B}

/-- When two neighbouring members of a sequence are replaced by others with the same sum, the sum
over the pairs changes by the change of the value at these two members. -/
theorem pairSum_sub_eq (hl : ∀ a b c, B (a + b) c = B a c + B b c)
    (hr : ∀ a b c, B a (b + c) = B a b + B a c) {u u' : ℕ → A} {i n : ℕ} (hi : i + 2 ≤ n)
    (h : ∀ k, k ≠ i → k ≠ i + 1 → u k = u' k) (hsum : u i + u (i + 1) = u' i + u' (i + 1)) :
    pairSum B u n - B (u i) (u (i + 1)) = pairSum B u' n - B (u' i) (u' (i + 1)) := by
  have hpre : ∀ k, k ≤ i → ∑ j ∈ Finset.range k, u j = ∑ j ∈ Finset.range k, u' j := fun k hk =>
    Finset.sum_congr rfl fun j hj => by
      have := Finset.mem_range.1 hj
      exact h j (by omega) (by omega)
  have hpre' : ∀ k, i + 2 ≤ k →
      ∑ j ∈ Finset.range k, u j = ∑ j ∈ Finset.range k, u' j := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ _ (i + 1),
        Finset.sum_range_succ _ i, add_assoc, add_assoc, hsum, hpre i le_rfl]
    | succ k hk ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, h k (by omega) (by omega)]
  induction n, hi using Nat.le_induction with
  | base =>
    have h1 : pairSum B u i = pairSum B u' i := Finset.sum_congr rfl fun k hk => by
      have := Finset.mem_range.1 hk
      rw [hpre k (by omega), h k (by omega) (by omega)]
    have h2 : ∀ u : ℕ → A, pairSum B u (i + 2) - B (u i) (u (i + 1)) =
        pairSum B u i + B (∑ j ∈ Finset.range i, u j) (u i + u (i + 1)) := fun u => by
      rw [pairSum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ _ i, hl, hr,
        pairSum]
      ring
    rw [h2, h2, h1, hpre i le_rfl, hsum]
  | succ n hn ih =>
    have h2 : ∀ u : ℕ → A, pairSum B u (n + 1) =
        pairSum B u n + B (∑ j ∈ Finset.range n, u j) (u n) := fun u => Finset.sum_range_succ _ _
    rw [h2, h2, hpre' n hn, h n (by omega) (by omega), add_sub_right_comm, ih, add_sub_right_comm]

end SignTwist

end QuantumInvariant
