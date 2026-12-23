import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Monotone couplings on an interval

Two nonnegative vectors on `Fin n` with the same total are coupled by cutting the interval
`[0, total]` at the partial sums of both. When all entries are within a factor `1 ± η` of one
value, the coupling only joins indices less than `1 + 2ηn` apart.

## Main results

* `SurfaceSubgroups.Matching.sum_coupling`: the coupling has the given marginals.
* `SurfaceSubgroups.Matching.abs_sub_lt_of_coupling_ne_zero`: it joins only nearby indices.
-/

open Finset

namespace SurfaceSubgroups.Matching

variable {n : ℕ}

/-- The sum of the entries of a vector before the index `k`. -/
def partialSum (a : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, if h : i < n then a ⟨i, h⟩ else 0

/-- The next partial sum. -/
theorem partialSum_succ (a : Fin n → ℝ) (i : Fin n) :
    partialSum a (i + 1) = partialSum a i + a i := by
  simp [partialSum, sum_range_succ, i.isLt]

/-- The last partial sum is the total. -/
theorem partialSum_total (a : Fin n → ℝ) : partialSum a n = ∑ i, a i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if h : i < n then a ⟨i, h⟩ else 0) n |>.symm.trans
    (Finset.sum_congr rfl fun i _ => by simp [i.isLt]) |>.symm]
  rfl

/-- Partial sums of a nonnegative vector increase. -/
theorem partialSum_mono {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) {k l : ℕ} (h : k ≤ l) :
    partialSum a k ≤ partialSum a l :=
  sum_le_sum_of_subset_of_nonneg (by intro x hx; rw [mem_range] at hx ⊢; omega)
    fun i _ _ => by split_ifs <;> simp [ha]

/-- Bounds on the entries bound the partial sums. -/
theorem partialSum_bounds {a : Fin n → ℝ} {lo hi : ℝ} (ha : ∀ i, lo ≤ a i ∧ a i ≤ hi) {k : ℕ}
    (hk : k ≤ n) : k * lo ≤ partialSum a k ∧ partialSum a k ≤ k * hi := by
  have h : ∀ i ∈ range k, lo ≤ (if h : i < n then a ⟨i, h⟩ else 0) ∧
      (if h : i < n then a ⟨i, h⟩ else 0) ≤ hi := fun i hi' => by
    rw [mem_range] at hi'
    have : i < n := by omega
    simpa [this] using ha ⟨i, this⟩
  exact ⟨by simpa [partialSum] using card_nsmul_le_sum (range k) _ lo fun i hi' => (h i hi').1,
    by simpa [partialSum] using sum_le_card_nsmul (range k) _ hi fun i hi' => (h i hi').2⟩

/-- The length of the overlap of the `i`th interval of `a` with the `j`th interval of `b`. -/
def coupling (a b : Fin n → ℝ) (i j : Fin n) : ℝ :=
  max 0 (min (partialSum a (i + 1)) (partialSum b (j + 1)) -
    max (partialSum a i) (partialSum b j))

/-- The coupling is nonnegative. -/
theorem coupling_nonneg (a b : Fin n → ℝ) (i j : Fin n) : 0 ≤ coupling a b i j :=
  le_max_left _ _

/-- The coupling is symmetric in the two vectors. -/
theorem coupling_comm (a b : Fin n → ℝ) (i j : Fin n) : coupling a b i j = coupling b a j i := by
  unfold coupling
  rw [min_comm, max_comm (partialSum a i)]

/-- The coupling has the first vector as its first marginal. -/
theorem sum_coupling {a b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∑ i, a i = ∑ i, b i) (i : Fin n) : ∑ j, coupling a b i j = a i := by
  let x := partialSum a i
  let x' := partialSum a (i + 1)
  have hx : x ≤ x' := partialSum_mono ha (Nat.le_succ _)
  let c : ℕ → ℝ := fun k => min x' (max x (partialSum b k))
  have key : ∀ j : Fin n, coupling a b i j = c (j + 1) - c j := fun j => by
    have hy : partialSum b j ≤ partialSum b (j + 1) := partialSum_mono hb (Nat.le_succ _)
    simp only [coupling, c, x, x'] at hx ⊢
    rcases le_total (partialSum b j) (partialSum a i) with h₁ | h₁ <;>
      rcases le_total (partialSum b (j + 1)) (partialSum a (i + 1)) with h₂ | h₂ <;>
      rcases le_total (partialSum b (j + 1)) (partialSum a i) with h₃ | h₃ <;>
      rcases le_total (partialSum b j) (partialSum a (i + 1)) with h₄ | h₄ <;>
      simp only [min_def, max_def] <;> split_ifs <;> linarith
  rw [Finset.sum_congr rfl fun j _ => key j, Fin.sum_univ_eq_sum_range (fun k => c (k + 1) - c k) n,
    sum_range_sub]
  have h0 : c 0 = x := by
    have : 0 ≤ x := by simpa [x, partialSum] using partialSum_mono ha (Nat.zero_le (i : ℕ))
    simp only [c, show partialSum b 0 = 0 by simp [partialSum]]
    rw [max_eq_left this, min_eq_right hx]
  have hn : c n = x' := by
    have : x' ≤ partialSum a n := partialSum_mono ha i.isLt
    rw [partialSum_total, h, ← partialSum_total] at this
    exact min_eq_left (le_max_of_le_right this)
  rw [h0, hn]
  simp only [x, x', partialSum_succ, add_sub_cancel_left]

/-- With entries within a factor `1 ± η` of one value the coupling joins only indices less than
`1 + 2ηn` apart. -/
theorem abs_sub_lt_of_coupling_ne_zero {a b : Fin n → ℝ} {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η)
    (ha : ∀ i, c * (1 - η) ≤ a i ∧ a i ≤ c * (1 + η))
    (hb : ∀ i, c * (1 - η) ≤ b i ∧ b i ≤ c * (1 + η)) {i j : Fin n}
    (h : coupling a b i j ≠ 0) : |(i : ℝ) - j| < 1 + 2 * η * n := by
  have key : ∀ {a b : Fin n → ℝ}, (∀ i, c * (1 - η) ≤ a i ∧ a i ≤ c * (1 + η)) →
      (∀ i, c * (1 - η) ≤ b i ∧ b i ≤ c * (1 + η)) → ∀ {i j : Fin n},
      coupling a b i j ≠ 0 → (j : ℝ) - i < 1 + 2 * η * n := by
    intro a b ha hb i j h
    have hlt : partialSum b j < partialSum a (i + 1) := by
      by_contra hle
      push Not at hle
      refine h (max_eq_left ?_)
      linarith [min_le_left (partialSum a (i + 1)) (partialSum b (j + 1)),
        le_max_right (partialSum a i) (partialSum b j)]
    have h₁ := (partialSum_bounds hb (j.isLt.le)).1
    have h₂ := (partialSum_bounds ha (k := i + 1) i.isLt).2
    push_cast at h₂
    have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have hj : (j : ℝ) ≤ n := by exact_mod_cast j.isLt.le
    have : (j : ℝ) * (1 - η) < ((i : ℝ) + 1) * (1 + η) := by nlinarith
    nlinarith
  exact abs_lt.2 ⟨by linarith [key ha hb h],
    key hb ha (by rwa [coupling_comm])⟩

end SurfaceSubgroups.Matching
