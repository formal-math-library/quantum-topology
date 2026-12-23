import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Canon.Lemmas.Matrix.FinsuppOpNorm

/-!
# The adjacency matrices of paths

The path on `n` vertices has the adjacency matrix with entry `1` at `(w, v)` when
`w + 1 = v` or `v + 1 = w`, and `0` otherwise. The vector with entries `sin ((k + 1) π / (n + 1))`
is a strictly positive eigenvector with eigenvalue `2 cos (π / (n + 1))`, so this number is the
`ℓ²` operator norm of the matrix. For the half-line `0 - 1 - 2 - ⋯` the least upper bound of
`Canon.Lemmas.Matrix.FinsuppOpNorm` is `2`.

## Main results

* `PathKernel.sum_mul_sin`, `PathKernel.sin_pos`: the eigenvector of the finite path.
* `PathKernel.path_eq`: the value `2 cos (π / (n + 1))` for the path on `n` vertices.
* `PathKernel.halfLine_eq_two`: the value `2` for the half-line.
-/

namespace PathKernel

open Real
open scoped ENNReal

/-- The vector with entries `sin ((k + 1) θ)`, `θ = π / (n + 1)`, is an eigenvector of the
adjacency matrix of the path on `n` vertices, with eigenvalue `2 cos θ`. -/
theorem sum_mul_sin (n : ℕ) (v : Fin n) :
    ∑ w : Fin n, (if v.val + 1 = w.val ∨ w.val + 1 = v.val then (1 : ℝ) else 0)
        * sin (((w.val : ℝ) + 1) * (π / (n + 1)))
      = 2 * cos (π / (n + 1)) * sin (((v.val : ℝ) + 1) * (π / (n + 1))) := by
  set θ : ℝ := π / (n + 1) with hθ
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hpi : ((n : ℝ) + 1) * θ = π := by rw [hθ]; field_simp
  have hsplit : ∀ w : Fin n,
      (if v.val + 1 = w.val ∨ w.val + 1 = v.val then (1 : ℝ) else 0) * sin (((w.val : ℝ) + 1) * θ)
        = (if v.val + 1 = w.val then sin (((w.val : ℝ) + 1) * θ) else 0)
          + (if w.val + 1 = v.val then sin (((w.val : ℝ) + 1) * θ) else 0) := by
    intro w
    by_cases h1 : v.val + 1 = w.val
    · have h2 : ¬ w.val + 1 = v.val := by omega
      simp [h1, h2]
    · by_cases h2 : w.val + 1 = v.val <;> simp [h1, h2]
  simp only [hsplit, Finset.sum_add_distrib]
  have e1 : ∑ w : Fin n, (if v.val + 1 = w.val then sin (((w.val : ℝ) + 1) * θ) else 0)
      = sin (((v.val : ℝ) + 2) * θ) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun i => if v.val + 1 = i then sin (((i : ℝ) + 1) * θ) else 0) n, Finset.sum_ite_eq]
    by_cases h : v.val + 1 < n
    · rw [if_pos (Finset.mem_range.mpr h)]
      push_cast
      ring_nf
    · have hv : v.val + 1 = n := by have := v.isLt; omega
      rw [if_neg (by simpa using h)]
      have : ((v.val : ℝ) + 2) * θ = π := by
        rw [← hpi]
        have : (v.val : ℝ) + 1 = n := by exact_mod_cast hv
        rw [← this]
        ring
      rw [this, sin_pi]
  have e2 : ∑ w : Fin n, (if w.val + 1 = v.val then sin (((w.val : ℝ) + 1) * θ) else 0)
      = sin ((v.val : ℝ) * θ) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun i => if i + 1 = v.val then sin (((i : ℝ) + 1) * θ) else 0) n]
    rcases Nat.eq_zero_or_pos v.val with h0 | hpos
    · rw [h0, Finset.sum_eq_zero fun i _ => by simp]
      simp
    · obtain ⟨k, hk⟩ : ∃ k, v.val = k + 1 := ⟨v.val - 1, by omega⟩
      rw [hk]
      simp only [Nat.add_right_cancel_iff]
      rw [Finset.sum_ite_eq' , if_pos (Finset.mem_range.mpr (by have := v.isLt; omega))]
      push_cast
      rfl
  rw [e1, e2]
  have h3 : ((v.val : ℝ) + 2) * θ = ((v.val : ℝ) + 1) * θ + θ := by ring
  have h4 : (v.val : ℝ) * θ = ((v.val : ℝ) + 1) * θ - θ := by ring
  rw [h3, h4, sin_add, sin_sub]
  ring

/-- The entries `sin ((k + 1) π / (n + 1))`, `k < n`, are strictly positive. -/
theorem sin_pos (n : ℕ) (v : Fin n) : 0 < sin (((v.val : ℝ) + 1) * (π / (n + 1))) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  apply sin_pos_of_pos_of_lt_pi
  · positivity
  · have hv : ((v.val : ℝ) + 1) < (n : ℝ) + 1 := by
      have := v.isLt
      exact_mod_cast Nat.succ_lt_succ this
    calc ((v.val : ℝ) + 1) * (π / (n + 1)) < ((n : ℝ) + 1) * (π / (n + 1)) :=
          mul_lt_mul_of_pos_right hv (by positivity)
      _ = π := by field_simp

/-- The least upper bound attached to the adjacency matrix of the path on `n ≥ 1` vertices is
`2 cos (π / (n + 1))`. -/
theorem path_eq (n : ℕ) (hn : 0 < n) (A : Fin n → Fin n → ℝ)
    (hA : ∀ w v, A w v = if w.val + 1 = v.val ∨ v.val + 1 = w.val then 1 else 0) (N : ℝ≥0∞)
    (hN : N = ⨆ x : {x : Fin n →₀ ℝ // ∑ v ∈ x.support, x v ^ 2 ≤ 1},
      (∑' w, ENNReal.ofReal ((∑ v ∈ x.1.support, A w v * x.1 v) ^ 2)) ^ (1 / 2 : ℝ)) :
    N = ENNReal.ofReal (2 * cos (π / (n + 1))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine FinsuppOpNorm.eq_ofReal_of_pos_eigenvector A N hN
    (fun i j => by rw [hA]; split_ifs <;> norm_num)
    (fun i j => by rw [hA, hA]; simp only [or_comm])
    (fun v => sin (((v.val : ℝ) + 1) * (π / (n + 1)))) (sin_pos n) fun i => ?_
  simp only [hA]
  exact sum_mul_sin n i

/-- Row sums of the adjacency matrix of the half-line against the weights `j + 1`: every finite
partial row sum at the vertex `i` is at most `2 * (i + 1)`. -/
theorem halfLine_row_le (i : ℕ) (u : Finset ℕ) :
    ∑ j ∈ u, (if i + 1 = j ∨ j + 1 = i then (1 : ℝ) else 0) * ((j : ℝ) + 1)
      ≤ 2 * ((i : ℝ) + 1) := by
  have hsplit : ∀ j : ℕ, (if i + 1 = j ∨ j + 1 = i then (1 : ℝ) else 0) * ((j : ℝ) + 1)
      = (if i + 1 = j then ((j : ℝ) + 1) else 0) + (if j + 1 = i then ((j : ℝ) + 1) else 0) := by
    intro j
    by_cases h1 : i + 1 = j
    · have h2 : ¬ j + 1 = i := by omega
      simp [h1, h2]
    · by_cases h2 : j + 1 = i <;> simp [h1, h2]
  simp only [hsplit, Finset.sum_add_distrib]
  have e1 : ∑ j ∈ u, (if i + 1 = j then ((j : ℝ) + 1) else 0) ≤ (i : ℝ) + 2 := by
    rw [Finset.sum_ite_eq]
    split_ifs
    · push_cast; linarith
    · positivity
  have e2 : ∑ j ∈ u, (if j + 1 = i then ((j : ℝ) + 1) else 0) ≤ (i : ℝ) := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0, Finset.sum_eq_zero fun j _ => by simp]
      simp
    · obtain ⟨k, hk⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rw [hk]
      simp only [Nat.add_right_cancel_iff]
      rw [Finset.sum_ite_eq']
      split_ifs
      · push_cast; linarith
      · positivity
  linarith

/-- On the constant vector `1` on `{0, …, n - 1}`, the adjacency matrix of the half-line takes
the value `2` at every vertex `w` with `1 ≤ w` and `w + 1 < n`. -/
theorem halfLine_sum_range (n w : ℕ) (h1 : 1 ≤ w) (h2 : w + 1 < n) :
    ∑ v ∈ Finset.range n, (if w + 1 = v ∨ v + 1 = w then (1 : ℝ) else 0) * 1 = 2 := by
  have hsplit : ∀ v : ℕ, (if w + 1 = v ∨ v + 1 = w then (1 : ℝ) else 0) * 1
      = (if w + 1 = v then (1 : ℝ) else 0) + (if v = w - 1 then (1 : ℝ) else 0) := by
    intro v
    by_cases h1' : w + 1 = v
    · rw [if_pos (Or.inl h1'), if_pos h1', if_neg (by omega)]
      norm_num
    · by_cases h2' : v + 1 = w
      · rw [if_pos (Or.inr h2'), if_neg h1', if_pos (by omega)]
        norm_num
      · rw [if_neg (by tauto), if_neg h1', if_neg (by omega)]
        norm_num
  simp only [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr h2),
    if_pos (Finset.mem_range.mpr (by omega))]
  norm_num

/-- The least upper bound attached to the adjacency matrix of the half-line `0 - 1 - 2 - ⋯` is
`2`. -/
theorem halfLine_eq_two (A : ℕ → ℕ → ℝ)
    (hA : ∀ w v, A w v = if w + 1 = v ∨ v + 1 = w then 1 else 0) (N : ℝ≥0∞)
    (hN : N = ⨆ x : {x : ℕ →₀ ℝ // ∑ v ∈ x.support, x v ^ 2 ≤ 1},
      (∑' w, ENNReal.ofReal ((∑ v ∈ x.1.support, A w v * x.1 v) ^ 2)) ^ (1 / 2 : ℝ)) :
    N = 2 := by
  rw [← ENNReal.ofReal_ofNat 2]
  refine le_antisymm ?_ ?_
  · refine FinsuppOpNorm.le_ofReal_of_pos A N hN (fun i j => by rw [hA]; split_ifs <;> norm_num)
      (fun i j => by rw [hA, hA]; simp only [or_comm]) (fun j => (j : ℝ) + 1)
      (fun j => by positivity) (by norm_num) fun i u => ?_
    simp only [hA]
    exact halfLine_row_le i u
  · refine FinsuppOpNorm.ofReal_le_of_forall_lt A N hN fun c h0 hc => ?_
    have hpos : 0 < 4 - c ^ 2 := by nlinarith
    obtain ⟨n, hn⟩ := exists_nat_gt (8 / (4 - c ^ 2) + 2)
    have hn2 : (2 : ℝ) < n := by
      have : 0 < 8 / (4 - c ^ 2) := by positivity
      linarith
    have hn2' : 2 < n := by exact_mod_cast hn2
    refine ⟨Finset.range n, Finset.Ico 1 (n - 1), fun _ => 1, ?_⟩
    have hsum : ∑ w ∈ Finset.Ico 1 (n - 1), (∑ v ∈ Finset.range n, A w v * 1) ^ 2
        = 4 * ((n : ℝ) - 2) := by
      have h4 : ∀ w ∈ Finset.Ico 1 (n - 1), (∑ v ∈ Finset.range n, A w v * 1) ^ 2 = 4 := by
        intro w hw
        rw [Finset.mem_Ico] at hw
        simp only [hA]
        rw [halfLine_sum_range n w hw.1 (by omega)]
        norm_num
      rw [Finset.sum_congr rfl h4]
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hsum]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have h8 : 8 / (4 - c ^ 2) < (n : ℝ) - 2 := by linarith
    rw [div_lt_iff₀ hpos] at h8
    nlinarith

end PathKernel
