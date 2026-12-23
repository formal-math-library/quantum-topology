import Canon.Lemmas.Complexity.CircuitAcceptance.Basics
import Canon.Lemmas.UnitaryApprox.ProductError

/-!
# Perturbation of the probabilities of a measurement

If a unitary matrix is replaced by a unitary matrix close to it, the probabilities of the
outcomes of a measurement (`Quantum.measureProb`) change little.

* `Quantum.abs_sum_indicator_normSq_sub_le`: for two vectors `u`, `v` of norm at most one, the
  sums of `|u y|²` and of `|v y|²` over any set of indices differ by at most twice the norm of
  `u - v`.
* `Quantum.abs_measureProb_sub_le`: for unitary matrices `U` and `V` the probabilities
  `measureProb U x A` and `measureProb V x A` differ by at most twice the norm of the column `x`
  of `U - V`.
* `UnitaryApprox.sqrt_sum_normSq_prod_map_sub_prod_map_le_sum`: the Frobenius distance of two
  products of unitary matrices is at most the sum of the Frobenius distances of the factors.

Frobenius distances are written as the square roots of the explicit sums
`∑ i, ∑ j, Complex.normSq ((A - B) i j)`.
-/

namespace UnitaryApprox

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- **The error of a product of unitary matrices.** If the `M a` and the `N a` are unitary, the
product of the `N a` along a word lies, in Mathlib's Frobenius norm, within the sum of the
distances of `N a` and `M a` along the word of the product of the `M a`. -/
theorem norm_prod_map_sub_prod_map_le_sum {α : Type*} {M N : α → Matrix ι ι ℂ}
    (hM : ∀ a, M a ∈ Matrix.unitaryGroup ι ℂ) (hN : ∀ a, N a ∈ Matrix.unitaryGroup ι ℂ)
    (w : List α) :
    ‖(w.map N).prod - (w.map M).prod‖ ≤ (w.map fun a => ‖N a - M a‖).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have e : ((a :: w).map N).prod - ((a :: w).map M).prod =
        N a * ((w.map N).prod - (w.map M).prod) + (N a - M a) * (w.map M).prod := by
      simp only [List.map_cons, List.prod_cons]
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel
    have h₁ : ‖N a * ((w.map N).prod - (w.map M).prod)‖ = ‖(w.map N).prod - (w.map M).prod‖ :=
      frobenius_norm_unitary_mul (hN a) _
    have h₂ : ‖(N a - M a) * (w.map M).prod‖ = ‖N a - M a‖ :=
      frobenius_norm_mul_unitary _ (prod_map_mem_unitaryGroup hM w)
    rw [e, List.map_cons, List.sum_cons]
    have h₃ := norm_add_le (N a * ((w.map N).prod - (w.map M).prod))
      ((N a - M a) * (w.map M).prod)
    rw [h₁, h₂] at h₃
    linarith

end Frobenius

/-- **The error of a product of unitary matrices**, with explicit sums. If the `M a` and the
`N a` are unitary, the Frobenius distance of the products of the `N a` and of the `M a` along a
word is at most the sum of the Frobenius distances of `N a` and `M a` along the word. -/
theorem sqrt_sum_normSq_prod_map_sub_prod_map_le_sum {α : Type*} {M N : α → Matrix ι ι ℂ}
    (hM : ∀ a, M a ∈ Matrix.unitaryGroup ι ℂ) (hN : ∀ a, N a ∈ Matrix.unitaryGroup ι ℂ)
    (w : List α) :
    Real.sqrt (∑ i, ∑ j, Complex.normSq (((w.map N).prod - (w.map M).prod) i j)) ≤
      (w.map fun a => Real.sqrt (∑ i, ∑ j, Complex.normSq ((N a - M a) i j))).sum := by
  simp only [← frobenius_norm_eq_sqrt_sum_normSq]
  exact norm_prod_map_sub_prod_map_le_sum hM hN w

/-- If the `M a` and the `N a` are unitary and each `N a` of a word lies within Frobenius
distance `η` of `M a`, the products along the word lie within `w.length * η`. -/
theorem sqrt_sum_normSq_prod_map_sub_prod_map_le_length_mul {α : Type*}
    {M N : α → Matrix ι ι ℂ} (hM : ∀ a, M a ∈ Matrix.unitaryGroup ι ℂ)
    (hN : ∀ a, N a ∈ Matrix.unitaryGroup ι ℂ) (w : List α) {η : ℝ}
    (hη : ∀ a ∈ w, Real.sqrt (∑ i, ∑ j, Complex.normSq ((N a - M a) i j)) ≤ η) :
    Real.sqrt (∑ i, ∑ j, Complex.normSq (((w.map N).prod - (w.map M).prod) i j)) ≤
      w.length * η := by
  refine (sqrt_sum_normSq_prod_map_sub_prod_map_le_sum hM hN w).trans ?_
  have h := List.sum_le_card_nsmul
    (w.map fun a => Real.sqrt (∑ i, ∑ j, Complex.normSq ((N a - M a) i j))) η (by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact hη a ha)
  simpa using h

end UnitaryApprox

namespace Quantum

open Complexity.CircuitAcceptance

/-- For two complex vectors `u` and `v` whose squared norms are at most one, the sums of
`|u y|²` and of `|v y|²` over a set of indices differ by at most twice the norm of `u - v`. -/
theorem abs_sum_indicator_normSq_sub_le {κ : Type*} [Fintype κ] (u v : κ → ℂ)
    (hu : ∑ y, Complex.normSq (u y) ≤ 1) (hv : ∑ y, Complex.normSq (v y) ≤ 1) (A : Set κ) :
    |∑ y, A.indicator (fun y => Complex.normSq (u y)) y -
        ∑ y, A.indicator (fun y => Complex.normSq (v y)) y| ≤
      2 * Real.sqrt (∑ y, Complex.normSq (u y - v y)) := by
  classical
  have h1 : |∑ y, A.indicator (fun y => Complex.normSq (u y)) y -
      ∑ y, A.indicator (fun y => Complex.normSq (v y)) y| ≤
      ∑ y, ‖u y - v y‖ * (‖u y‖ + ‖v y‖) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    have h : |Complex.normSq (u y) - Complex.normSq (v y)| ≤ ‖u y - v y‖ * (‖u y‖ + ‖v y‖) := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        show ‖u y‖ ^ 2 - ‖v y‖ ^ 2 = (‖u y‖ - ‖v y‖) * (‖u y‖ + ‖v y‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg (u y)) (norm_nonneg (v y)))]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (u y) (v y))
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      exact h
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, sub_zero, abs_zero]
      exact mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun y => ‖u y - v y‖)
    (fun y => ‖u y‖ + ‖v y‖)
  have h3 : ∑ y, (‖u y‖ + ‖v y‖) ^ 2 ≤ 4 := by
    have h : ∀ y, (‖u y‖ + ‖v y‖) ^ 2 ≤ 2 * Complex.normSq (u y) + 2 * Complex.normSq (v y) := by
      intro y
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      nlinarith [sq_nonneg (‖u y‖ - ‖v y‖)]
    calc ∑ y, (‖u y‖ + ‖v y‖) ^ 2
        ≤ ∑ y, (2 * Complex.normSq (u y) + 2 * Complex.normSq (v y)) :=
          Finset.sum_le_sum fun y _ => h y
      _ = 2 * ∑ y, Complex.normSq (u y) + 2 * ∑ y, Complex.normSq (v y) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 4 := by linarith
  have h4 : Real.sqrt (∑ y, (‖u y‖ + ‖v y‖) ^ 2) ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h3
  have h5 : ∑ y, ‖u y - v y‖ ^ 2 = ∑ y, Complex.normSq (u y - v y) :=
    Finset.sum_congr rfl fun y _ => (Complex.normSq_eq_norm_sq _).symm
  rw [h5] at h2
  calc |∑ y, A.indicator (fun y => Complex.normSq (u y)) y -
        ∑ y, A.indicator (fun y => Complex.normSq (v y)) y|
      ≤ ∑ y, ‖u y - v y‖ * (‖u y‖ + ‖v y‖) := h1
    _ ≤ Real.sqrt (∑ y, Complex.normSq (u y - v y)) *
        Real.sqrt (∑ y, (‖u y‖ + ‖v y‖) ^ 2) := h2
    _ ≤ Real.sqrt (∑ y, Complex.normSq (u y - v y)) * 2 :=
        mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (∑ y, Complex.normSq (u y - v y)) := mul_comm _ _

variable {n : ℕ}

/-- **Perturbation of a measurement.** For unitary matrices `U` and `V`, the probabilities that
the measurements of `U |x⟩` and of `V |x⟩` give a bit string in `A` differ by at most twice the
norm of the column `x` of `U - V`. -/
theorem abs_measureProb_sub_le {U V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) (x : Fin n → Bool)
    (A : Set (Fin n → Bool)) :
    |measureProb U x A - measureProb V x A| ≤
      2 * Real.sqrt (∑ y, Complex.normSq ((U - V) y x)) :=
  abs_sum_indicator_normSq_sub_le (fun y => U y x) (fun y => V y x) (sum_normSq_col hU x).le
    (sum_normSq_col hV x).le A

end Quantum
