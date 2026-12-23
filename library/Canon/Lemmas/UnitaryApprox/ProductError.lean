import Canon.Lemmas.UnitaryApprox.Base

/-!
# Products of approximate unitary matrices

Let `M a` be unitary matrices, one for every letter `a`, and let `N a` be approximations with
Frobenius distance at most `η` from `M a`. The matrix `(w.map N).prod` of a word `w` in the
approximations then lies within `(1 + η) ^ w.length - 1` of the matrix `(w.map M).prod` of the
word: the errors of the letters add up, each multiplied by at most `1 + η` for every letter before
it. For `2 * w.length * η ≤ 1` this is at most `2 * w.length * η`.

* `norm_prod_map_sub_prod_map_le`, `sqrt_sum_normSq_prod_map_sub_prod_map_le`: the bound, for
  Mathlib's Frobenius norm and for explicit sums.
* `sqrt_sum_normSq_prod_map_sub_prod_map_le_mul`: the linear bound.

Distances are Frobenius distances, written as the explicit sums
`∑ i, ∑ j, Complex.normSq ((A - B) i j)` of their squares, or as the square roots of these sums.
-/

namespace UnitaryApprox

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For `0 ≤ η` with `2 * L * η ≤ 1`, the number `(1 + η) ^ L - 1` is at most `2 * L * η`. -/
theorem one_add_pow_sub_one_le_mul {η : ℝ} (hη : 0 ≤ η) :
    ∀ L : ℕ, 2 * (L : ℝ) * η ≤ 1 → (1 + η) ^ L - 1 ≤ 2 * (L : ℝ) * η
  | 0, _ => by simp
  | L + 1, h => by
    have hL : 2 * (L : ℝ) * η ≤ 1 := by
      push_cast at h
      nlinarith
    have ih := one_add_pow_sub_one_le_mul hη L hL
    have h₁ : (1 + η) ^ (L + 1) = (1 + η) ^ L * (1 + η) := pow_succ _ _
    have h₂ : (1 + η) ^ L * (1 + η) ≤ (1 + 2 * (L : ℝ) * η) * (1 + η) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h₃ : 2 * (L : ℝ) * η * η ≤ η := by nlinarith
    push_cast
    nlinarith

section ProductNorm

open scoped Matrix.Norms.Frobenius

/-- Multiplying on the left by a matrix within `η` of a unitary matrix multiplies the Frobenius
norm by at most `1 + η`. -/
theorem norm_mul_le_of_norm_sub_unitary_le {a b : Matrix ι ι ℂ} {η : ℝ}
    (ha : a ∈ Matrix.unitaryGroup ι ℂ) (hab : ‖b - a‖ ≤ η) (Y : Matrix ι ι ℂ) :
    ‖b * Y‖ ≤ (1 + η) * ‖Y‖ := by
  have e : b * Y = a * Y + (b - a) * Y := by
    rw [Matrix.sub_mul, add_sub_cancel]
  calc ‖b * Y‖ = ‖a * Y + (b - a) * Y‖ := by rw [e]
    _ ≤ ‖a * Y‖ + ‖(b - a) * Y‖ := norm_add_le _ _
    _ ≤ ‖Y‖ + ‖b - a‖ * ‖Y‖ := by
      rw [frobenius_norm_unitary_mul ha]
      exact add_le_add_right (Matrix.frobenius_norm_mul _ _) _
    _ ≤ ‖Y‖ + η * ‖Y‖ := by
      have := mul_le_mul_of_nonneg_right hab (norm_nonneg Y)
      linarith
    _ = (1 + η) * ‖Y‖ := by ring

/-- A product of unitary matrices is unitary. -/
theorem prod_map_mem_unitaryGroup {α : Type*} {M : α → Matrix ι ι ℂ}
    (hM : ∀ a, M a ∈ Matrix.unitaryGroup ι ℂ) (w : List α) :
    (w.map M).prod ∈ Matrix.unitaryGroup ι ℂ := by
  induction w with
  | nil => simp
  | cons a w ih => simpa using mul_mem (hM a) ih

/-- **The error of a product.** If every `N a` lies within `η` of the unitary matrix `M a`, in
Mathlib's Frobenius norm, then the product of the `N a` along a word `w` lies within
`(1 + η) ^ w.length - 1` of the product of the `M a`. -/
theorem norm_prod_map_sub_prod_map_le {α : Type*} {M N : α → Matrix ι ι ℂ} {η : ℝ}
    (hM : ∀ a, M a ∈ Matrix.unitaryGroup ι ℂ) (hN : ∀ a, ‖N a - M a‖ ≤ η) (w : List α) :
    ‖(w.map N).prod - (w.map M).prod‖ ≤ (1 + η) ^ w.length - 1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hη : 0 ≤ η := (norm_nonneg _).trans (hN a)
    have e : ((a :: w).map N).prod - ((a :: w).map M).prod =
        N a * ((w.map N).prod - (w.map M).prod) + (N a - M a) * (w.map M).prod := by
      simp only [List.map_cons, List.prod_cons]
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel
    have h₁ : ‖N a * ((w.map N).prod - (w.map M).prod)‖ ≤
        (1 + η) * ((1 + η) ^ w.length - 1) :=
      (norm_mul_le_of_norm_sub_unitary_le (hM a) (hN a) _).trans
        (mul_le_mul_of_nonneg_left ih (by linarith))
    have h₂ : ‖(N a - M a) * (w.map M).prod‖ ≤ η := by
      rw [frobenius_norm_mul_unitary _ (prod_map_mem_unitaryGroup hM w)]
      exact hN a
    calc ‖((a :: w).map N).prod - ((a :: w).map M).prod‖
        ≤ ‖N a * ((w.map N).prod - (w.map M).prod)‖ + ‖(N a - M a) * (w.map M).prod‖ := by
          rw [e]
          exact norm_add_le _ _
      _ ≤ (1 + η) * ((1 + η) ^ w.length - 1) + η := add_le_add h₁ h₂
      _ = (1 + η) ^ (a :: w).length - 1 := by
        rw [List.length_cons, pow_succ]
        ring

end ProductNorm

/-- **The error of a product**, with explicit sums. If every `N a` lies within Frobenius
distance `η` of the unitary matrix `M a`, then the product of the `N a` along a word `w` lies
within `(1 + η) ^ w.length - 1` of the product of the `M a`. -/
theorem sqrt_sum_normSq_prod_map_sub_prod_map_le {α : Type*} {M N : α → Matrix ι ι ℂ} {η : ℝ}
    (hM : ∀ a, M a ∈ Matrix.unitaryGroup ι ℂ)
    (hN : ∀ a, Real.sqrt (∑ i, ∑ j, Complex.normSq ((N a - M a) i j)) ≤ η) (w : List α) :
    Real.sqrt (∑ i, ∑ j, Complex.normSq (((w.map N).prod - (w.map M).prod) i j)) ≤
      (1 + η) ^ w.length - 1 := by
  rw [← frobenius_norm_eq_sqrt_sum_normSq]
  exact norm_prod_map_sub_prod_map_le hM
    (fun a => (frobenius_norm_eq_sqrt_sum_normSq _).trans_le (hN a)) w

/-- **The error of a product, linear form.** If every `N a` lies within Frobenius distance `η`
of the unitary matrix `M a` and `2 * w.length * η ≤ 1`, then the product of the `N a` along the
word `w` lies within `2 * w.length * η` of the product of the `M a`. -/
theorem sqrt_sum_normSq_prod_map_sub_prod_map_le_mul {α : Type*} {M N : α → Matrix ι ι ℂ}
    {η : ℝ} (hM : ∀ a, M a ∈ Matrix.unitaryGroup ι ℂ)
    (hN : ∀ a, Real.sqrt (∑ i, ∑ j, Complex.normSq ((N a - M a) i j)) ≤ η) (w : List α)
    (hη : 0 ≤ η) (hw : 2 * (w.length : ℝ) * η ≤ 1) :
    Real.sqrt (∑ i, ∑ j, Complex.normSq (((w.map N).prod - (w.map M).prod) i j)) ≤
      2 * (w.length : ℝ) * η :=
  (sqrt_sum_normSq_prod_map_sub_prod_map_le hM hN w).trans
    (one_add_pow_sub_one_le_mul hη w.length hw)

end UnitaryApprox
