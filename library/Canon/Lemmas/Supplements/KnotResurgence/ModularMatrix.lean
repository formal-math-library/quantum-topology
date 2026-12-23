/-
Two matrices of functions on the upper half-plane whose values at `τ` and `-1/τ` have a simple
product.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrices of functions at `τ` and `-1/τ`

Let `p` and `p'` be square matrices of functions on the upper half-plane whose rows are multiplied
by constants under the translation of `τ` by `1`.  If the product of `p(τ)ᵀ`, a matrix of constants
times powers of `b = √τ`, and `p'(-1/τ)` is known for all `τ`, then the values of `p` and `p'` at
the same point satisfy a bilinear relation.  It comes from the three points `τ - 1`, `-1/τ` and
`1 - 1/τ`.

## Main results

* `Supplements.IsModularPair.transpose_mul_mul`
* `Supplements.IsModularPair.sum_eq`
-/

noncomputable section

open Complex

open scoped Matrix

namespace Supplements

/-- Elimination of two matrices from three products. -/
theorem mul_mul_eq_of_mul_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q R₁ R₂ R₃ S₃ A₁ A₂ A₃ B₃ : Matrix ι ι ℂ} (h₁ : P * R₁ = A₁) (h₂ : R₂ * Q = A₂)
    (h₃ : P * R₃ * Q = A₃) (hR : R₃ * S₃ = 1) (hA : A₃ * B₃ = 1) :
    R₂ * S₃ * R₁ = A₂ * B₃ * A₁ := by
  have hP : R₃ * Q * B₃ * P = 1 := by
    rw [mul_eq_one_comm, ← hA, ← h₃]
    simp only [mul_assoc]
  have hQ : Q * (B₃ * P * R₃) = 1 := by
    rw [mul_eq_one_comm, mul_assoc, mul_assoc, ← mul_assoc P, h₃, mul_eq_one_comm, hA]
  calc R₂ * S₃ * R₁ = R₂ * (Q * (B₃ * P * R₃)) * S₃ * (R₃ * Q * B₃ * P * R₁) := by
        rw [hP, hQ, mul_one, one_mul]
    _ = R₂ * Q * B₃ * P * (R₃ * S₃) * R₃ * Q * B₃ * (P * R₁) := by simp only [mul_assoc]
    _ = A₂ * B₃ * (P * R₃ * Q) * B₃ * A₁ := by rw [hR, h₂, h₁, mul_one]; simp only [mul_assoc]
    _ = A₂ * B₃ * A₁ := by rw [h₃, mul_assoc (A₂ * B₃), hA, mul_one]

/-- Two matrices `p` and `p'` of functions of `τ`.  Under the translation of `τ` by `1` their rows
are multiplied by `μ` and `μ'`, and for `τ = b²` the product of `p(τ)ᵀ`, the matrix `bⁿ a bⁿ'` and
`p'(-1/τ)` is the matrix in which the state integral of the figure-eight knot is bilinear. -/
structure IsModularPair (p p' : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (a : Matrix (Fin 2) (Fin 2) ℂ)
    (n n' : Fin 2 → ℤ) (μ μ' : Fin 2 → ℂ) (C : ℂ) : Prop where
  /-- The translation of `p`. -/
  add_one : ∀ τ, p (τ + 1) = .diagonal μ * p τ
  /-- The translation of `p'`. -/
  add_one' : ∀ τ, p' (τ + 1) = .diagonal μ' * p' τ
  /-- The relation of the values at `τ` and `-1/τ`. -/
  transpose_mul : ∀ b : ℂ, 0 < b.re → 0 < (b ^ 2).im →
    (p (b ^ 2))ᵀ * (.diagonal (fun i => b ^ n i) * a * .diagonal (fun j => b ^ n' j) *
      p' (-(b ^ 2)⁻¹)) = C • !![0, -b⁻¹; b, 0]

namespace IsModularPair

variable {p p' : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {a a' : Matrix (Fin 2) (Fin 2) ℂ}
  {n n' : Fin 2 → ℤ} {μ μ' : Fin 2 → ℂ} {C : ℂ}

/-- The matrix of constants is invertible. -/
theorem exists_mul_eq_one (h : IsModularPair p p' a n n' μ μ' C) (hC : C ≠ 0) : ∃ a', a * a' = 1 := by
  refine ⟨a⁻¹, Matrix.mul_nonsing_inv a (Ne.isUnit fun h₀ => ?_)⟩
  have := congrArg Matrix.det (h.transpose_mul (1 + I) (by simp) (by simp [pow_two]))
  have h1 : 1 + I ≠ 0 := fun h => by simpa using congrArg re h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, h₀, Matrix.det_smul,
    Matrix.det_fin_two_of] at this
  exact pow_ne_zero 2 hC (by simpa [h1] using this.symm)

/-- The constants in the matrix of the relation at one point. -/
def crossCoefficient (a a' : Matrix (Fin 2) (Fin 2) ℂ) (n n' : Fin 2 → ℤ) (μ μ' : Fin 2 → ℂ)
    (i j m k : Fin 2) : ℂ :=
  (μ i)⁻¹ * a i k * μ' k * a' k m * (μ m)⁻¹ * I ^ n m * a m j * I ^ n' j

/-- The matrix of the relation at one point `b²`, where `b₁² = b² - 1`. -/
def crossMatrix (a a' : Matrix (Fin 2) (Fin 2) ℂ) (n n' : Fin 2 → ℤ) (μ μ' : Fin 2 → ℂ)
    (b₁ b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  .diagonal (fun i => (μ i)⁻¹ * b₁ ^ n i) * (a * .diagonal (fun k => μ' k * b ^ n' k) * a') *
    (.diagonal (fun i => (μ i)⁻¹ * (I / b₁) ^ n i) * a * .diagonal fun j => (I / b) ^ n' j)

/-- The entries of this matrix are sums of products of powers of `b₁` and `b`. -/
theorem crossMatrix_apply {b₁ b : ℂ} (hb₁ : b₁ ≠ 0) (hb : b ≠ 0) (i j : Fin 2) :
    crossMatrix a a' n n' μ μ' b₁ b i j = ∑ m, ∑ k, crossCoefficient a a' n n' μ μ' i j m k *
      (b₁ ^ (n i - n m) * b ^ (n' k - n' j)) := by
  rw [crossMatrix, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, zpow_sub₀ hb₁, zpow_sub₀ hb, div_zpow, div_zpow, crossCoefficient]
  ring

/-- **A relation of the values at one point.** -/
theorem transpose_mul_mul (h : IsModularPair p p' a n n' μ μ' C) (ha : a * a' = 1) (hμ : ∀ i, μ i ≠ 0)
    (hμ' : ∀ i, μ' i ≠ 0) (hC : C ≠ 0) {b b₁ : ℂ} (hb : 0 < b.re) (hb' : 0 < (b ^ 2).im)
    (hb₁ : 0 < b₁.re) (h₁ : b₁ ^ 2 = b ^ 2 - 1) :
    (p (b ^ 2))ᵀ * crossMatrix a a' n n' μ μ' b₁ b * p' (b ^ 2) = (C * I) • !![0, 1; 1, 0] := by
  have him {x : ℂ} (hx : 0 < x.re) (hx' : 0 < (x ^ 2).im) : 0 < x.im := by
    rw [pow_two, mul_im] at hx'
    by_contra! h0
    nlinarith
  have hi := him hb hb'
  have hb₁' : 0 < (b₁ ^ 2).im := by simpa [h₁] using hb'
  have hi₁ := him hb₁ hb₁'
  have hb₀ : b ≠ 0 := fun h0 => by simp [h0] at hb
  have hb₁₀ : b₁ ≠ 0 := fun h0 => by simp [h0] at hb₁
  have hs : 0 < normSq b := normSq_pos.2 hb₀
  have hI : 0 < (-(b ^ 2)⁻¹).im := by
    rw [neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hb' (normSq_pos.2 (pow_ne_zero 2 hb₀))
  have e₁ : (I / b) ^ 2 = -(b ^ 2)⁻¹ := by
    rw [div_pow, I_sq]
    ring
  have e₂ : (b₁ / b) ^ 2 = -(b ^ 2)⁻¹ + 1 := by
    rw [div_pow, h₁]
    field_simp
    ring
  have e₃ : -(b₁ ^ 2)⁻¹ = -((b₁ / b) ^ 2)⁻¹ + 1 := by
    have : b ^ 2 - 1 ≠ 0 := h₁ ▸ pow_ne_zero 2 hb₁₀
    rw [div_pow, h₁]
    field_simp
    ring
  have k₁ := h.transpose_mul (I / b) (by
      rw [div_re]
      simp only [I_re, I_im, zero_mul, zero_div, zero_add, one_mul]
      positivity) (e₁ ▸ hI)
  have k₂ := h.transpose_mul b₁ hb₁ hb₁'
  have k₃ := h.transpose_mul (b₁ / b) (by
      rw [div_re]
      positivity) (by rw [e₂, add_im, one_im, add_zero]; exact hI)
  have t₁ : p (b₁ ^ 2) = .diagonal (fun i => (μ i)⁻¹) * p (b ^ 2) := by
    have := h.add_one (b₁ ^ 2)
    rw [h₁, sub_add_cancel] at this
    rw [this, ← mul_assoc, Matrix.diagonal_mul_diagonal, h₁]
    simp [hμ]
  have t₂ : p ((b₁ / b) ^ 2) = .diagonal μ * p (-(b ^ 2)⁻¹) := by
    rw [e₂, h.add_one]
  have t₃ : p' (-((b₁ / b) ^ 2)⁻¹) = .diagonal (fun i => (μ' i)⁻¹) * p' (-(b₁ ^ 2)⁻¹) := by
    rw [e₃, h.add_one', ← mul_assoc, Matrix.diagonal_mul_diagonal]
    simp [hμ']
  rw [e₁, inv_neg, inv_inv, neg_neg] at k₁
  rw [t₁, Matrix.transpose_mul, Matrix.diagonal_transpose] at k₂
  rw [t₂, t₃, Matrix.transpose_mul, Matrix.diagonal_transpose] at k₃
  have key := mul_mul_eq_of_mul_mul
    (R₂ := (p (b ^ 2))ᵀ * (.diagonal (fun i => (μ i)⁻¹) * .diagonal (fun i => b₁ ^ n i) * a *
      .diagonal fun j => b₁ ^ n' j))
    (R₃ := .diagonal μ * .diagonal (fun i => (b₁ / b) ^ n i) * a *
      .diagonal (fun j => (b₁ / b) ^ n' j) * .diagonal fun j => (μ' j)⁻¹)
    (S₃ := .diagonal μ' * .diagonal (fun j => ((b₁ / b) ^ n' j)⁻¹) * a' *
      .diagonal fun i => ((b₁ / b) ^ n i)⁻¹ * (μ i)⁻¹)
    (B₃ := C⁻¹ • !![0, (b₁ / b)⁻¹; -(b₁ / b), 0]) k₁ (by simpa only [mul_assoc] using k₂)
    (by simpa only [mul_assoc] using k₃) ?_ ?_
  · have d₁ : (.diagonal fun i => (μ i)⁻¹ * b₁ ^ n i : Matrix (Fin 2) (Fin 2) ℂ) =
        .diagonal (fun i => (μ i)⁻¹) * .diagonal fun i => b₁ ^ n i :=
      (Matrix.diagonal_mul_diagonal _ _).symm
    have d₂ : (.diagonal fun i => (μ i)⁻¹ * (I / b₁) ^ n i : Matrix (Fin 2) (Fin 2) ℂ) =
        .diagonal (fun i => ((b₁ / b) ^ n i)⁻¹ * (μ i)⁻¹) * .diagonal fun i => (I / b) ^ n i := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      rw [show I / b = I / b₁ * (b₁ / b) by field_simp, mul_zpow]
      have := zpow_ne_zero (n i) (div_ne_zero hb₁₀ hb₀)
      field_simp
    have d₄ : (.diagonal fun k => μ' k * b ^ n' k : Matrix (Fin 2) (Fin 2) ℂ) =
        .diagonal (fun j => b₁ ^ n' j) * .diagonal μ' *
          .diagonal fun j => ((b₁ / b) ^ n' j)⁻¹ := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      have := zpow_ne_zero (n' j) hb₁₀
      have := zpow_ne_zero (n' j) hb₀
      rw [div_zpow]
      field_simp
    rw [crossMatrix, d₁, d₂, d₄]
    refine Eq.trans ?_ (key.trans ?_)
    · simp only [mul_assoc]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
      all_goals field_simp
  · have d₃ (x y : Fin 2 → ℂ) (hxy : ∀ i, x i * y i = 1) :
        (.diagonal x * .diagonal y : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, funext hxy, Matrix.diagonal_one]
    calc _ = .diagonal μ * .diagonal (fun i => (b₁ / b) ^ n i) *
          (a * (.diagonal (fun j => (b₁ / b) ^ n' j) * (.diagonal (fun j => (μ' j)⁻¹) *
            .diagonal μ') * .diagonal fun j => ((b₁ / b) ^ n' j)⁻¹) * a') *
            .diagonal fun i => ((b₁ / b) ^ n i)⁻¹ * (μ i)⁻¹ := by simp only [mul_assoc]
      _ = 1 := by
        rw [d₃ _ _ fun i => inv_mul_cancel₀ (hμ' i), mul_one,
          d₃ _ _ fun j => mul_inv_cancel₀ (zpow_ne_zero (n' j) (div_ne_zero hb₁₀ hb₀)), mul_one, ha,
          mul_one, Matrix.diagonal_mul_diagonal]
        refine d₃ _ _ fun i => ?_
        have := zpow_ne_zero (n i) (div_ne_zero hb₁₀ hb₀)
        have := hμ i
        field_simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
    all_goals field_simp

/-- The relation as a sum, for two vectors. -/
theorem sum_eq (h : IsModularPair p p' a n n' μ μ' C) (ha : a * a' = 1) (hμ : ∀ i, μ i ≠ 0)
    (hμ' : ∀ i, μ' i ≠ 0) (hC : C ≠ 0) {b b₁ : ℂ} (hb : 0 < b.re) (hb' : 0 < (b ^ 2).im)
    (hb₁ : 0 < b₁.re) (h₁ : b₁ ^ 2 = b ^ 2 - 1) (u u' : Fin 2 → ℂ) :
    ∑ i, ∑ j, crossMatrix a a' n n' μ μ' b₁ b i j * (p (b ^ 2) *ᵥ u) i * (p' (b ^ 2) *ᵥ u') j =
      C * I * (u 0 * u' 1 + u 1 * u' 0) := by
  have key := congrArg (fun M => u ⬝ᵥ (M *ᵥ u'))
    (h.transpose_mul_mul ha hμ hμ' hC hb hb' hb₁ h₁)
  simp only [← Matrix.mulVec_mulVec] at key
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at key
  have hr : u ⬝ᵥ (((C * I) • !![0, 1; 1, 0]) *ᵥ u') = C * I * (u 0 * u' 1 + u 1 * u' 0) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [hr] at key
  generalize p (b ^ 2) *ᵥ u = v at key ⊢
  generalize p' (b ^ 2) *ᵥ u' = v' at key ⊢
  rw [← key, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end IsModularPair

end Supplements

end
