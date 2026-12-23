/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NumberTheory.Roth.Hasse

/-!
# Weighted orders of polynomials in several variables

The calculus of `MvPolynomial.WeightedOrderGE w P a` ("every monomial of `P` has `w`-weight at
least `a`") used in the proof of Roth's lemma: the weighted order is superadditive on products,
drops by at most the weight of the multi-index under a Hasse derivative, and the determinant of a
matrix whose `j`-th column has weighted order at least `c j` has weighted order at least
`∑ j, c j`.

## Main results

* `MvPolynomial.weight_cons`, `MvPolynomial.weight_nonneg`, `MvPolynomial.weight_le_degree_mul`:
  elementary facts on the weight `Finsupp.weight w I` of a multi-index.
* `MvPolynomial.WeightedOrderGE.hasseDeriv`: `D^I P` has weighted order at least
  `a - weight w I`.
* `MvPolynomial.WeightedOrderGE.mul`, `MvPolynomial.WeightedOrderGE.prod`,
  `MvPolynomial.WeightedOrderGE.det`: products and determinants.
-/

open Finsupp

namespace MvPolynomial

variable {σ : Type*} {R : Type*} [CommRing R]

/-- The weight of a multi-index on `Fin (n + 1)` splits off its first coordinate. -/
theorem weight_cons {n : ℕ} (w : Fin (n + 1) → ℝ) (j : ℕ) (I : Fin n →₀ ℕ) :
    weight w (cons j I) = j * w 0 + weight (fun h => w h.succ) I := by
  rw [weight_apply, weight_apply,
    Finsupp.sum_fintype (cons j I) (fun i c => c • w i) (fun i => zero_smul ℕ (w i)),
    Finsupp.sum_fintype I (fun i c => c • w i.succ) (fun i => zero_smul ℕ (w i.succ)),
    Fin.sum_univ_succ]
  simp only [cons_zero, cons_succ, nsmul_eq_mul]

/-- The weight of a multi-index with respect to nonnegative weights is nonnegative. -/
theorem weight_nonneg {w : σ → ℝ} (hw : ∀ h, 0 ≤ w h) (I : σ →₀ ℕ) : 0 ≤ weight w I := by
  rw [weight_apply]
  exact Finset.sum_nonneg fun h _ => nsmul_nonneg (hw h) _

/-- If all weights are at most `b`, the weight of a multi-index is at most its degree times
`b`. -/
theorem weight_le_degree_mul {w : σ → ℝ} {b : ℝ} (hw : ∀ h, w h ≤ b) (I : σ →₀ ℕ) :
    weight w I ≤ I.degree * b := by
  rw [weight_apply, degree_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hw h) (Nat.cast_nonneg _)

/-- The Hasse derivative `D^I` lowers the weighted order by at most the weight of `I`. -/
theorem WeightedOrderGE.hasseDeriv {w : σ → ℝ} {P : MvPolynomial σ R} {a : ℝ}
    (h : WeightedOrderGE w P a) (I : σ →₀ ℕ) :
    WeightedOrderGE w (hasseDeriv I P) (a - weight w I) := by
  intro L hL
  rw [mem_support_iff, coeff_hasseDeriv] at hL
  have hLI : L + I ∈ P.support := mem_support_iff.2 (right_ne_zero_of_mul hL)
  have := h _ hLI
  rw [map_add] at this
  linarith

/-- The zero polynomial has weighted order at least every number. -/
theorem WeightedOrderGE.zero (w : σ → ℝ) (a : ℝ) : WeightedOrderGE w (0 : MvPolynomial σ R) a :=
  fun I hI => by simp at hI

/-- The constant polynomial `1` has weighted order at least `0`. -/
theorem WeightedOrderGE.one (w : σ → ℝ) : WeightedOrderGE w (1 : MvPolynomial σ R) 0 := by
  classical
  intro I hI
  rw [mem_support_iff, coeff_one] at hI
  have h0 : I = 0 := by
    by_contra hne
    exact hI (if_neg (Ne.symm hne))
  rw [h0, map_zero]

/-- The sum of two polynomials of weighted order at least `a` has weighted order at least
`a`. -/
theorem WeightedOrderGE.add {w : σ → ℝ} {P Q : MvPolynomial σ R} {a : ℝ}
    (hP : WeightedOrderGE w P a) (hQ : WeightedOrderGE w Q a) : WeightedOrderGE w (P + Q) a := by
  classical
  intro I hI
  rcases Finset.mem_union.1 (support_add hI) with h | h
  · exact hP I h
  · exact hQ I h

/-- A scalar multiple of a polynomial of weighted order at least `a` has weighted order at
least `a`. -/
theorem WeightedOrderGE.smul {w : σ → ℝ} {P : MvPolynomial σ R} {a : ℝ}
    (hP : WeightedOrderGE w P a) {S : Type*} [SMulZeroClass S R] (c : S) :
    WeightedOrderGE w (c • P) a :=
  fun I hI => hP I (support_smul hI)

/-- A finite sum of polynomials of weighted order at least `a` has weighted order at least
`a`. -/
theorem WeightedOrderGE.sum {w : σ → ℝ} {ι : Type*} (s : Finset ι) {P : ι → MvPolynomial σ R}
    {a : ℝ} (hP : ∀ i ∈ s, WeightedOrderGE w (P i) a) : WeightedOrderGE w (∑ i ∈ s, P i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WeightedOrderGE.zero w a
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hP i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hP j (Finset.mem_insert_of_mem hj))

/-- Weighted orders add up under products. -/
theorem WeightedOrderGE.mul {w : σ → ℝ} {P Q : MvPolynomial σ R} {a b : ℝ}
    (hP : WeightedOrderGE w P a) (hQ : WeightedOrderGE w Q b) :
    WeightedOrderGE w (P * Q) (a + b) := by
  classical
  intro I hI
  obtain ⟨I₁, h₁, I₂, h₂, rfl⟩ := Finset.mem_add.1 (support_mul P Q hI)
  rw [map_add]
  exact add_le_add (hP I₁ h₁) (hQ I₂ h₂)

/-- Weighted orders add up under finite products. -/
theorem WeightedOrderGE.prod {w : σ → ℝ} {ι : Type*} (s : Finset ι) {P : ι → MvPolynomial σ R}
    {c : ι → ℝ} (hP : ∀ i ∈ s, WeightedOrderGE w (P i) (c i)) :
    WeightedOrderGE w (∏ i ∈ s, P i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WeightedOrderGE.one w
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (hP i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hP j (Finset.mem_insert_of_mem hj))

/-- The determinant of a matrix whose `j`-th column consists of polynomials of weighted order
at least `c j` has weighted order at least `∑ j, c j`. -/
theorem WeightedOrderGE.det {w : σ → ℝ} {k : ℕ} {M : Matrix (Fin k) (Fin k) (MvPolynomial σ R)}
    {c : Fin k → ℝ} (h : ∀ i j, WeightedOrderGE w (M i j) (c j)) :
    WeightedOrderGE w M.det (∑ j, c j) := by
  rw [Matrix.det_apply]
  exact WeightedOrderGE.sum _ fun τ _ =>
    (WeightedOrderGE.prod Finset.univ fun j _ => h (τ j) j).smul _

end MvPolynomial
