/-
The formal Gaussian expectation of a polynomial.
-/
import Canon.Lemmas.WRT.GaussianShift.Cartan
import Canon.Lemmas.WRT.GaussianShift.Stein

/-!
# The Gaussian expectation of a polynomial

The moments of the monomials extend to a linear form on polynomials with Stein's recursion.  The
pullbacks to orthogonal coordinates of polynomials in the weights of different colours are
independent, and each has the recursion of the form `w (δ - 1 / n)`, which fixes a linear form up
to its value at one; in particular it is invariant under permutations of the weight.

## Main definitions and results

* `FormalGauss.expectation`
* `FormalGauss.expectation_X_mul`: Stein's recursion.
* `FormalGauss.IsWeightGaussian`
* `FormalGauss.IsWeightGaussian.apply_eq_mul`, `FormalGauss.IsWeightGaussian.rename_perm`
* `FormalGauss.expectation_prod_cartanPullback`
-/

noncomputable section

open Finset MvPolynomial

namespace FormalGauss

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K]

/-- The moment of a polynomial, the variances being `c`. -/
def expectation (c : σ → K) : MvPolynomial σ K →ₗ[K] K :=
  (basisMonomials σ K).constr K (pairing c)

/-- The expectation of a monomial. -/
theorem expectation_monomial (c : σ → K) (e : σ →₀ ℕ) (r : K) :
    expectation c (monomial e r) = r * pairing c e := by
  have h : monomial e r = r • basisMonomials σ K e := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [expectation, h, map_smul, Module.Basis.constr_basis, smul_eq_mul]

/-- The expectation as a sum over the monomials. -/
theorem expectation_eq_sum (c : σ → K) (p : MvPolynomial σ K) :
    expectation c p = ∑ e ∈ p.support, pairing c e * p.coeff e := by
  conv_lhs => rw [p.as_sum, map_sum]
  exact sum_congr rfl fun e _ => by rw [expectation_monomial, mul_comm]

/-- The expectation of one. -/
theorem expectation_one (c : σ → K) : expectation c 1 = 1 := by
  rw [← C_1, ← monomial_zero', expectation_monomial, one_mul]
  simp [pairing]

/-- **Stein's recursion.** -/
theorem expectation_X_mul [CharZero K] (c : σ → K) (i : σ) (p : MvPolynomial σ K) :
    expectation c (X i * p) = c i * expectation c (pderiv i p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]
  | monomial e r =>
    rw [X, monomial_mul, one_mul, pderiv_monomial, expectation_monomial, expectation_monomial]
    rcases Nat.eq_zero_or_pos (e i) with h | h
    · rw [pairing_eq_zero (i := i) (by simp [h]), h]
      simp
    · obtain ⟨d, rfl⟩ : ∃ d, e = d + Finsupp.single i 1 :=
        ⟨e - Finsupp.single i 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h)).symm⟩
      rw [add_tsub_cancel_right, add_comm, add_assoc, ← Finsupp.single_add, pairing_add_two]
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
      ring

variable {n : ℕ}

/-- A linear form on the polynomials in a weight with the recursion of `w (δ - 1 / n)`. -/
def IsWeightGaussian (w : K) (M : MvPolynomial (Fin n) K →ₗ[K] K) : Prop :=
  ∀ i P, M (X i * P) =
    w * ∑ k, ((if i = k then 1 else 0) - (n : K)⁻¹) * M (pderiv k P)

/-- **The recursion fixes the form up to its value at one.** -/
theorem IsWeightGaussian.apply_eq_mul {w : K} {M M' : MvPolynomial (Fin n) K →ₗ[K] K}
    (h : IsWeightGaussian w M) (h' : IsWeightGaussian w M') (h1 : M' 1 = 1)
    (P : MvPolynomial (Fin n) K) : M P = M 1 * M' P := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add]
  | monomial e r =>
    induction hk : e.degree using Nat.strong_induction_on generalizing e r with
    | _ k ih =>
      by_cases he : e = 0
      · subst he
        rw [show monomial 0 r = r • (1 : MvPolynomial (Fin n) K) by
          rw [monomial_zero', smul_eq_C_mul, mul_one], map_smul, map_smul, h1, smul_eq_mul,
          smul_eq_mul, mul_one, mul_comm]
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 he
      obtain ⟨d, rfl⟩ : ∃ d, e = Finsupp.single i 1 + d := ⟨e - Finsupp.single i 1,
        (add_tsub_cancel_of_le (Finsupp.single_le_iff.2
          (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)))).symm⟩
      have hX : monomial (Finsupp.single i 1 + d) r = X i * monomial d r := by
        rw [X, monomial_mul, one_mul]
      rw [hX, h, h', mul_left_comm, mul_sum univ _ (M 1)]
      congr 1
      refine sum_congr rfl fun l _ => ?_
      have hlt : (d - Finsupp.single l 1).degree < k := by
        have h1 := Finsupp.degree_mono (tsub_le_self : d - Finsupp.single l 1 ≤ d)
        rw [map_add, Finsupp.degree_single] at hk
        omega
      rw [pderiv_monomial, ih _ hlt _ _ rfl, mul_left_comm]

/-- **The form is invariant under permutations of the weight.** -/
theorem IsWeightGaussian.rename_perm {w : K} {M : MvPolynomial (Fin n) K →ₗ[K] K}
    (h : IsWeightGaussian w M) (h1 : M 1 = 1) (τ : Equiv.Perm (Fin n))
    (P : MvPolynomial (Fin n) K) : M (rename τ P) = M P := by
  have h' : IsWeightGaussian w (M ∘ₗ (rename (R := K) τ).toLinearMap) := fun i P => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, rename_X]
    rw [h, ← Equiv.sum_comp τ]
    refine congrArg (w * ·) (sum_congr rfl fun k _ => ?_)
    simp only [pderiv_rename_apply, EmbeddingLike.apply_eq_iff_eq]
  have h2 := h'.apply_eq_mul h h1 P
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, h1, one_mul] at h2
  exact h2

variable [CharZero K] {S : Type*} [Fintype S] [DecidableEq S]

/-- The expectation against a factor free of the coordinates of a colour has the recursion in the
weight of that colour. -/
theorem isWeightGaussian_expectation_mul (w : S → K) (x : S) {R : MvPolynomial (S × Fin (n - 1)) K}
    (hR : ∀ j, pderiv (x, j) R = 0) :
    IsWeightGaussian (w x)
      (expectation (fun p : S × Fin (n - 1) =>
          w p.1 / ((((p.2 : ℕ) + 1) * ((p.2 : ℕ) + 2) : ℕ) : K)) ∘ₗ
        LinearMap.mulRight K R ∘ₗ (cartanPullback x).toLinearMap) := fun i P => by
  set c : S × Fin (n - 1) → K := fun p =>
    w p.1 / ((((p.2 : ℕ) + 1) * ((p.2 : ℕ) + 2) : ℕ) : K)
  have hd : ∀ j, pderiv (x, j) (cartanPullback x P) =
      ∑ k, C (cartanVector K k j) * cartanPullback x (pderiv k P) := fun j => by
    rw [cartanPullback, pderiv_linearSubstitution, map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, MvPolynomial.algHom_C, if_pos rfl, MvPolynomial.algebraMap_eq]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, map_mul]
  have hX : cartanPullback x (X i : MvPolynomial (Fin n) K) =
      ∑ j : Fin (n - 1), C (cartanVector K i j) * X (x, j) := by
    rw [cartanPullback, linearSubstitution, aeval_X, Fintype.sum_prod_type,
      sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
    simp
  rw [hX, sum_mul, sum_mul, map_sum, mul_sum]
  calc _ = ∑ j, ∑ k, w x * (cartanDual K i j * cartanVector K k j) *
        expectation c (cartanPullback x (pderiv k P) * R) := by
        refine sum_congr rfl fun j _ => ?_
        rw [mul_assoc, mul_assoc, ← smul_eq_C_mul, map_smul, expectation_X_mul, pderiv_mul, hR,
          mul_zero, add_zero, hd, sum_mul, map_sum, mul_sum, smul_eq_mul, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_assoc (C _), ← smul_eq_C_mul, map_smul, smul_eq_mul]
        simp only [c, cartanDual]
        ring
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [← sum_mul, ← mul_sum, sum_cartanDual_mul, mul_assoc]

/-- The expectation in the weight of one colour has the recursion. -/
theorem isWeightGaussian_expectation (w : S → K) (x : S) :
    IsWeightGaussian (w x)
      (expectation (fun p : S × Fin (n - 1) =>
          w p.1 / ((((p.2 : ℕ) + 1) * ((p.2 : ℕ) + 2) : ℕ) : K)) ∘ₗ
        (cartanPullback x).toLinearMap) := by
  simpa using isWeightGaussian_expectation_mul w x (R := 1) (n := n) fun j => pderiv_one

/-- **The colours are independent.** -/
theorem expectation_prod_cartanPullback (w : S → K) (P : S → MvPolynomial (Fin n) K) :
    expectation (fun p : S × Fin (n - 1) =>
          w p.1 / ((((p.2 : ℕ) + 1) * ((p.2 : ℕ) + 2) : ℕ) : K))
        (∏ x, cartanPullback x (P x)) =
      ∏ x, expectation (fun p : S × Fin (n - 1) =>
          w p.1 / ((((p.2 : ℕ) + 1) * ((p.2 : ℕ) + 2) : ℕ) : K)) (cartanPullback x (P x)) := by
  suffices h : ∀ s : Finset S, expectation (fun p : S × Fin (n - 1) =>
        w p.1 / ((((p.2 : ℕ) + 1) * ((p.2 : ℕ) + 2) : ℕ) : K)) (∏ x ∈ s, cartanPullback x (P x)) =
      ∏ x ∈ s, expectation (fun p : S × Fin (n - 1) =>
        w p.1 / ((((p.2 : ℕ) + 1) * ((p.2 : ℕ) + 2) : ℕ) : K)) (cartanPullback x (P x)) from h univ
  intro s
  induction s using Finset.induction with
  | empty => simp [expectation_one]
  | insert a s ha ih =>
    have hR : ∀ j, pderiv (a, j) (∏ x ∈ s, cartanPullback x (P x)) = 0 := fun j => by
      refine prod_induction _ (fun r : MvPolynomial (S × Fin (n - 1)) K => pderiv (a, j) r = 0)
        (fun r r' hr hr' => by rw [pderiv_mul, hr, hr']; simp) pderiv_one fun y hy => ?_
      rw [cartanPullback, pderiv_linearSubstitution]
      have hne : a ≠ y := fun h => ha (h ▸ hy)
      simp [hne]
    have h := (isWeightGaussian_expectation_mul w a hR).apply_eq_mul
      (isWeightGaussian_expectation w a) (by simp [expectation_one]) (P a)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, map_one,
      one_mul] at h
    rw [prod_insert ha, prod_insert ha, h, ih, mul_comm]

end FormalGauss

end
