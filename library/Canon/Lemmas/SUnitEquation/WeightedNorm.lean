import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Weighted `ℓ¹`-seminorms of polynomials in several variables

For a ring seminorm `ν` on the coefficients and non-negative weights `w i` of the variables, the
sum over the monomials `X ^ γ` of a polynomial of `ν (coefficient) * ∏ i, w i ^ γ i` is a ring
seminorm on the polynomials. It bounds every coefficient, and it bounds the value of a
substitution by the values at the substituted elements; this gives estimates of the coefficients
of a polynomial after a linear change of variables with no combinatorics.

* `MvPolynomial.weightedNorm ν w hw`: the weighted `ℓ¹`-seminorm.
* `MvPolynomial.coeff_mul_le_weightedNorm`: it bounds every coefficient.
* `MvPolynomial.apply_aeval_le`: the value of a ring seminorm at a substitution.
-/

open Finset

namespace MvPolynomial

variable {σ A : Type*} [CommRing A]

/-- The weight of the monomial `X ^ γ`: the product of the `w i ^ γ i`. -/
noncomputable def monomialWeight (w : σ → ℝ) (γ : σ →₀ ℕ) : ℝ :=
  γ.prod fun i k => w i ^ k

/-- The weight of a monomial is nonnegative when the weights of the variables are. -/
theorem monomialWeight_nonneg {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) (γ : σ →₀ ℕ) :
    0 ≤ monomialWeight w γ :=
  Finset.prod_nonneg fun i _ => pow_nonneg (hw i) _

/-- The weight of the monomial `1` is `1`. -/
@[simp]
theorem monomialWeight_zero (w : σ → ℝ) : monomialWeight w 0 = 1 :=
  Finsupp.prod_zero_index

/-- The weight of a product of two monomials is the product of their weights. -/
theorem monomialWeight_add (w : σ → ℝ) (α β : σ →₀ ℕ) :
    monomialWeight w (α + β) = monomialWeight w α * monomialWeight w β :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

/-- The weight of the monomial `X i ^ k` is `w i ^ k`. -/
theorem monomialWeight_single (w : σ → ℝ) (i : σ) (k : ℕ) :
    monomialWeight w (Finsupp.single i k) = w i ^ k :=
  Finsupp.prod_single_index (pow_zero _)

/-- For finitely many variables the weight of the monomial `X ^ γ` is the product over all the
variables of the `w i ^ γ i`. -/
theorem monomialWeight_eq_prod [Fintype σ] (w : σ → ℝ) (γ : σ →₀ ℕ) :
    monomialWeight w γ = ∏ i, w i ^ γ i :=
  Finsupp.prod_fintype _ _ fun _ => pow_zero _

/-- The sum defining the weighted seminorm may be taken over any finite set of exponents that
contains the support. -/
theorem sum_support_eq_sum (ν : RingSeminorm A) (w : σ → ℝ) (F : MvPolynomial σ A)
    {U : Finset (σ →₀ ℕ)} (hU : F.support ⊆ U) :
    ∑ γ ∈ F.support, ν (F.coeff γ) * monomialWeight w γ =
      ∑ γ ∈ U, ν (F.coeff γ) * monomialWeight w γ :=
  Finset.sum_subset hU fun γ _ hγ => by
    rw [notMem_support_iff.1 hγ, map_zero, zero_mul]

/-- The weighted sum of a sum of two polynomials is at most the sum of their weighted sums. -/
private theorem wsum_add_le (ν : RingSeminorm A) {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (F G : MvPolynomial σ A) :
    ∑ γ ∈ (F + G).support, ν ((F + G).coeff γ) * monomialWeight w γ ≤
      ∑ γ ∈ F.support, ν (F.coeff γ) * monomialWeight w γ +
        ∑ γ ∈ G.support, ν (G.coeff γ) * monomialWeight w γ := by
  classical
  rw [sum_support_eq_sum ν w (F + G) MvPolynomial.support_add,
    sum_support_eq_sum ν w F (Finset.subset_union_left (s₂ := G.support)),
    sum_support_eq_sum ν w G (Finset.subset_union_right (s₁ := F.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun γ _ => ?_
  rw [coeff_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (map_add_le_add ν _ _) (monomialWeight_nonneg hw γ)

/-- The weighted sum of the monomial `a X ^ γ` is `ν a` times the weight of `X ^ γ`. -/
private theorem wsum_monomial (ν : RingSeminorm A) (w : σ → ℝ) (γ : σ →₀ ℕ) (a : A) :
    ∑ α ∈ (monomial γ a).support, ν ((monomial γ a).coeff α) * monomialWeight w α =
      ν a * monomialWeight w γ := by
  classical
  rw [sum_support_eq_sum ν w (monomial γ a) (support_monomial_subset (s := γ)),
    Finset.sum_singleton, coeff_monomial, if_pos rfl]

/-- The weighted sum of a finite sum of polynomials is at most the sum of their weighted sums. -/
private theorem wsum_sum_le (ν : RingSeminorm A) {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) {κ : Type*}
    (s : Finset κ) (F : κ → MvPolynomial σ A) :
    ∑ γ ∈ (∑ k ∈ s, F k).support, ν ((∑ k ∈ s, F k).coeff γ) * monomialWeight w γ ≤
      ∑ k ∈ s, ∑ γ ∈ (F k).support, ν ((F k).coeff γ) * monomialWeight w γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (wsum_add_le ν hw _ _).trans (add_le_add le_rfl ih)

/-- The weighted `ℓ¹`-seminorm of polynomials in several variables, for a ring seminorm `ν` on
the coefficients and non-negative weights `w` of the variables: the sum over the monomials
`X ^ γ` of `ν (coefficient) * ∏ i, w i ^ γ i`. -/
noncomputable def weightedNorm (ν : RingSeminorm A) (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    RingSeminorm (MvPolynomial σ A) where
  toFun F := ∑ γ ∈ F.support, ν (F.coeff γ) * monomialWeight w γ
  map_zero' := by simp
  add_le' F G := wsum_add_le ν hw F G
  neg' F := by simp only [support_neg, coeff_neg, map_neg_eq_map]
  mul_le' F G := by
    classical
    have h1 : F * G = ∑ α ∈ F.support, ∑ β ∈ G.support,
        monomial (α + β) (F.coeff α * G.coeff β) := by
      rw [MvPolynomial.mul_def]
      rfl
    calc ∑ γ ∈ (F * G).support, ν ((F * G).coeff γ) * monomialWeight w γ
        ≤ ∑ α ∈ F.support, ∑ γ ∈ (∑ β ∈ G.support,
            monomial (α + β) (F.coeff α * G.coeff β)).support,
            ν ((∑ β ∈ G.support, monomial (α + β) (F.coeff α * G.coeff β)).coeff γ) *
              monomialWeight w γ := by
          rw [h1]
          exact wsum_sum_le ν hw _ _
      _ ≤ ∑ α ∈ F.support, ∑ β ∈ G.support,
            ν (F.coeff α * G.coeff β) * monomialWeight w (α + β) :=
          Finset.sum_le_sum fun α _ => (wsum_sum_le ν hw _ _).trans
            (Finset.sum_le_sum fun β _ => (wsum_monomial ν w _ _).le)
      _ ≤ ∑ α ∈ F.support, ∑ β ∈ G.support,
            (ν (F.coeff α) * monomialWeight w α) * (ν (G.coeff β) * monomialWeight w β) := by
          refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
          rw [monomialWeight_add, mul_mul_mul_comm]
          exact mul_le_mul_of_nonneg_right (map_mul_le_mul ν _ _)
            (mul_nonneg (monomialWeight_nonneg hw α) (monomialWeight_nonneg hw β))
      _ = (∑ α ∈ F.support, ν (F.coeff α) * monomialWeight w α) *
            ∑ β ∈ G.support, ν (G.coeff β) * monomialWeight w β := by
          rw [Finset.sum_mul_sum]

variable (ν : RingSeminorm A) {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i)

/-- The weighted seminorm of a polynomial is the sum over its monomials `X ^ γ` of the value of `ν`
at the coefficient times the weight of `X ^ γ`. -/
theorem weightedNorm_apply (F : MvPolynomial σ A) :
    weightedNorm ν w hw F = ∑ γ ∈ F.support, ν (F.coeff γ) * monomialWeight w γ :=
  rfl

/-- The weighted seminorm of the monomial `a X ^ γ` is `ν a` times the weight of `X ^ γ`. -/
theorem weightedNorm_monomial (γ : σ →₀ ℕ) (a : A) :
    weightedNorm ν w hw (monomial γ a) = ν a * monomialWeight w γ :=
  wsum_monomial ν w γ a

/-- The weighted seminorm of a constant polynomial `a` is `ν a`. -/
theorem weightedNorm_C (a : A) : weightedNorm ν w hw (C a) = ν a := by
  rw [← monomial_zero', weightedNorm_monomial, monomialWeight_zero, mul_one]

/-- The weighted seminorm of the polynomial `1` is `ν 1`. -/
theorem weightedNorm_one : weightedNorm ν w hw 1 = ν 1 := by
  rw [← C_1, weightedNorm_C]

/-- The weighted seminorm of the variable `X i` is `ν 1 * w i`. -/
theorem weightedNorm_X (i : σ) : weightedNorm ν w hw (X i) = ν 1 * w i := by
  rw [X, weightedNorm_monomial, monomialWeight_single, pow_one]

/-- The weighted seminorm bounds every coefficient. -/
theorem coeff_mul_le_weightedNorm (F : MvPolynomial σ A) (γ : σ →₀ ℕ) :
    ν (F.coeff γ) * monomialWeight w γ ≤ weightedNorm ν w hw F := by
  classical
  by_cases hγ : γ ∈ F.support
  · rw [weightedNorm_apply]
    exact Finset.single_le_sum (f := fun γ => ν (F.coeff γ) * monomialWeight w γ)
      (fun α _ => mul_nonneg (apply_nonneg ν _) (monomialWeight_nonneg hw α)) hγ
  · rw [notMem_support_iff.1 hγ, map_zero, zero_mul]
    exact apply_nonneg _ _

/-- The sum of the values of `ν` at the coefficients is the weighted seminorm for the weights
`1`. -/
theorem weightedNorm_one_weights (F : MvPolynomial σ A) :
    weightedNorm ν (fun _ : σ => (1 : ℝ)) (fun _ => zero_le_one) F =
      ∑ γ ∈ F.support, ν (F.coeff γ) := by
  rw [weightedNorm_apply]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have h : monomialWeight (fun _ : σ => (1 : ℝ)) γ = 1 :=
    Finset.prod_eq_one fun i _ => one_pow _
  rw [h, mul_one]

end MvPolynomial

namespace RingSeminorm

variable {B : Type*} [CommRing B] (μ : RingSeminorm B)

/-- A ring seminorm with `μ 1 ≤ 1` is submultiplicative on finite products. -/
theorem map_prod_le (h1 : μ 1 ≤ 1) {κ : Type*} (s : Finset κ) (f : κ → B) :
    μ (∏ k ∈ s, f k) ≤ ∏ k ∈ s, μ (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk]
    exact (map_mul_le_mul μ _ _).trans (mul_le_mul_of_nonneg_left ih (apply_nonneg μ _))

/-- A ring seminorm is subadditive on finite sums. -/
theorem map_sum_le {κ : Type*} (s : Finset κ) (f : κ → B) :
    μ (∑ k ∈ s, f k) ≤ ∑ k ∈ s, μ (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (map_add_le_add μ _ _).trans (add_le_add le_rfl ih)

end RingSeminorm

namespace MvPolynomial

variable {τ R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- The value of a ring seminorm `μ` with `μ 1 ≤ 1` at a substitution `F (Λ)` is at most the sum
over the monomials `X ^ J` of `F` of `μ (coefficient) * ∏ p, μ (Λ p) ^ J p`. -/
theorem apply_aeval_le (μ : RingSeminorm B) (h1 : μ 1 ≤ 1) (Λ : τ → B) (F : MvPolynomial τ R) :
    μ (aeval Λ F) ≤
      ∑ J ∈ F.support, μ (algebraMap R B (F.coeff J)) * J.prod fun p k => μ (Λ p) ^ k := by
  rw [aeval_def, eval₂_eq]
  refine (μ.map_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  refine (map_mul_le_mul μ _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (apply_nonneg μ _))
  exact (μ.map_prod_le h1 _ _).trans
    (Finset.prod_le_prod (fun p _ => apply_nonneg μ _) fun p _ => map_pow_le_pow' h1 _ _)

end MvPolynomial
