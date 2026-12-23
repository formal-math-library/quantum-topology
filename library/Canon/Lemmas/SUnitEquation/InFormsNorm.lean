import Canon.Lemmas.SUnitEquation.Auxiliary
import Canon.Lemmas.SUnitEquation.WeightedNorm

/-!
# The coefficients of a polynomial in the coordinates of a system of forms

For an absolute value `av` on a field of characteristic zero that is at most the usual absolute
value on the integers, the sum of the values of `av` at the coefficients of
`SUnitEquation.inForms M P`, for a multihomogeneous polynomial `P` with integer coefficients, is
bounded in terms of the multidegree, the size of the coefficients of `P` and the values of `av`
at the entries of the inverse of `M`. The sum of the values at the coefficients is a ring
seminorm on the polynomials (`MvPolynomial.weightedNorm` with the weights `1`), and `inForms M P`
is a substitution, so the bound follows from `MvPolynomial.apply_aeval_le` and the count
`SUnitEquation.card_multiExponents_le` of the monomials of a given multidegree.

* `SUnitEquation.ratSeminorm av`: the ring seminorm `q ↦ av q` on the rational numbers.
* `SUnitEquation.sum_absoluteValue_coeff_inForms_le`: the bound.
-/

open MvPolynomial

namespace SUnitEquation

/-- The ring seminorm on the rational numbers given by an absolute value on a field of
characteristic zero. -/
noncomputable def ratSeminorm {K : Type*} [Field K] [CharZero K] (av : AbsoluteValue K ℝ) :
    RingSeminorm ℚ where
  toFun q := av (q : K)
  map_zero' := by rw [Rat.cast_zero, map_zero]
  add_le' a b := by rw [Rat.cast_add]; exact av.add_le _ _
  neg' a := by rw [Rat.cast_neg, av.map_neg]
  mul_le' a b := by rw [Rat.cast_mul, map_mul]

/-- The seminorm of a rational number is the absolute value of its image in the field. -/
@[simp]
theorem ratSeminorm_apply {K : Type*} [Field K] [CharZero K] (av : AbsoluteValue K ℝ) (q : ℚ) :
    ratSeminorm av q = av (q : K) :=
  rfl

/-- The number of exponents of a multidegree `d` with positive entries is at most
`(2 ^ (n + 1)) ^ ∑ h, d h`, for blocks of `n` variables. -/
theorem card_multiExponents_le_pow {m : ℕ} {ι : Type*} [Fintype ι] {d : Fin m → ℕ}
    (hd : ∀ h, 0 < d h) :
    (multiExponents (ι := ι) d).card ≤ (2 ^ (Fintype.card ι + 1)) ^ ∑ h, d h := by
  refine (card_multiExponents_le d).trans ?_
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  have := hd h
  nlinarith [Nat.zero_le (Fintype.card ι), Nat.mul_le_mul_left (Fintype.card ι) this]

/-- (C1) The sum of the absolute values of the coefficients of `inForms M P`, for an absolute
value on a field of characteristic zero that is at most the usual one on the integers. -/
theorem sum_absoluteValue_coeff_inForms_le {K : Type*} [Field K] [CharZero K]
    (av : AbsoluteValue K ℝ) (hav : ∀ k : ℤ, av (k : K) ≤ |(k : ℝ)|) {m : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) {d : Fin m → ℕ} (hd : ∀ h, 0 < d h)
    {P : MvPolynomial (Fin m × ι) ℤ} (hP : IsMultiHomogeneous P d) {C : ℝ} (hC : 1 ≤ C)
    (hPC : ∀ γ, |((P.coeff γ : ℤ) : ℝ)| ≤ C ^ ∑ h, d h) :
    ∑ J ∈ (inForms M P).support, av (((inForms M P).coeff J : ℚ) : K) ≤
      (2 ^ (Fintype.card ι + 1) * C *
        (1 + ∑ i, ∑ j, av (((M.map (Int.cast : ℤ → ℚ))⁻¹ i j : ℚ) : K))) ^ ∑ h, d h := by
  set A : Matrix ι ι ℚ := (M.map (Int.cast : ℤ → ℚ))⁻¹ with hA
  set T : ℝ := 1 + ∑ i, ∑ j, av ((A i j : ℚ) : K) with hT
  set D : ℕ := ∑ h, d h with hD
  set μ : RingSeminorm (MvPolynomial (Fin m × ι) ℚ) :=
    weightedNorm (ratSeminorm av) (fun _ : Fin m × ι => (1 : ℝ)) (fun _ => zero_le_one) with hμ
  have hν1 : ratSeminorm av 1 = 1 := by rw [ratSeminorm_apply, Rat.cast_one, map_one]
  have hμ1 : μ 1 ≤ 1 := by rw [hμ, weightedNorm_one, hν1]
  have hS0 : 0 ≤ ∑ i, ∑ j, av ((A i j : ℚ) : K) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => av.nonneg _
  have hT1 : 1 ≤ T := by rw [hT]; linarith
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  -- the value of the seminorm at a substituted form
  have hΛ : ∀ p : Fin m × ι,
      μ (∑ i, MvPolynomial.C (A p.2 i) * X (p.1, i)) ≤ T := by
    intro p
    refine (μ.map_sum_le _ _).trans ?_
    have h1 : ∀ i, μ (MvPolynomial.C (A p.2 i) * X (p.1, i)) ≤ av ((A p.2 i : ℚ) : K) := by
      intro i
      refine (map_mul_le_mul μ _ _).trans ?_
      rw [hμ, weightedNorm_C, weightedNorm_X, hν1, mul_one, mul_one, ratSeminorm_apply]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    have h2 : ∑ i, av ((A p.2 i : ℚ) : K) ≤ ∑ i, ∑ j, av ((A i j : ℚ) : K) :=
      Finset.single_le_sum (f := fun i => ∑ j, av ((A i j : ℚ) : K))
        (fun i _ => Finset.sum_nonneg fun j _ => av.nonneg _) (Finset.mem_univ p.2)
    rw [hT]
    linarith
  -- the sum is the value of the seminorm
  have h0 : ∑ J ∈ (inForms M P).support, av (((inForms M P).coeff J : ℚ) : K) =
      μ (inForms M P) :=
    (weightedNorm_one_weights (ratSeminorm av) (inForms M P)).symm
  rw [h0]
  have hterm : ∀ J ∈ P.support,
      μ (algebraMap ℤ (MvPolynomial (Fin m × ι) ℚ) (P.coeff J)) *
          (J.prod fun p k => μ (∑ i, MvPolynomial.C (A p.2 i) * X (p.1, i)) ^ k) ≤
        C ^ D * T ^ D := by
    intro J hJ
    have h1 : μ (algebraMap ℤ (MvPolynomial (Fin m × ι) ℚ) (P.coeff J)) ≤ C ^ D := by
      rw [MvPolynomial.algebraMap_apply, hμ, weightedNorm_C, ratSeminorm_apply, eq_intCast,
        Rat.cast_intCast]
      exact (hav _).trans (hPC J)
    have h2 : (J.prod fun p k => μ (∑ i, MvPolynomial.C (A p.2 i) * X (p.1, i)) ^ k) ≤
        T ^ D := by
      have h3 : (J.prod fun p k => μ (∑ i, MvPolynomial.C (A p.2 i) * X (p.1, i)) ^ k) ≤
          J.prod fun _ k => T ^ k :=
        Finset.prod_le_prod (fun p _ => pow_nonneg (apply_nonneg μ _) _)
          fun p _ => pow_le_pow_left₀ (apply_nonneg μ _) (hΛ p) _
      refine h3.trans (le_of_eq ?_)
      rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
      exact congrArg _ (sum_eq_of_forall_sum_eq (hP J hJ))
    exact mul_le_mul h1 h2 (Finset.prod_nonneg fun p _ => pow_nonneg (apply_nonneg μ _) _)
      (pow_nonneg hC0 _)
  have hcard : (P.support.card : ℝ) ≤ (2 ^ (Fintype.card ι + 1)) ^ D := by
    have h1 : P.support.card ≤ (2 ^ (Fintype.card ι + 1)) ^ D :=
      (Finset.card_le_card (isMultiHomogeneous_iff_support_subset.1 hP)).trans
        (card_multiExponents_le_pow hd)
    exact_mod_cast h1
  calc μ (inForms M P)
      ≤ ∑ J ∈ P.support, μ (algebraMap ℤ (MvPolynomial (Fin m × ι) ℚ) (P.coeff J)) *
          (J.prod fun p k => μ (∑ i, MvPolynomial.C (A p.2 i) * X (p.1, i)) ^ k) :=
        apply_aeval_le μ hμ1 _ P
    _ ≤ ∑ _J ∈ P.support, C ^ D * T ^ D := Finset.sum_le_sum hterm
    _ = P.support.card * (C ^ D * T ^ D) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ (Fintype.card ι + 1)) ^ D * (C ^ D * T ^ D) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (pow_nonneg hC0 _) (pow_nonneg hT0 _))
    _ = (2 ^ (Fintype.card ι + 1) * C * T) ^ D := by rw [mul_pow, mul_pow, mul_assoc]

end SUnitEquation
