import Canon.Lemmas.SUnitEquation.InFormsNorm
import Canon.Lemmas.SUnitEquation.TaylorCoeff

/-!
# The coefficients of a Hasse derivative along a product of hyperplanes

Let `P` be a multihomogeneous polynomial with integer coefficients in the blocks of variables
`X (h, j)`, and let `y h a` be vectors, `r` for each block. The polynomial
`P' (∑ a, z (h, a) • y h a)` in the variables `z (h, a)`, for a Hasse derivative `P'` of `P`,
is the coefficient of `T ^ I` of `G (z, T) = P (∑ a, z (h, a) • y h a + T)` (Taylor's formula),
and `G` is `inForms M P` at the values of the rows of an invertible integer matrix `M`. A
weighted `ℓ¹`-seminorm of `G` then bounds the coefficients of `P' (∑ a, z (h, a) • y h a)`, at
any absolute value, through the absolute values of the rows of `M` at the vectors `y h a` and
the monomials of `inForms M P`.

* `SUnitEquation.genericSpanPoint y`: the point `∑ a, z (h, a) • y h a` with polynomial
  coordinates.
* `SUnitEquation.absoluteValue_coeff_aeval_hasseDeriv_le`: the bound of the coefficients.
-/

open Finset

namespace SUnitEquation

/-- A real absolute value on a field, as a ring seminorm. -/
def absSeminorm {K : Type*} [Field K] (av : AbsoluteValue K ℝ) : RingSeminorm K where
  toFun := av
  map_zero' := map_zero av
  add_le' := av.add_le
  neg' := av.map_neg
  mul_le' x y := (av.map_mul x y).le

/-- The seminorm of an absolute value has the values of the absolute value. -/
@[simp]
theorem absSeminorm_apply {K : Type*} [Field K] (av : AbsoluteValue K ℝ) (x : K) :
    absSeminorm av x = av x :=
  rfl

variable {K : Type*} [Field K] {m r : ℕ} {ι : Type*} [Fintype ι]

/-- The generic point of the product of the spans of the vectors `y h a`: the coordinate
`(h, j)` is the linear form `∑ a, z (h, a) * y h a j` in the variables `z (h, a)`. -/
noncomputable def genericSpanPoint (y : Fin m → Fin r → ι → K) (p : Fin m × ι) :
    MvPolynomial (Fin m × Fin r) K :=
  ∑ a, MvPolynomial.X (p.1, a) * MvPolynomial.C (y p.1 a p.2)

variable [CharZero K] [DecidableEq ι]

open MvPolynomial in
/-- **The coefficients of a Hasse derivative along a product of hyperplanes**, at one absolute
value `av` that is at most the usual one on the integers. Let `P` be multihomogeneous of
multidegree `d` with integer coefficients at most `B₀ ^ ∑ h, d h`, let `M` be an invertible
integer matrix whose rows have absolute values at most `q h i` at the vectors `y h a`, let
`0 < t h ≤ q h i`, and let `E` bound the products `∏ h, ∏ i, q h i ^ J (h, i)` over the
monomials `X ^ J` of `inForms M P`. Then every coefficient of the Hasse derivative of order `I`
of `P` at the generic point of the spans of the `y h a`, times `∏ h, t h ^ ∑ j, I (h, j)`, has
absolute value at most `c ^ ∑ h, d h * E`, for a constant `c` that depends on `M`, `av`, `B₀`
and the numbers of the variables only. -/
theorem absoluteValue_coeff_aeval_hasseDeriv_le (av : AbsoluteValue K ℝ)
    (hav : ∀ k : ℤ, av (k : K) ≤ |(k : ℝ)|) (M : Matrix ι ι ℤ) (hM : M.det ≠ 0)
    {d : Fin m → ℕ} (hd : ∀ h, 0 < d h) {P : MvPolynomial (Fin m × ι) ℤ}
    (hP : IsMultiHomogeneous P d) {B₀ : ℝ} (hB₀ : 1 ≤ B₀)
    (hPB : ∀ γ, |((P.coeff γ : ℤ) : ℝ)| ≤ B₀ ^ ∑ h, d h)
    (y : Fin m → Fin r → ι → K) {q : Fin m → ι → ℝ} {t : Fin m → ℝ} (ht : ∀ h, 0 < t h)
    (htq : ∀ h i, t h ≤ q h i) (hy : ∀ h a i, av (∑ j, (M i j : K) * y h a j) ≤ q h i)
    {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∀ J ∈ (inForms M P).support, ∏ h, ∏ i, q h i ^ J (h, i) ≤ E)
    (I : Fin m × ι →₀ ℕ) (hI : ∀ h, ∑ j, I (h, j) ≤ d h) (β : Fin m × Fin r →₀ ℕ) :
    av ((aeval (genericSpanPoint y) (hasseDeriv I P)).coeff β) * ∏ h, t h ^ ∑ j, I (h, j) ≤
      ((1 + ∑ i, ∑ j, |(M i j : ℝ)|) * (r + 1) * (2 ^ (Fintype.card ι + 1) * B₀ *
        (1 + ∑ i, ∑ j, av (((M.map (Int.cast : ℤ → ℚ))⁻¹ i j : ℚ) : K)))) ^ (∑ h, d h) * E := by
  classical
  set N := ∑ h, d h with hN
  set A : ℝ := 1 + ∑ i, ∑ j, |(M i j : ℝ)| with hA
  set B' : ℝ := 2 ^ (Fintype.card ι + 1) * B₀ *
    (1 + ∑ i, ∑ j, av (((M.map (Int.cast : ℤ → ℚ))⁻¹ i j : ℚ) : K)) with hB'
  have hA1 : 1 ≤ A :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hq0 : ∀ h i, 0 ≤ q h i := fun h i => (ht h).le.trans (htq h i)
  -- the seminorms
  let μ₁ : RingSeminorm (MvPolynomial (Fin m × Fin r) K) :=
    weightedNorm (absSeminorm av) (fun _ => (1 : ℝ)) fun _ => zero_le_one
  let wT : Fin m × ι → ℝ := fun p => t p.1 / A
  have hwT : ∀ p, 0 ≤ wT p := fun p => div_nonneg (ht p.1).le (zero_le_one.trans hA1)
  let μ₂ : RingSeminorm (MvPolynomial (Fin m × ι) (MvPolynomial (Fin m × Fin r) K)) :=
    weightedNorm μ₁ wT hwT
  have hμ₁1 : μ₁ 1 = 1 := by
    rw [weightedNorm_one]
    exact map_one av
  have hμ₂1 : μ₂ 1 = 1 := by
    rw [weightedNorm_one, hμ₁1]
  have hB'0 : 0 ≤ B' :=
    mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hB₀))
      (add_nonneg zero_le_one
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => apply_nonneg av _))
  -- the polynomial `G (z, T) = P (∑ a, z a • y a + T)`
  set ξ := genericSpanPoint y with hξ
  let u : Fin m × ι → MvPolynomial (Fin m × ι) (MvPolynomial (Fin m × Fin r) K) :=
    fun p => C (ξ p) + X p
  have hG : coeff I (aeval u P) = aeval ξ (hasseDeriv I P) := coeff_aeval_C_add_X ξ P I
  -- the coefficient is bounded by the seminorm
  have h1 : av ((aeval ξ (hasseDeriv I P)).coeff β) * monomialWeight wT I ≤ μ₂ (aeval u P) := by
    have ha := coeff_mul_le_weightedNorm μ₁ hwT (aeval u P) I
    have hb := coeff_mul_le_weightedNorm (absSeminorm av)
      (fun _ : Fin m × Fin r => zero_le_one (α := ℝ)) (coeff I (aeval u P)) β
    have hw1 : monomialWeight (fun _ : Fin m × Fin r => (1 : ℝ)) β = 1 :=
      Finset.prod_eq_one fun i _ => one_pow _
    rw [hw1, mul_one, absSeminorm_apply, hG] at hb
    rw [hG] at ha
    exact (mul_le_mul_of_nonneg_right hb (monomialWeight_nonneg hwT I)).trans ha
  -- the weight of `T ^ I`
  have h2 : monomialWeight wT I * A ^ (∑ h, ∑ j, I (h, j)) = ∏ h, t h ^ ∑ j, I (h, j) := by
    rw [monomialWeight_eq_prod, Fintype.prod_prod_type, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun h _ => ?_
    have hw : ∀ j, wT (h, j) ^ I (h, j) = (t h / A) ^ I (h, j) := fun j => rfl
    rw [Finset.prod_congr rfl fun j _ => hw j, Finset.prod_pow_eq_pow_sum, ← mul_pow,
      div_mul_cancel₀ _ (by positivity : A ≠ 0)]
  have hIN : ∑ h, ∑ j, I (h, j) ≤ N := Finset.sum_le_sum fun h _ => hI h
  -- the linear forms in the coordinates of `M`
  let Λ : Fin m × ι → MvPolynomial (Fin m × ι) (MvPolynomial (Fin m × Fin r) K) :=
    fun p => ∑ j, (M p.2 j : MvPolynomial (Fin m × ι) (MvPolynomial (Fin m × Fin r) K)) *
      u (p.1, j)
  have hGΛ : aeval Λ (inForms M P) = aeval u P := aeval_inForms M hM P u
  have hΛ : ∀ p, μ₂ (Λ p) ≤ (r + 1) * q p.1 p.2 := by
    intro p
    have hsplit : Λ p = C (∑ a, X (p.1, a) * C (∑ j, (M p.2 j : K) * y p.1 a j)) +
        ∑ j, (M p.2 j : MvPolynomial (Fin m × ι) (MvPolynomial (Fin m × Fin r) K)) *
          X (p.1, j) := by
      have hj : ∀ j, (M p.2 j : MvPolynomial (Fin m × ι) (MvPolynomial (Fin m × Fin r) K)) *
          C (ξ (p.1, j)) = C ((M p.2 j : MvPolynomial (Fin m × Fin r) K) * ξ (p.1, j)) :=
        fun j => by rw [map_mul, map_intCast]
      have hsum : ∑ j, (M p.2 j : MvPolynomial (Fin m × Fin r) K) * ξ (p.1, j) =
          ∑ a, X (p.1, a) * C (∑ j, (M p.2 j : K) * y p.1 a j) := by
        simp only [hξ, genericSpanPoint, Finset.mul_sum, map_sum, map_mul, map_intCast]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      show ∑ j, (M p.2 j : MvPolynomial (Fin m × ι) (MvPolynomial (Fin m × Fin r) K)) *
        (C (ξ (p.1, j)) + X (p.1, j)) = _
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => hj j, ← map_sum, hsum]
    rw [hsplit]
    refine (map_add_le_add μ₂ _ _).trans ?_
    have hfirst : μ₂ (C (∑ a, X (p.1, a) * C (∑ j, (M p.2 j : K) * y p.1 a j))) ≤
        r * q p.1 p.2 := by
      rw [weightedNorm_C]
      refine (μ₁.map_sum_le _ _).trans ?_
      calc ∑ a, μ₁ (X (p.1, a) * C (∑ j, (M p.2 j : K) * y p.1 a j))
          ≤ ∑ _a : Fin r, q p.1 p.2 := by
            refine Finset.sum_le_sum fun a _ => ?_
            refine (map_mul_le_mul μ₁ _ _).trans ?_
            rw [weightedNorm_X, weightedNorm_C, absSeminorm_apply, absSeminorm_apply, map_one,
              one_mul, one_mul]
            exact hy p.1 a p.2
        _ = r * q p.1 p.2 := by simp
    have hsecond : μ₂ (∑ j, (M p.2 j : MvPolynomial (Fin m × ι)
        (MvPolynomial (Fin m × Fin r) K)) * X (p.1, j)) ≤ q p.1 p.2 := by
      refine (μ₂.map_sum_le _ _).trans ?_
      have hterm : ∀ j, μ₂ ((M p.2 j : MvPolynomial (Fin m × ι)
          (MvPolynomial (Fin m × Fin r) K)) * X (p.1, j)) ≤ |(M p.2 j : ℝ)| * (t p.1 / A) := by
        intro j
        refine (map_mul_le_mul μ₂ _ _).trans ?_
        have hcast : μ₂ (M p.2 j : MvPolynomial (Fin m × ι)
            (MvPolynomial (Fin m × Fin r) K)) ≤ |(M p.2 j : ℝ)| := by
          have hcc : ((M p.2 j : ℤ) : MvPolynomial (Fin m × ι)
              (MvPolynomial (Fin m × Fin r) K)) = C (C ((M p.2 j : ℤ) : K)) := by
            rw [map_intCast, map_intCast]
          rw [hcc, weightedNorm_C, weightedNorm_C, absSeminorm_apply]
          exact hav _
        have hX : μ₂ (X (p.1, j)) = t p.1 / A := by
          rw [weightedNorm_X, hμ₁1, one_mul]
        rw [hX]
        exact mul_le_mul_of_nonneg_right hcast (hwT (p.1, j))
      calc ∑ j, μ₂ ((M p.2 j : MvPolynomial (Fin m × ι)
            (MvPolynomial (Fin m × Fin r) K)) * X (p.1, j))
          ≤ ∑ j, |(M p.2 j : ℝ)| * (t p.1 / A) := Finset.sum_le_sum fun j _ => hterm j
        _ = (∑ j, |(M p.2 j : ℝ)|) / A * t p.1 := by
            rw [← Finset.sum_mul]
            ring
        _ ≤ 1 * t p.1 := by
            refine mul_le_mul_of_nonneg_right ?_ (ht p.1).le
            rw [div_le_one (by positivity)]
            have hrow : ∑ j, |(M p.2 j : ℝ)| ≤ ∑ i, ∑ j, |(M i j : ℝ)| :=
              Finset.single_le_sum (f := fun i => ∑ j, |(M i j : ℝ)|)
                (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ p.2)
            linarith
        _ ≤ q p.1 p.2 := by
            rw [one_mul]
            exact htq _ _
    linarith
  -- the seminorm of `G`
  have h3 : μ₂ (aeval u P) ≤ B' ^ N * ((r + 1) ^ N * E) := by
    rw [← hGΛ]
    refine (apply_aeval_le μ₂ hμ₂1.le Λ (inForms M P)).trans ?_
    have hterm : ∀ J ∈ (inForms M P).support,
        μ₂ (algebraMap ℚ _ ((inForms M P).coeff J)) * J.prod (fun p k => μ₂ (Λ p) ^ k) ≤
          av (((inForms M P).coeff J : ℚ) : K) * ((r + 1) ^ N * E) := by
      intro J hJ
      have hc : μ₂ (algebraMap ℚ _ ((inForms M P).coeff J)) =
          av (((inForms M P).coeff J : ℚ) : K) := by
        rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, weightedNorm_C,
          weightedNorm_C, absSeminorm_apply, eq_ratCast]
      rw [hc]
      refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg av _)
      have hJd : ∀ h, ∑ j, J (h, j) = d h := (hP.inForms M) J hJ
      calc J.prod (fun p k => μ₂ (Λ p) ^ k) = ∏ p, μ₂ (Λ p) ^ J p :=
            Finsupp.prod_fintype _ _ fun _ => pow_zero _
        _ ≤ ∏ p : Fin m × ι, ((r + 1) * q p.1 p.2) ^ J p :=
            Finset.prod_le_prod (fun p _ => pow_nonneg (apply_nonneg μ₂ _) _) fun p _ =>
              pow_le_pow_left₀ (apply_nonneg μ₂ _) (hΛ p) _
        _ = (r + 1) ^ N * ∏ h, ∏ i, q h i ^ J (h, i) := by
            simp_rw [mul_pow]
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Fintype.prod_prod_type,
              Fintype.sum_prod_type]
            congr 2
            exact Finset.sum_congr rfl fun h _ => hJd h
        _ ≤ (r + 1) ^ N * E := mul_le_mul_of_nonneg_left (hE J hJ) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_absoluteValue_coeff_inForms_le av hav M hd hP hB₀ hPB)
      (mul_nonneg (by positivity) hE0)
  calc av ((aeval ξ (hasseDeriv I P)).coeff β) * ∏ h, t h ^ ∑ j, I (h, j)
      = av ((aeval ξ (hasseDeriv I P)).coeff β) * monomialWeight wT I *
          A ^ (∑ h, ∑ j, I (h, j)) := by rw [mul_assoc, h2]
    _ ≤ μ₂ (aeval u P) * A ^ (∑ h, ∑ j, I (h, j)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ (B' ^ N * ((r + 1) ^ N * E)) * A ^ N :=
        mul_le_mul h3 (pow_le_pow_right₀ hA1 hIN) (by positivity)
          (mul_nonneg (pow_nonneg hB'0 _) (mul_nonneg (by positivity) hE0))
    _ = (A * (r + 1) * B') ^ N * E := by
        rw [mul_pow (A * (r + 1)) B' N, mul_pow A (r + 1 : ℝ) N]
        ring

end SUnitEquation
