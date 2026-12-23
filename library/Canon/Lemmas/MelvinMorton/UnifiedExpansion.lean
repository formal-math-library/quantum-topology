/-
Lemmas on Habiro's ring `Λ` and on its homomorphism to the series in `q - 1` and `α²`.
-/
import Canon.MelvinMorton.UnifiedExpansion
import Canon.Lemmas.MelvinMorton.CyclotomicExpansion
import Mathlib.Algebra.Polynomial.Roots

/-!
# Lemmas on the ring `Λ`

* `MelvinMorton.Lambda.eval`: the value at `t = q ^ N`, `N ≥ 1`, as a ring homomorphism from `Λ`
  to the Laurent polynomials in `q`.
* `MelvinMorton.Lambda.gamma`: the ring homomorphism `γ` from `Λ` to the series in `q - 1` and
  `α²`.
* `MelvinMorton.Lambda.isValue_iff`, `MelvinMorton.Lambda.isImage_iff`: the relations
  `Lambda.IsValue` and `Lambda.IsImage` are the graphs of these homomorphisms.
* `MelvinMorton.Lambda.of`: the homomorphism from the polynomials in `α²` over `ℤ[q, q⁻¹]` to
  `Λ`.
* `MelvinMorton.Lambda.gamma_of`: `γ` is induced by the identity on polynomials.
* `MelvinMorton.Lambda.specialize_gamma`: the value of `γ(x)` at `α² = q ^ N + q ^ (-N) - 2` is
  the expansion of the value of `x` at `t = q ^ N`.
* `MelvinMorton.Lambda.ext_eval`: an element of `Λ` is determined by its values at `t = q ^ N`,
  `N ≥ 1`.
* `MelvinMorton.Lambda.gamma_injective`: `γ` is injective.
* `MelvinMorton.Lambda.cyclotomicSum`: the element `∑ n, aₙ(q) * σₙ` of `Λ`, with its values
  and its image under `γ`.
* `MelvinMorton.Lambda.mem_iff_mk`: the elements of `Λ` in terms of the polynomials in their
  residue classes.
-/

open scoped Manifold

namespace MelvinMorton

open PowerSeries

/-- `σⱼ` divides `σₖ` for `j ≤ k`. -/
theorem sigma_dvd_sigma {j k : ℕ} (h : j ≤ k) : sigma j ∣ sigma k :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 h)

/-- `σ₀ = 1`. -/
theorem sigma_zero : sigma 0 = 1 := Finset.prod_range_zero _

/-- `σₖ₊₁ = σₖ * (α² - (q ^ (k + 1) + q ^ (-(k + 1)) - 2))`. -/
theorem sigma_succ (k : ℕ) :
    sigma (k + 1) = sigma k * (Polynomial.X - Polynomial.C
      (LaurentPolynomial.T ((k + 1 : ℕ) : ℤ) + LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ)) - 2)) :=
  Finset.prod_range_succ _ _

/-- The value of `σₖ` at `α² = q ^ N + q ^ (-N) - 2` is the product of the
`q ^ N + q ^ (-N) - q ^ j - q ^ (-j)`, `j = 1, …, k`. -/
theorem eval_sigma (N k : ℕ) :
    Polynomial.eval (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) - 2)
      (sigma k) = ∏ j ∈ Finset.range k,
        (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) -
          LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) - LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ))) := by
  rw [sigma, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- The Laurent polynomials `q ^ N + q ^ (-N) - 2`, `N = 0, 1, …`, are distinct. -/
theorem T_add_T_neg_sub_two_injective :
    Function.Injective fun N : ℕ =>
      (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) - 2 : LaurentPolynomial ℤ) := by
  intro N M h
  have h2 : coeff 2 (alphaSq N) = coeff 2 (alphaSq M) := by
    rw [alphaSq, alphaSq]
    exact congrArg (fun p => coeff 2 (expandAtOne p)) h
  rw [coeff_two_alphaSq, coeff_two_alphaSq] at h2
  have h3 : (N : ℤ) = M := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
    · exact h3
    · omega
  exact_mod_cast h3

/-- `q ^ j + q ^ (-j) - 2` is a multiple of `(q - 1) ^ 2`. -/
theorem sq_sub_one_dvd_T_add_T_neg_sub_two (j : ℕ) :
    (LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℤ) ^ 2 ∣
      LaurentPolynomial.T (j : ℤ) + LaurentPolynomial.T (-(j : ℤ)) - 2 := by
  have h1 : (LaurentPolynomial.T (j : ℤ) : LaurentPolynomial ℤ) - 1 =
      (LaurentPolynomial.T 1 - 1) * ∑ i ∈ Finset.range j, LaurentPolynomial.T 1 ^ i := by
    rw [mul_geom_sum, LaurentPolynomial.T_pow, mul_one]
  have h2 : (LaurentPolynomial.T (j : ℤ) + LaurentPolynomial.T (-(j : ℤ)) - 2 :
      LaurentPolynomial ℤ) =
      LaurentPolynomial.T (-(j : ℤ)) * (LaurentPolynomial.T (j : ℤ) - 1) ^ 2 := by
    have h3 : (LaurentPolynomial.T (-(j : ℤ)) * LaurentPolynomial.T (j : ℤ) :
        LaurentPolynomial ℤ) = 1 := by
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    linear_combination (2 - LaurentPolynomial.T (j : ℤ)) * h3
  rw [h2, h1, mul_pow]
  exact ⟨LaurentPolynomial.T (-(j : ℤ)) *
    (∑ i ∈ Finset.range j, (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ i) ^ 2, by ring⟩

/-- The polynomial `σₖ` vanishes at `α² = q ^ N + q ^ (-N) - 2` for `1 ≤ N ≤ k`: its factor with
`j = N` does. -/
theorem eval_sigma_eq_zero {N k : ℕ} (hN : N ≠ 0) (hk : N ≤ k) :
    Polynomial.eval (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) - 2)
      (sigma k) = 0 := by
  rw [sigma, Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr
    (lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hN) one_pos) hk))
  have h : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.pos_of_ne_zero hN)
  rw [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]

/-- The polynomial `σ_N` vanishes at `α² = q ^ N + q ^ (-N) - 2`, for `N ≥ 1`. -/
theorem eval_sigma_self {N : ℕ} (hN : N ≠ 0) :
    Polynomial.eval (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) - 2)
      (sigma N) = 0 :=
  eval_sigma_eq_zero hN le_rfl

/-- A family of residue classes is an element of `Λ` when, for `j ≤ k`, every polynomial in its
class modulo `σₖ` lies in its class modulo `σⱼ`. -/
theorem Lambda.mem_iff_mk
    (x : ∀ k : ℕ, Polynomial (LaurentPolynomial ℤ) ⧸ Ideal.span {sigma k}) :
    x ∈ Lambda ↔ ∀ j k : ℕ, j ≤ k → ∀ p : Polynomial (LaurentPolynomial ℤ),
      Ideal.Quotient.mk (Ideal.span {sigma k}) p = x k →
        Ideal.Quotient.mk (Ideal.span {sigma j}) p = x j := by
  constructor
  · intro hx j k h p hp
    rw [← hx j k h, ← hp, Ideal.Quotient.factor_mk]
  · intro hx j k h
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x k)
    rw [← hp, Ideal.Quotient.factor_mk]
    exact hx j k h p hp

/-- The value at `t = q ^ N` of an element of `Λ`, for `N ≥ 1`: the ring homomorphism from `Λ`
to the Laurent polynomials in `q` that sends `α²` to `q ^ N + q ^ (-N) - 2`, that is,
`t + t⁻¹` to `q ^ N + q ^ (-N)`.  It is read off the residue class modulo `σ_N`, which vanishes
there. -/
noncomputable def Lambda.eval (N : ℕ) (hN : N ≠ 0) : Lambda →+* LaurentPolynomial ℤ :=
  (Ideal.Quotient.lift (Ideal.span {sigma N})
    (Polynomial.evalRingHom (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) - 2))
    (fun p hp => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hp
      rw [map_mul, Polynomial.coe_evalRingHom, eval_sigma_self hN, mul_zero])).comp
    ((Pi.evalRingHom (fun k : ℕ => Polynomial (LaurentPolynomial ℤ) ⧸ Ideal.span {sigma k}) N).comp
      (Subring.subtype Lambda))

/-- The polynomial `σₖ`, as a series in `q - 1` and `α²`. -/
theorem toDoubleSeries_sigma (k : ℕ) : toDoubleSeries (sigma k) = cyclotomicProd k := by
  rw [sigma, cyclotomicProd, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_sub, toDoubleSeries, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
    Polynomial.eval₂_C, RingHom.comp_apply, alphaSq]

/-- Two polynomials that are congruent modulo `σₖ` have, as series in `q - 1` and `α²`, the same
coefficient of `(q - 1) ^ m * (α²) ^ i` when `m + 2 * i < 2 * k`: the series of `σₖ` lies in the
`k`-th power of the ideal generated by `α²` and `(q - 1) ^ 2`. -/
theorem coeff_coeff_toDoubleSeries_congr {p p' : Polynomial (LaurentPolynomial ℤ)} {k m i : ℕ}
    (h : Ideal.Quotient.mk (Ideal.span {sigma k}) p = Ideal.Quotient.mk (Ideal.span {sigma k}) p')
    (hw : m + 2 * i < 2 * k) :
    coeff i (coeff m (toDoubleSeries p)) = coeff i (coeff m (toDoubleSeries p')) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h)
  have hp : p = p' + c * sigma k := by rw [hc]; ring
  rw [hp, map_add, map_mul, toDoubleSeries_sigma, map_add, map_add,
    coeff_coeff_mul_cyclotomicProd_of_weight _ k m i hw, add_zero]

/-- The series in `q - 1` and `α²` of an element `x` of `Λ`: its coefficient of
`(q - 1) ^ m * (α²) ^ i` is that of the series of a polynomial in the residue class
`x (m + 2 * i + 1)`; all polynomials in the residue classes `x k` with `m + 2 * i < 2 * k` have
the same. -/
noncomputable def Lambda.gammaFun (x : Lambda) : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk fun m => PowerSeries.mk fun i =>
    coeff i (coeff m (toDoubleSeries
      (Ideal.Quotient.mk_surjective (x.1 (m + 2 * i + 1))).choose))

/-- The coefficient of `(q - 1) ^ m * (α²) ^ i` in the series of an element `x` of `Λ` is that
of the series of every polynomial in a residue class `x k` with `m + 2 * i < 2 * k`. -/
theorem Lambda.coeff_coeff_gammaFun (x : Lambda) {k : ℕ} {p : Polynomial (LaurentPolynomial ℤ)}
    (hp : Ideal.Quotient.mk (Ideal.span {sigma k}) p = x.1 k) {m i : ℕ} (hw : m + 2 * i < 2 * k) :
    coeff i (coeff m (Lambda.gammaFun x)) = coeff i (coeff m (toDoubleSeries p)) := by
  rw [Lambda.gammaFun, coeff_mk, coeff_mk]
  have hc := (Ideal.Quotient.mk_surjective (x.1 (m + 2 * i + 1))).choose_spec
  rcases le_total k (m + 2 * i + 1) with hk | hk
  · refine coeff_coeff_toDoubleSeries_congr (k := k) ?_ hw
    exact ((Ideal.Quotient.factor_mk _ _).symm.trans ((congrArg _ hc).trans
      (x.2 k (m + 2 * i + 1) hk))).trans hp.symm
  · refine coeff_coeff_toDoubleSeries_congr (k := m + 2 * i + 1) ?_ (by omega)
    exact hc.trans (((x.2 (m + 2 * i + 1) k hk).symm.trans (congrArg _ hp.symm)).trans
      (Ideal.Quotient.factor_mk _ _))

/-- The ring homomorphism `γ` from `Λ` to the power series in `q - 1` and `α²` that is induced
by the identity of `ℤ[q, q⁻¹][α²]`: an element of `Λ` goes to the series `Lambda.gammaFun` of
its residue classes. -/
noncomputable def Lambda.gamma : Lambda →+* PowerSeries (PowerSeries ℤ) where
  toFun := Lambda.gammaFun
  map_one' := by
    ext m i
    rw [Lambda.coeff_coeff_gammaFun 1 (k := m + 2 * i + 1) (p := 1) rfl (by omega), map_one]
  map_mul' x y := by
    ext m i
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.1 (m + 2 * i + 1))
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (y.1 (m + 2 * i + 1))
    rw [Lambda.coeff_coeff_gammaFun (x * y) (k := m + 2 * i + 1) (p := p * r)
      (by rw [map_mul, hp, hr]; rfl) (by omega), map_mul, coeff_mul, coeff_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_antidiagonal] at hu
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mem_antidiagonal] at hv
    rw [Lambda.coeff_coeff_gammaFun x hp (by omega), Lambda.coeff_coeff_gammaFun y hr (by omega)]
  map_zero' := by
    ext m i
    rw [Lambda.coeff_coeff_gammaFun 0 (k := m + 2 * i + 1) (p := 0) rfl (by omega), map_zero]
  map_add' x y := by
    ext m i
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.1 (m + 2 * i + 1))
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (y.1 (m + 2 * i + 1))
    rw [Lambda.coeff_coeff_gammaFun (x + y) (k := m + 2 * i + 1) (p := p + r)
      (by rw [map_add, hp, hr]; rfl) (by omega), map_add, map_add, map_add, map_add, map_add,
      Lambda.coeff_coeff_gammaFun x hp (by omega), Lambda.coeff_coeff_gammaFun y hr (by omega)]

/-- The canonical homomorphism from the polynomials in `α²` over the Laurent polynomials in `q`
to `Λ`: a polynomial goes to the family of its residue classes. -/
noncomputable def Lambda.of : Polynomial (LaurentPolynomial ℤ) →+* Lambda :=
  (RingHom.pi fun k : ℕ => Ideal.Quotient.mk (Ideal.span {sigma k})).codRestrict Lambda
    fun _ _ _ _ => Ideal.Quotient.factor_mk _ _

/-- A polynomial in the residue class `x k` of an element `x` of `Λ` lies in the residue classes
`x j` with `j ≤ k`. -/
theorem Lambda.mk_eq_of_le (x : Lambda) {j k : ℕ} (h : j ≤ k)
    {p : Polynomial (LaurentPolynomial ℤ)}
    (hp : Ideal.Quotient.mk (Ideal.span {sigma k}) p = x.1 k) :
    Ideal.Quotient.mk (Ideal.span {sigma j}) p = x.1 j :=
  ((Ideal.Quotient.factor_mk _ _).symm.trans (congrArg _ hp)).trans (x.2 j k h)

/-- The value at `t = q ^ N` of an element `x` of `Λ` is the value at
`α² = q ^ N + q ^ (-N) - 2` of every polynomial in the residue class `x N`. -/
theorem Lambda.eval_eq {N : ℕ} (hN : N ≠ 0) (x : Lambda) {p : Polynomial (LaurentPolynomial ℤ)}
    (hp : Ideal.Quotient.mk (Ideal.span {sigma N}) p = x.1 N) :
    Lambda.eval N hN x =
      Polynomial.eval (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) - 2) p := by
  have h : Lambda.eval N hN x = Ideal.Quotient.lift (Ideal.span {sigma N})
      (Polynomial.evalRingHom (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) - 2))
      (fun p hp => by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hp
        rw [map_mul, Polynomial.coe_evalRingHom, eval_sigma_self hN, mul_zero]) (x.1 N) := rfl
  rw [h, ← hp, Ideal.Quotient.lift_mk, Polynomial.coe_evalRingHom]

/-- The coefficient of `(q - 1) ^ m * (α²) ^ i` in `γ(x)` is that of the series of every
polynomial in a residue class `x k` with `m + 2 * i < 2 * k`. -/
theorem Lambda.coeff_coeff_gamma (x : Lambda) {k : ℕ} {p : Polynomial (LaurentPolynomial ℤ)}
    (hp : Ideal.Quotient.mk (Ideal.span {sigma k}) p = x.1 k) {m i : ℕ} (hw : m + 2 * i < 2 * k) :
    coeff i (coeff m (Lambda.gamma x)) = coeff i (coeff m (toDoubleSeries p)) :=
  Lambda.coeff_coeff_gammaFun x hp hw

/-- The homomorphism `γ` is induced by the identity: the image of a polynomial in `Λ` goes to
the series of the polynomial. -/
theorem Lambda.gamma_of (p : Polynomial (LaurentPolynomial ℤ)) :
    Lambda.gamma (Lambda.of p) = toDoubleSeries p := by
  ext m i
  exact Lambda.coeff_coeff_gamma _ (k := m + 2 * i + 1) rfl (by omega)

/-- The series of a constant polynomial is the expansion of the constant in powers of `q - 1`. -/
theorem toDoubleSeries_C (c : LaurentPolynomial ℤ) :
    toDoubleSeries (Polynomial.C c) = PowerSeries.map (PowerSeries.C (R := ℤ)) (expandAtOne c) := by
  rw [toDoubleSeries, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]

/-- The series of the variable `α²` is `α²`. -/
theorem toDoubleSeries_X : toDoubleSeries Polynomial.X = PowerSeries.C X := by
  rw [toDoubleSeries, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

/-- The series of `σₖ` has no coefficient of `(q - 1) ^ m * (α²) ^ i` with `m + 2 * i < 2 * k`:
`σₖ` lies in the `k`-th power of the ideal generated by `α²` and `(q - 1) ^ 2`. -/
theorem coeff_coeff_toDoubleSeries_sigma (k m i : ℕ) (h : m + 2 * i < 2 * k) :
    coeff i (coeff m (toDoubleSeries (sigma k))) = 0 := by
  rw [toDoubleSeries_sigma]
  exact coeff_coeff_cyclotomicProd_of_weight k m i h

/-- The value at `α² = q ^ N + q ^ (-N) - 2` of the series of a polynomial is the expansion in
powers of `q - 1` of the value of the polynomial. -/
theorem specialize_toDoubleSeries (N : ℕ) (p : Polynomial (LaurentPolynomial ℤ)) :
    specialize N (toDoubleSeries p) = expandAtOne (Polynomial.eval
      (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) - 2) p) := by
  have h : (specializeHom N).comp toDoubleSeries = expandAtOne.comp (Polynomial.evalRingHom
      (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) - 2)) := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, toDoubleSeries_C, specializeHom_apply,
        specialize_map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    · rw [RingHom.comp_apply, RingHom.comp_apply, toDoubleSeries_X, specializeHom_apply,
        specialize_C_X, Polynomial.coe_evalRingHom, Polynomial.eval_X, alphaSq]
  exact DFunLike.congr_fun h p

/-- The value of `γ(x)` at `α² = q ^ N + q ^ (-N) - 2`, `N ≥ 1`, is the expansion in powers of
`q - 1` of the value of `x` at `t = q ^ N`. -/
theorem Lambda.specialize_gamma {N : ℕ} (hN : N ≠ 0) (x : Lambda) :
    specialize N (Lambda.gamma x) = expandAtOne (Lambda.eval N hN x) := by
  ext k
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.1 (max N (k + 1)))
  have hdiff : coeff k (specialize N (Lambda.gamma x - toDoubleSeries p)) = 0 := by
    apply coeff_specialize_eq_zero_of_weight N (d := 2 * max N (k + 1)) _ (by omega)
    intro m i h
    rw [map_sub, map_sub, Lambda.coeff_coeff_gamma x hp h, sub_self]
  rw [← specializeHom_apply, map_sub, map_sub, sub_eq_zero, specializeHom_apply,
    specializeHom_apply] at hdiff
  rw [hdiff, specialize_toDoubleSeries,
    Lambda.eval_eq hN x (Lambda.mk_eq_of_le x (le_max_left N (k + 1)) hp)]

/-- A polynomial that vanishes at `α² = q ^ j + q ^ (-j) - 2` for `j = 1, …, k` is a multiple of
`σₖ`. -/
theorem sigma_dvd_of_forall_eval_eq_zero (k : ℕ) (p : Polynomial (LaurentPolynomial ℤ))
    (h : ∀ j : ℕ, j ≠ 0 → j ≤ k → Polynomial.eval
      (LaurentPolynomial.T (j : ℤ) + LaurentPolynomial.T (-(j : ℤ)) - 2) p = 0) :
    sigma k ∣ p := by
  induction k with
  | zero =>
    rw [sigma_zero]
    exact one_dvd p
  | succ k ih =>
    obtain ⟨c, rfl⟩ := ih fun j hj hjk => h j hj (Nat.le_succ_of_le hjk)
    have h1 := h (k + 1) (Nat.succ_ne_zero k) le_rfl
    rw [Polynomial.eval_mul, eval_sigma] at h1
    have h2 : ∏ j ∈ Finset.range k,
        (LaurentPolynomial.T ((k + 1 : ℕ) : ℤ) + LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ)) -
          LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) - LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ)) :
            LaurentPolynomial ℤ) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj heq
      have h3 := @T_add_T_neg_sub_two_injective (k + 1) (j + 1) (by
        show (LaurentPolynomial.T ((k + 1 : ℕ) : ℤ) + LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ)) - 2 :
          LaurentPolynomial ℤ) = LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) +
            LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ)) - 2
        linear_combination heq)
      rw [Finset.mem_range] at hj
      omega
    have h4 := (mul_eq_zero.1 h1).resolve_left h2
    obtain ⟨d, rfl⟩ := Polynomial.dvd_iff_isRoot.2 h4
    exact ⟨d, by rw [sigma_succ]; ring⟩

/-- An element of `Λ` is determined by its values at `t = q ^ N`, `N ≥ 1`. -/
theorem Lambda.ext_eval {x y : Lambda}
    (h : ∀ (N : ℕ) (hN : N ≠ 0), Lambda.eval N hN x = Lambda.eval N hN y) : x = y := by
  apply Subtype.ext
  funext k
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.1 k)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (y.1 k)
  rw [← hp, ← hr, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  apply sigma_dvd_of_forall_eval_eq_zero
  intro j hj hjk
  rw [Polynomial.eval_sub, ← Lambda.eval_eq hj x (Lambda.mk_eq_of_le x hjk hp),
    ← Lambda.eval_eq hj y (Lambda.mk_eq_of_le y hjk hr), h j hj, sub_self]

/-- The homomorphism `γ` from `Λ` to the series in `q - 1` and `α²` is injective. -/
theorem Lambda.gamma_injective : Function.Injective Lambda.gamma := by
  intro x y h
  apply Lambda.ext_eval
  intro N hN
  apply expandAtOne_injective
  rw [← Lambda.specialize_gamma hN x, ← Lambda.specialize_gamma hN y, h]

/-- For `N ≥ 1` an element `x` of `Λ` has exactly one value at `t = q ^ N`, its image under the
homomorphism `Lambda.eval N`. -/
theorem Lambda.isValue_iff {N : ℕ} (hN : N ≠ 0) (x : Lambda) (V : LaurentPolynomial ℤ) :
    Lambda.IsValue N x V ↔ Lambda.eval N hN x = V := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.1 N)
    rw [Lambda.eval_eq hN x hp, h p hp]
  · rintro rfl p hp
    exact (Lambda.eval_eq hN x hp).symm

/-- No element of `Λ` has a value at `t = q ^ 0`: every polynomial lies in its residue class
modulo `σ₀ = 1`. -/
theorem Lambda.not_isValue_zero (x : Lambda) (V : LaurentPolynomial ℤ) :
    ¬ Lambda.IsValue 0 x V := by
  intro h
  have h0 : ∀ p : Polynomial (LaurentPolynomial ℤ),
      Ideal.Quotient.mk (Ideal.span {sigma 0}) p = x.1 0 := by
    intro p
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.1 0)
    rw [← hr, Ideal.Quotient.eq, sigma_zero, Ideal.span_singleton_one]
    exact Submodule.mem_top
  have h1 := h 0 (h0 0)
  have h2 := h 1 (h0 1)
  rw [Polynomial.eval_zero] at h1
  rw [Polynomial.eval_one, ← h1] at h2
  exact one_ne_zero h2

/-- An element `x` of `Λ` has exactly one image in the series in `q - 1` and `α²`, its image
under the homomorphism `γ`. -/
theorem Lambda.isImage_iff (x : Lambda) (F : PowerSeries (PowerSeries ℤ)) :
    Lambda.IsImage x F ↔ Lambda.gamma x = F := by
  constructor
  · intro h
    ext m i
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.1 (m + 2 * i + 1))
    rw [Lambda.coeff_coeff_gamma x hp (by omega), h (m + 2 * i + 1) p hp m i (by omega)]
  · rintro rfl k p hp m i hw
    exact Lambda.coeff_coeff_gamma x hp hw

/-- An element of `Λ` is the unified coloured Jones invariant of a knot when the homomorphisms
`Lambda.eval N`, `N ≥ 1`, carry it to the coloured Jones polynomials of the knot. -/
theorem isUnifiedInvariant_iff
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (J : Lambda) :
    IsUnifiedInvariant K J ↔ ∀ (N : ℕ) (hN : N ≠ 0),
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) (Lambda.eval N hN J) =
        ColoredJones.ofLink K N := by
  constructor
  · intro h N hN
    obtain ⟨V, hV, h4⟩ := h N hN
    rw [(Lambda.isValue_iff hN J V).1 hV, h4]
  · intro h N hN
    exact ⟨Lambda.eval N hN J, (Lambda.isValue_iff hN J _).2 rfl, h N hN⟩

/-- The element `∑ n, aₙ(q) * σₙ` of `Λ`, for Laurent polynomials `aₙ(q)`: modulo `σₖ` it is the
finite sum of the terms with `n < k`. -/
noncomputable def Lambda.cyclotomicSum (a : ℕ → LaurentPolynomial ℤ) : Lambda :=
  ⟨fun k => Ideal.Quotient.mk (Ideal.span {sigma k})
    (∑ n ∈ Finset.range k, Polynomial.C (a n) * sigma n), fun j k h => by
    beta_reduce
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← Finset.sum_range_add_sum_Ico _ h,
      add_sub_cancel_left]
    exact Ideal.sum_mem _ fun n hn => Ideal.mul_mem_left _ _
      (Ideal.mem_span_singleton.2 (sigma_dvd_sigma (Finset.mem_Ico.1 hn).1))⟩

/-- The residue classes of `∑ n, aₙ(q) * σₙ`. -/
theorem Lambda.cyclotomicSum_apply (a : ℕ → LaurentPolynomial ℤ) (k : ℕ) :
    (Lambda.cyclotomicSum a).1 k = Ideal.Quotient.mk (Ideal.span {sigma k})
      (∑ n ∈ Finset.range k, Polynomial.C (a n) * sigma n) := rfl

/-- The value of `∑ n, aₙ(q) * σₙ` at `t = q ^ N`, `N ≥ 1`, is the finite sum of the
`aₙ(q) * ∏ j ∈ {1, …, n}, (q ^ N + q ^ (-N) - q ^ j - q ^ (-j))` with `n < N`. -/
theorem Lambda.eval_cyclotomicSum {N : ℕ} (hN : N ≠ 0) (a : ℕ → LaurentPolynomial ℤ) :
    Lambda.eval N hN (Lambda.cyclotomicSum a) = ∑ n ∈ Finset.range N, a n *
      ∏ j ∈ Finset.range n, (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) -
        LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) - LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ))) := by
  rw [Lambda.eval_eq hN _ (Lambda.cyclotomicSum_apply a N), Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_sigma]

/-- The series of a partial sum `∑ n < M, aₙ(q) * σₙ`. -/
theorem toDoubleSeries_sum_C_mul_sigma (a : ℕ → LaurentPolynomial ℤ) (M : ℕ) :
    toDoubleSeries (∑ n ∈ Finset.range M, Polynomial.C (a n) * sigma n) =
      cyclotomicPartialSum a M := by
  rw [cyclotomicPartialSum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, toDoubleSeries_C, toDoubleSeries_sigma]

/-- The image under `γ` of `∑ n, aₙ(q) * σₙ` is the sum of the series `aₙ(q) * σₙ`. -/
theorem Lambda.gamma_cyclotomicSum (a : ℕ → LaurentPolynomial ℤ) :
    Lambda.gamma (Lambda.cyclotomicSum a) = cyclotomicSeries a := by
  ext m i
  rw [Lambda.coeff_coeff_gamma _ (Lambda.cyclotomicSum_apply a (m + 2 * i + 1)) (by omega),
    toDoubleSeries_sum_C_mul_sigma,
    coeff_coeff_cyclotomicSeries a (M := m + 2 * i + 1) (by omega)]

end MelvinMorton
