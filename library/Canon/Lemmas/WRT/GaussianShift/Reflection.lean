/-
Formal Gaussian moments under the reflection of the box.
-/
import Canon.Lemmas.WRT.GaussianShift.Invariance

/-!
# The reflection `a ↦ -1 - a`

Against the Gaussian with linear term `e a`, where `e i = -1 / (2 c i)`, the point `a = -1 / 2` is
the centre: the reflection `a ↦ -1 - a` keeps the moments.

## Main results

* `FormalGauss.moments_expLinear_mul_reflect`
-/

noncomputable section

open Finset MvPolynomial

namespace FormalGauss

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K]

omit [Fintype σ] in
/-- A change of sign of the variables multiplies the coefficients by the parity of the degree. -/
theorem coeff_aeval_neg_X (p : MvPolynomial σ K) (e : σ →₀ ℕ) :
    (aeval (R := K) (fun i => -X i : σ → MvPolynomial σ K) p).coeff e =
      (-1) ^ e.degree * p.coeff e := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]
  | monomial u r =>
    have h : (aeval (R := K) (fun i => -X i : σ → MvPolynomial σ K)) (monomial u r) =
        monomial u ((-1) ^ u.degree * r) := by
      have hprod : u.prod (fun i k => (-X i : MvPolynomial σ K) ^ k) =
          C ((-1) ^ u.degree) * u.prod (fun i k => X i ^ k) := by
        rw [Finsupp.prod, Finsupp.prod, Finsupp.degree_apply, ← prod_pow_eq_pow_sum, map_prod,
          ← prod_mul_distrib]
        exact prod_congr rfl fun i _ => by rw [neg_pow, map_pow, map_neg, map_one]
      rw [aeval_monomial, hprod, algebraMap_eq, monomial_eq, map_mul]
      ring
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with h' <;> simp [h']

omit [Fintype σ] in
/-- A change of sign keeps the moments finite. -/
theorem IsSummable.map_aeval_neg_X {R : PowerSeries (MvPolynomial σ K)} (h : IsSummable R) :
    IsSummable (PowerSeries.map
      (aeval (R := K) (fun i => -X i : σ → MvPolynomial σ K)).toRingHom R) := by
  have key : ∀ d (e : σ →₀ ℕ), (PowerSeries.coeff d (PowerSeries.map
      (aeval (R := K) (fun i => -X i : σ → MvPolynomial σ K)).toRingHom R)).coeff e ≠ 0 →
      (PowerSeries.coeff d R).coeff e ≠ 0 := fun d e he => by
    rw [PowerSeries.coeff_map] at he
    exact right_ne_zero_of_mul (coeff_aeval_neg_X (PowerSeries.coeff d R) e ▸ he)
  exact ⟨fun d e he => h.1 d e (key d e he), fun N => (h.2 N).imp fun D hD e he =>
    hD e (key _ e he)⟩

/-- A change of sign does not change the moments. -/
theorem moments_map_aeval_neg_X (c : σ → K) (R : PowerSeries (MvPolynomial σ K)) :
    moments c (PowerSeries.map
        (aeval (R := K) (fun i => -X i : σ → MvPolynomial σ K)).toRingHom R) =
      moments c R := by
  ext N
  simp only [moments, PowerSeries.coeff_mk, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, coeff_aeval_neg_X]
  refine finsum_congr fun e => ?_
  by_cases he : ∀ i, Even (e i)
  · rw [Finsupp.degree_eq_sum,
      Even.neg_one_pow (Finset.even_sum _ fun i _ => he i), one_mul]
  · obtain ⟨i, hi⟩ := not_forall.1 he
    rw [show pairing c e = 0 from prod_eq_zero (mem_univ i) (if_neg hi), zero_mul, zero_mul]

variable [CharZero K]

omit [Fintype σ] [CharZero K] in
/-- The reflection is a shift followed by a change of sign. -/
theorem aeval_reflect (ε : σ → ℤˣ) (hε : ∀ i, ε i = -1) (p : MvPolynomial σ K) :
    aeval (fun i => C (-1) - X i : σ → MvPolynomial σ K) p =
      aeval (fun i => -X i : σ → MvPolynomial σ K) (signShift ε p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [signShift]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    simp [signShift, hε]
    ring

/-- **The reflection of the box keeps the moments.** -/
theorem moments_expLinear_mul_reflect {c e : σ → K} (hc : ∀ i, c i ≠ 0)
    (he : ∀ i, e i = -1 / (2 * c i)) {R : PowerSeries (MvPolynomial σ K)} (hR : IsSummable R) :
    IsSummable (PowerSeries.map
        (aeval (R := K) (fun i => C (-1) - X i : σ → MvPolynomial σ K)).toRingHom R) ∧
      moments c (expLinear e * PowerSeries.map
          (aeval (R := K) (fun i => C (-1) - X i : σ → MvPolynomial σ K)).toRingHom R) =
        moments c (expLinear e * R) := by
  set ε : σ → ℤˣ := fun _ => -1
  set φ : MvPolynomial σ K →+* MvPolynomial σ K :=
    (aeval (R := K) (fun i => -X i : σ → MvPolynomial σ K)).toRingHom with hφ
  have hcomp : PowerSeries.map
      (aeval (R := K) (fun i => C (-1) - X i : σ → MvPolynomial σ K)).toRingHom R =
      PowerSeries.map φ (PowerSeries.map (signShift ε).toRingHom R) := by
    refine PowerSeries.ext fun d => ?_
    simp only [hφ, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_reflect ε (fun _ => rfl) _
  have hS : IsSummable (PowerSeries.map (signShift ε).toRingHom R) := by
    rw [← mapCoeff_signShift]
    exact isSummable_iff.2 ⟨by
      simpa using (isSummable_iff.1 hR).1.mapCoeff (j := 0) fun p e' he' => by
        simpa using degree_le_of_coeff_signShift ε p e' he',
      (isSummable_iff.1 hR).2.mapCoeff fun p e' he' => degree_le_of_coeff_signShift ε p e' he'⟩
  refine ⟨hcomp ▸ hS.map_aeval_neg_X, ?_⟩
  have hlin : ∀ a : σ → K, PowerSeries.map φ (expLinear a) = expLinear fun i => -a i := fun a => by
    rw [expLinear, expLinear, ← PowerSeries.rescale_map, PowerSeries.map_exp, map_sum]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    simp [hφ]
  have hsum : IsSummable (expLinear e * R) := IsSummable.expType_mul hR (isExpType_expLinear e)
  have hneg : expLinear e = PowerSeries.map φ (expLinear fun i => -e i) := by
    rw [hlin]; simp
  rw [hcomp]
  conv_lhs => rw [hneg, ← map_mul, hφ, moments_map_aeval_neg_X]
  rw [← moments_gaussShift (c := c) ε hc hsum, gaussShift_apply, map_mul]
  congr 1
  have hshift : PowerSeries.map (signShift ε).toRingHom (expLinear e) =
      PowerSeries.map MvPolynomial.C (PowerSeries.rescale (-∑ i, e i) (PowerSeries.exp K)) *
        expLinear e := by
    rw [expLinear, ← PowerSeries.rescale_map, PowerSeries.map_exp, ← PowerSeries.rescale_map,
      PowerSeries.map_exp, PowerSeries.exp_mul_exp_eq_exp_add]
    congr 2
    rw [map_sum, map_neg, map_sum, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp [ε, signShift, map_mul]
    ring
  rw [hshift, ← mul_assoc, ← mul_assoc, mul_assoc (PowerSeries.map MvPolynomial.C _),
    mul_comm (expLinear _) (PowerSeries.map MvPolynomial.C _), ← mul_assoc, ← map_mul,
    PowerSeries.exp_mul_exp_eq_exp_add, mul_assoc (PowerSeries.map MvPolynomial.C _),
    ← expLinear_add]
  have h0 : (-∑ i, 1 / (2 * c i)) + -∑ i, e i = 0 := by
    rw [← neg_add, ← sum_add_distrib, neg_eq_zero]
    exact sum_eq_zero fun i _ => by rw [he]; ring
  have he2 : ((fun i => -((ε i : ℤ) : K) / c i) + e) = fun i => -e i := funext fun i => by
    simp only [Pi.add_apply, ε, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, he]
    field_simp [hc i]
    ring
  rw [h0, he2]
  simp

end FormalGauss

end
