/-
Shift invariance of formal Gaussian moments.
-/
import Canon.Lemmas.WRT.GaussianShift.Basic
import Canon.Lemmas.WRT.GaussianShift.Stein

/-!
# Shift invariance of formal Gaussian moments

The moments of `R` are the integral of `exp (-ħ ∑ n_x² / (2 c_x)) R`.  A translation of the
variables by signs `ε` therefore leaves them alone once it is twisted by the quotient of the
exponentials.

## Main definitions and results

* `FormalGauss.gaussShift`
* `FormalGauss.moments_gaussShift`
-/

noncomputable section

open Finset MvPolynomial

namespace FormalGauss

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K]

/-- The shift of the variables by the signs `ε`, twisted so that the moments do not change. -/
def gaussShift [CharZero K] (c : σ → K) (ε : σ → ℤˣ) :
    PowerSeries (MvPolynomial σ K) →+ PowerSeries (MvPolynomial σ K) :=
  (AddMonoidHom.mulLeft
      (PowerSeries.map MvPolynomial.C
          (PowerSeries.rescale (-∑ x, 1 / (2 * c x)) (PowerSeries.exp K)) *
        expLinear fun x => -((ε x : ℤ) : K) / c x)).comp (mapCoeff (signShift ε).toLinearMap)

omit [Fintype σ] in
/-- The shift does not raise degrees. -/
theorem degree_le_of_coeff_signShift (ε : σ → ℤˣ) (p : MvPolynomial σ K) (e : σ →₀ ℕ)
    (he : ((signShift ε).toLinearMap p).coeff e ≠ 0) :
    ∃ e', p.coeff e' ≠ 0 ∧ e.degree ≤ e'.degree := by
  classical
  rw [AlgHom.toLinearMap_apply, MvPolynomial.as_sum p, map_sum, MvPolynomial.coeff_sum] at he
  obtain ⟨e', he', hne⟩ := exists_ne_zero_of_sum_ne_zero he
  refine ⟨e', MvPolynomial.mem_support_iff.1 he', ?_⟩
  have h := le_totalDegree (MvPolynomial.mem_support_iff.2 hne)
  rw [signShift, aeval_monomial, algebraMap_eq] at h
  refine h.trans ((totalDegree_mul _ _).trans ?_)
  rw [totalDegree_C, zero_add, Finsupp.prod, Finsupp.degree_apply]
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun x _ => ?_)
  refine (totalDegree_pow _ _).trans ?_
  refine (Nat.mul_le_mul le_rfl ((totalDegree_add _ _).trans ?_)).trans (mul_one _).le
  rw [totalDegree_X, totalDegree_C]
  exact (max_eq_left zero_le_one).le

omit [Fintype σ] in
/-- The shift on coefficients is the map of series. -/
theorem mapCoeff_signShift (ε : σ → ℤˣ) (R : PowerSeries (MvPolynomial σ K)) :
    mapCoeff (signShift ε).toLinearMap R = PowerSeries.map (signShift ε).toRingHom R := by
  ext1 d
  simp

omit [Fintype σ] in
/-- The shift commutes with the derivative. -/
theorem pderiv_signShift (ε : σ → ℤˣ) (i : σ) (p : MvPolynomial σ K) :
    pderiv i (signShift ε p) = signShift ε (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [signShift]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, map_add, pderiv_mul, hp]
    rcases eq_or_ne j i with rfl | hj
    · simp [signShift]
    · simp [signShift, pderiv_X_of_ne hj]

variable [CharZero K] {c : σ → K} (ε : σ → ℤˣ)

/-- The Gaussian shift multiplies the shifted series by a constant exponential and a linear one. -/
theorem gaussShift_apply (R : PowerSeries (MvPolynomial σ K)) :
    gaussShift c ε R =
      PowerSeries.map MvPolynomial.C
          (PowerSeries.rescale (-∑ x, 1 / (2 * c x)) (PowerSeries.exp K)) *
        expLinear (fun x => -((ε x : ℤ) : K) / c x) *
          PowerSeries.map (signShift ε).toRingHom R := by
  rw [← mapCoeff_signShift]
  rfl

/-- The shift is linear over the series without variables. -/
theorem gaussShift_C_mul (r : K) (R : PowerSeries (MvPolynomial σ K)) :
    gaussShift c ε (PowerSeries.C (MvPolynomial.C r) * R) =
      PowerSeries.C (MvPolynomial.C r) * gaussShift c ε R := by
  simp only [gaussShift_apply, map_mul, PowerSeries.map_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, show signShift ε (MvPolynomial.C r) = MvPolynomial.C r from aeval_C _ _]
  ring

/-- The shift commutes with powers of `ħ`. -/
theorem gaussShift_X_pow_mul (k : ℕ) (R : PowerSeries (MvPolynomial σ K)) :
    gaussShift c ε (PowerSeries.X ^ k * R) = PowerSeries.X ^ k * gaussShift c ε R := by
  simp only [gaussShift_apply, map_mul, map_pow, PowerSeries.map_X]
  ring

/-- The Gaussian shift preserves summability. -/
theorem IsSummable.gaussShift {R : PowerSeries (MvPolynomial σ K)} (h : IsSummable R) :
    IsSummable (gaussShift c ε R) := by
  rw [gaussShift_apply, ← mapCoeff_signShift]
  refine IsSummable.expType_mul (isSummable_iff.2 ⟨?_, ?_⟩)
    ((isExpType_map_C _).mul (isExpType_expLinear _))
  · simpa using (isSummable_iff.1 h).1.mapCoeff (j := 0) fun p e he => by
      simpa using degree_le_of_coeff_signShift ε p e he
  · exact (isSummable_iff.1 h).2.mapCoeff fun p e he => degree_le_of_coeff_signShift ε p e he

omit [CharZero K] [Fintype σ] in
/-- The monomials that have moments. -/
theorem isSummable_monomial {d : ℕ} {p : MvPolynomial σ K}
    (hp : ∀ e, p.coeff e ≠ 0 → e.degree ≤ 2 * d) : IsSummable (PowerSeries.monomial d p) := by
  classical
  have key : ∀ n e, (PowerSeries.coeff n (PowerSeries.monomial d p)).coeff e ≠ 0 →
      n = d ∧ e.degree ≤ 2 * d := fun n e he => by
    rw [PowerSeries.coeff_monomial] at he
    split_ifs at he with hn
    · exact ⟨hn, hp e he⟩
    · exact absurd (by simp) he
  refine ⟨fun n e he => ?_, fun N => ⟨2 * d, fun e he => (key _ e he).2⟩⟩
  obtain ⟨rfl, h⟩ := key n e he
  exact h

/-- The derivative of a shifted series. -/
theorem mapCoeff_pderiv_gaussShift (i : σ) (R : PowerSeries (MvPolynomial σ K)) :
    mapCoeff (pderiv i).toLinearMap (gaussShift c ε R) =
      PowerSeries.C (MvPolynomial.C (-((ε i : ℤ) : K) / c i)) *
          (PowerSeries.X * gaussShift c ε R) +
        gaussShift c ε (mapCoeff (pderiv i).toLinearMap R) := by
  classical
  have hlin : pderiv i (∑ x, MvPolynomial.C (-((ε x : ℤ) : K) / c x) * MvPolynomial.X x) =
      MvPolynomial.C (-((ε i : ℤ) : K) / c i) := by
    rw [map_sum, sum_eq_single i (fun x _ hx => by simp [pderiv_X_of_ne hx])
      fun h => absurd (mem_univ i) h]
    simp
  have hcomm : mapCoeff (pderiv i).toLinearMap (PowerSeries.map (signShift ε).toRingHom R) =
      PowerSeries.map (signShift ε).toRingHom (mapCoeff (pderiv i).toLinearMap R) := by
    ext1 d
    simp [pderiv_signShift]
  simp only [gaussShift_apply, mapCoeff_pderiv_mul, mapCoeff_pderiv_map_C, hcomm]
  rw [expLinear, mapCoeff_pderiv_rescale_exp, hlin]
  ring

/-- The moments of a power of `ħ` do not change. -/
theorem moments_gaussShift_monomial_zero (hc : ∀ x, c x ≠ 0) (d : ℕ) (a : K) :
    moments c (gaussShift c ε (PowerSeries.monomial d (MvPolynomial.C a))) =
      moments c (PowerSeries.monomial d (MvPolynomial.C a)) := by
  have h1 : IsSummable (1 : PowerSeries (MvPolynomial σ K)) := isExpType_one.isSummable
  have hm : PowerSeries.monomial d (MvPolynomial.C a : MvPolynomial σ K) =
      PowerSeries.X ^ d * (PowerSeries.C (MvPolynomial.C a) * 1) := by
    rw [mul_one]
    ext1 n
    simp [PowerSeries.coeff_monomial]
  have hexp : moments c (gaussShift c ε (1 : PowerSeries (MvPolynomial σ K))) = 1 := by
    rw [gaussShift_apply, map_one, mul_one, moments_map_C_mul (isExpType_expLinear _).isSummable,
      moments_expLinear, PowerSeries.exp_mul_exp_eq_exp_add]
    have : (-∑ x, 1 / (2 * c x)) + ∑ x, c x * (-((ε x : ℤ) : K) / c x) ^ 2 / 2 = 0 := by
      rw [neg_add_eq_zero]
      refine sum_congr rfl fun x _ => ?_
      have := hc x
      rcases Int.units_eq_one_or (ε x) with h | h <;> rw [h] <;> push_cast <;> field_simp
    rw [this]
    simp
  have hone : moments c (1 : PowerSeries (MvPolynomial σ K)) = 1 := by
    simpa [expLinear_zero] using moments_expLinear c (0 : σ → K)
  rw [hm, gaussShift_X_pow_mul, gaussShift_C_mul,
    moments_X_pow_mul ((h1.gaussShift ε).C_mul a), moments_C_mul (h1.gaussShift ε), hexp,
    moments_X_pow_mul (h1.C_mul a), moments_C_mul h1, hone]

/-- The moments of a monomial do not change. -/
theorem moments_gaussShift_monomial (hc : ∀ x, c x ≠ 0) (n : ℕ) :
    ∀ (d : ℕ) (e : σ →₀ ℕ) (a : K), e.degree = n → n ≤ 2 * d →
      moments c (gaussShift c ε (PowerSeries.monomial d (MvPolynomial.monomial e a))) =
        moments c (PowerSeries.monomial d (MvPolynomial.monomial e a)) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d e a hn hd
  rcases eq_or_ne e 0 with rfl | he
  · exact moments_gaussShift_monomial_zero ε hc d a
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 he
  obtain ⟨e', rfl⟩ : ∃ e', e = Finsupp.single i 1 + e' :=
    ⟨e - Finsupp.single i 1, (add_tsub_cancel_of_le (Finsupp.single_le_iff.2
      (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)))).symm⟩
  have hn' : e'.degree + 1 = n := by
    rw [← hn, map_add, Finsupp.degree_single, add_comm]
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  set u : PowerSeries (MvPolynomial σ K) := PowerSeries.monomial d' (MvPolynomial.monomial e' a)
  have hu : PowerSeries.monomial (d' + 1) (MvPolynomial.monomial (Finsupp.single i 1 + e') a) =
      PowerSeries.X * (PowerSeries.C (MvPolynomial.X i) * u) := by
    ext1 m
    rcases m with _ | m
    · simp [PowerSeries.coeff_monomial]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
      simp only [u, PowerSeries.coeff_monomial, Nat.add_right_cancel_iff, mul_ite, mul_zero,
        MvPolynomial.X, monomial_mul, one_mul]
  have hXu : PowerSeries.X * u = PowerSeries.monomial (d' + 1) (MvPolynomial.monomial e' a) := by
    ext1 m
    rcases m with _ | m
    · simp [PowerSeries.coeff_monomial]
    · simp [u, PowerSeries.coeff_monomial]
  have hdu : mapCoeff (pderiv i).toLinearMap u =
      PowerSeries.monomial d' (MvPolynomial.monomial (e' - Finsupp.single i 1) (a * e' i)) := by
    rw [mapCoeff_monomial, Derivation.coeFn_coe, pderiv_monomial]
  have hdeg : e' i ≠ 0 → (e' - Finsupp.single i 1).degree + 2 = n := fun h => by
    rw [← hn', ← tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h)),
      map_add, Finsupp.degree_single, add_tsub_cancel_right]
  have hXu' : IsSummable (PowerSeries.X * u) := by
    rw [hXu]
    exact isSummable_monomial fun m hm => by
      rw [MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with h
      · subst h; omega
      · exact absurd rfl hm
  have hdu' : IsSummable (mapCoeff (pderiv i).toLinearMap u) := by
    rw [hdu]
    refine isSummable_monomial fun m hm => ?_
    rw [MvPolynomial.coeff_monomial] at hm
    split_ifs at hm with h
    · have := hdeg fun h0 => hm (by simp [h0])
      subst h
      omega
    · exact absurd rfl hm
  have ih₁ : moments c (gaussShift c ε (PowerSeries.X * u)) = moments c (PowerSeries.X * u) := by
    rw [hXu]
    exact ih _ (by omega) _ _ _ rfl (by omega)
  have ih₂ : moments c (gaussShift c ε (mapCoeff (pderiv i).toLinearMap u)) =
      moments c (mapCoeff (pderiv i).toLinearMap u) := by
    rw [hdu]
    rcases eq_or_ne (e' i) 0 with h0 | h0
    · simp [h0]
    · have := hdeg h0
      exact ih _ (by omega) _ _ _ rfl (by omega)
  have hX : PowerSeries.map (signShift ε).toRingHom (PowerSeries.X * (PowerSeries.C (MvPolynomial.X i) * u)) =
      PowerSeries.X * (PowerSeries.C (MvPolynomial.X i) * PowerSeries.map (signShift ε).toRingHom u) +
        PowerSeries.C (MvPolynomial.C ((ε i : ℤ) : K)) *
          (PowerSeries.X * PowerSeries.map (signShift ε).toRingHom u) := by
    simp only [map_mul, PowerSeries.map_X, PowerSeries.map_C, signShift, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_X, map_add]
    ring
  have hshift : gaussShift c ε (PowerSeries.X * (PowerSeries.C (MvPolynomial.X i) * u)) =
      PowerSeries.X * (PowerSeries.C (MvPolynomial.X i) * gaussShift c ε u) +
        PowerSeries.C (MvPolynomial.C ((ε i : ℤ) : K)) * gaussShift c ε (PowerSeries.X * u) := by
    rw [gaussShift_apply, hX, gaussShift_apply, gaussShift_apply, map_mul, PowerSeries.map_X]
    ring
  have hsum₁ := (hXu'.gaussShift (c := c) ε)
  have hsum₂ := (hdu'.gaussShift (c := c) ε)
  have hXT : IsSummable (PowerSeries.X * (PowerSeries.C (MvPolynomial.X i) * gaussShift c ε u)) := by
    have h : PowerSeries.X * (PowerSeries.C (MvPolynomial.X i) * gaussShift c ε u) =
        gaussShift c ε (PowerSeries.X * (PowerSeries.C (MvPolynomial.X i) * u)) +
          PowerSeries.C (MvPolynomial.C (-((ε i : ℤ) : K))) *
            gaussShift c ε (PowerSeries.X * u) := by
      rw [hshift, map_neg, map_neg]
      ring
    rw [h]
    refine ((IsSummable.gaussShift ε ?_)).add (hsum₁.C_mul _)
    rw [← hu]
    exact isSummable_monomial fun m hm => by
      rw [MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with h
      · subst h; omega
      · exact absurd rfl hm
  have hstein : moments c (PowerSeries.X * (PowerSeries.C (MvPolynomial.X i) * gaussShift c ε u)) =
      PowerSeries.C (c i) * (PowerSeries.C (-((ε i : ℤ) : K) / c i) * moments c (PowerSeries.X * u) +
        moments c (mapCoeff (pderiv i).toLinearMap u)) := by
    rw [moments_X_mul_C_X_mul, mapCoeff_pderiv_gaussShift]
    have hT : PowerSeries.X * gaussShift c ε u = gaussShift c ε (PowerSeries.X * u) := by
      simpa using (gaussShift_X_pow_mul ε 1 u).symm
    rw [hT, moments_add (hsum₁.C_mul _) hsum₂, moments_C_mul hsum₁, ih₁, ih₂]
  rw [hu, hshift, moments_add hXT (hsum₁.C_mul _), moments_C_mul hsum₁, ih₁, hstein,
    moments_X_mul_C_X_mul, mul_add, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ (hc i), map_neg]
  ring

/-- **Shift invariance**: the twisted shift keeps the moments. -/
theorem moments_gaussShift (hc : ∀ x, c x ≠ 0) {S : PowerSeries (MvPolynomial σ K)}
    (hS : IsSummable S) : moments c (gaussShift c ε S) = moments c S := by
  classical
  ext N
  obtain ⟨D, hD⟩ := (isSummable_iff.1 hS).2 (2 * N + 1)
  set B := N + D + 1
  set S₀ := ∑ d ∈ range B, PowerSeries.monomial d (PowerSeries.coeff d S) with hS₀
  have hrest : HasDegreeLE (-(2 * N + 2) : ℤ) (S - S₀) := fun d e he => by
    rw [map_sub, hS₀, map_sum] at he
    simp only [PowerSeries.coeff_monomial, sum_ite_eq, mem_range] at he
    split_ifs at he with hd
    · simp at he
    · rw [sub_zero] at he
      by_contra hlt
      have := hD d e he (by omega)
      omega
  have hterm : ∀ d ∈ range B, IsSummable (PowerSeries.monomial d (PowerSeries.coeff d S)) :=
    fun d _ => isSummable_monomial (hS.1 d)
  have hM : moments c (gaussShift c ε S₀) = moments c S₀ := by
    rw [hS₀, map_sum, moments_sum (fun d hd => (hterm d hd).gaussShift ε), moments_sum hterm]
    refine sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.as_sum (PowerSeries.coeff d S), map_sum, map_sum]
    have hmon : ∀ e ∈ (PowerSeries.coeff d S).support,
        IsSummable (PowerSeries.monomial d
          (MvPolynomial.monomial e ((PowerSeries.coeff d S).coeff e))) := fun e he =>
      isSummable_monomial fun m hm => by
        rw [MvPolynomial.coeff_monomial] at hm
        split_ifs at hm with h
        · subst h; exact hS.1 d e (MvPolynomial.mem_support_iff.1 he)
        · exact absurd rfl hm
    rw [moments_sum (fun e he => (hmon e he).gaussShift ε), moments_sum hmon]
    exact sum_congr rfl fun e he => moments_gaussShift_monomial ε hc _ d e _ rfl
      (hS.1 d e (MvPolynomial.mem_support_iff.1 he))
  have hT : HasDegreeLE (-(2 * N + 2) : ℤ) (gaussShift c ε (S - S₀)) := by
    rw [gaussShift_apply, ← mapCoeff_signShift]
    have hP : HasDegreeLE 0 (PowerSeries.map MvPolynomial.C
        (PowerSeries.rescale (-∑ x, 1 / (2 * c x)) (PowerSeries.exp K)) *
          expLinear fun x => -((ε x : ℤ) : K) / c x) := fun d e he => by
      have := ((isExpType_map_C _).mul (isExpType_expLinear _)) d e he
      omega
    simpa using hP.mul (hrest.mapCoeff (j := 0) (φ := (signShift ε).toLinearMap) fun p e he => by
      simpa using degree_le_of_coeff_signShift ε p e he)
  have key : ∀ (A B : PowerSeries (MvPolynomial σ K)), HasDegreeLE (-(2 * N + 2) : ℤ) B →
      PowerSeries.coeff N (moments c (A + B)) = PowerSeries.coeff N (moments c A) := fun A B hB => by
    simp only [moments, PowerSeries.coeff_mk]
    refine finsum_congr fun e => ?_
    rw [map_add, MvPolynomial.coeff_add]
    have : (PowerSeries.coeff (N + e.degree / 2) B).coeff e = 0 := by
      by_contra h
      have := hB _ _ h
      omega
    rw [this, add_zero]
  have h1 := key (gaussShift c ε S₀) _ hT
  have h2 := key S₀ _ hrest
  rw [← map_add, add_sub_cancel] at h1
  rw [add_sub_cancel] at h2
  rw [h1, h2, hM]

end FormalGauss

end
