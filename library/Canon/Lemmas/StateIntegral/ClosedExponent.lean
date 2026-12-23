import Canon.Lemmas.Dilogarithm.Deriv
import Canon.StateIntegral.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The closed exponent of the quantum dilogarithm at a rational point

The exponential of `closedExponent M N x` is the product of dilogarithm, logarithm and cyclic
dilogarithms that evaluates the quantum dilogarithm at `b ^ 2 = M / N`; here its derivative is
computed and brought to the finite sums over `k` that come from residues.

## Main results

* `StateIntegral.exp_closedExponent`
* `StateIntegral.exists_hasDerivAt_closedExponent`
-/

noncomputable section

open Complex Finset

namespace StateIntegral

/-- A sum over a root of unity's powers weighted by their exponents. -/
theorem sum_natCast_mul_pow_of_isPrimitiveRoot {K : ℕ} {r : ℂ} (hr : r ^ K = 1) (hr1 : r ≠ 1) :
    (∑ j ∈ range K, (j : ℂ) * r ^ j) = K / (r - 1) := by
  have h1 : r - 1 ≠ 0 := sub_ne_zero.2 hr1
  have key : ∀ n : ℕ, (r - 1) * (∑ j ∈ range n, (j : ℂ) * r ^ j) =
      (n : ℂ) * r ^ n - r * ∑ j ∈ range n, r ^ j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, sum_range_succ, mul_add, ih]; push_cast; ring
  rw [eq_div_iff h1, mul_comm, key, geom_sum_eq hr1, hr]
  simp

/-- The finite partial-fraction identity behind the logarithmic derivative of the cyclic
dilogarithm. -/
theorem sum_pow_div_one_sub_pow {K : ℕ} (hK : 0 < K) {η : ℂ} (hη : IsPrimitiveRoot η K) {u : ℂ}
    (hu : ∀ j ∈ range K, 1 - η ^ j * u ≠ 0) :
    (∑ k ∈ Ico 1 K, u ^ k / (1 - η ^ k)) =
      (1 - u ^ K) / K * ∑ j ∈ range K, (((K : ℂ) - 1) / 2 - j) / (1 - η ^ j * u) := by
  have hK' : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hdiv : ∀ j ∈ range K, (1 - u ^ K) / (1 - η ^ j * u) = ∑ m ∈ range K, (η ^ j * u) ^ m := by
    intro j hj
    rw [div_eq_iff (hu j hj)]
    have := geom_sum_mul_neg (η ^ j * u) K
    rw [this, mul_pow, ← pow_mul, mul_comm j K, pow_mul, hη.pow_eq_one, one_pow, one_mul]
  have hinner : ∀ m ∈ range K, (∑ j ∈ range K, (((K : ℂ) - 1) / 2 - j) * η ^ (j * m)) =
      if m = 0 then 0 else K / (1 - η ^ m) := by
    intro m hm
    split_ifs with h
    · subst h
      have hg : ∀ n : ℕ, 2 * ∑ j ∈ range n, (j : ℂ) = n * ((n : ℂ) - 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
      simp only [mul_zero, pow_zero, mul_one, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      linear_combination (-1 / 2 : ℂ) * hg K
    · have hne : η ^ m ≠ 1 := hη.pow_ne_one_of_pos_of_lt h (mem_range.1 hm)
      have hpow : (η ^ m) ^ K = 1 := by rw [← pow_mul, mul_comm, pow_mul, hη.pow_eq_one, one_pow]
      simp only [sub_mul, sum_sub_distrib, mul_comm _ m, pow_mul]
      rw [← mul_sum, geom_sum_eq hne, hpow, sub_self, zero_div, mul_zero, zero_sub,
        sum_natCast_mul_pow_of_isPrimitiveRoot hpow hne, ← neg_sub (1 : ℂ), div_neg, neg_neg]
  symm
  calc (1 - u ^ K) / K * ∑ j ∈ range K, (((K : ℂ) - 1) / 2 - j) / (1 - η ^ j * u)
      = (∑ j ∈ range K, (((K : ℂ) - 1) / 2 - j) * ((1 - u ^ K) / (1 - η ^ j * u))) / K := by
        rw [sum_div, mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ = (∑ m ∈ range K, u ^ m * ∑ j ∈ range K, (((K : ℂ) - 1) / 2 - j) * η ^ (j * m)) / K := by
        congr 1
        rw [sum_congr rfl fun j hj => by rw [hdiv j hj]]
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun m _ => sum_congr rfl fun j _ => by rw [mul_pow, ← pow_mul]; ring
    _ = ∑ k ∈ Ico 1 K, u ^ k / (1 - η ^ k) := by
        rw [sum_congr rfl fun m hm => by rw [hinner m hm], range_eq_Ico,
          sum_eq_sum_Ico_succ_bot hK, if_pos rfl, mul_zero, zero_add, sum_div]
        refine sum_congr rfl fun k hk => ?_
        rw [if_neg (by have := (mem_Ico.1 hk).1; omega)]
        field_simp

/-- The residue sum of one of the two families as a logarithmic derivative. -/
theorem two_div_mul_sum_pow_div_one_sub_pow {K : ℕ} (hK : 0 < K) {ζ η : ℂ}
    (hη : IsPrimitiveRoot η K) (hζη : ζ * η = 1) {u y : ℂ} (huy : u * y = 1)
    (hu : ∀ j ∈ range K, 1 - η ^ j * u ≠ 0) :
    2 / K * (∑ k ∈ Ico 1 K, u ^ k / (1 - η ^ k)) =
      2 * (1 - u ^ K) * (∑ j ∈ Ico 1 K, (j : ℂ) / K ^ 2 * (ζ ^ j * y / (1 - ζ ^ j * y))) +
        ((K : ℂ) - 1) / K := by
  have hK' : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hterm : ∀ j ∈ range K, ζ ^ j * y / (1 - ζ ^ j * y) = -(1 / (1 - η ^ j * u)) := by
    intro j hj
    have h1 : ζ ^ j * y * (η ^ j * u) = 1 := by
      rw [mul_mul_mul_comm, ← mul_pow, hζη, one_pow, one_mul, mul_comm, huy]
    have h0 : ζ ^ j * y ≠ 0 := left_ne_zero_of_mul_eq_one h1
    have h2 : 1 - ζ ^ j * y = -(ζ ^ j * y) * (1 - η ^ j * u) := by linear_combination -h1
    rw [h2, neg_mul, div_neg, div_mul_cancel_left₀ h0, one_div]
  have hsum1 : (1 - u ^ K) * (∑ j ∈ range K, 1 / (1 - η ^ j * u)) = K := by
    have hsum : ∀ j ∈ range K, (1 - u ^ K) * (1 / (1 - η ^ j * u)) =
        ∑ m ∈ range K, (η ^ j * u) ^ m := by
      intro j hj
      rw [mul_one_div, div_eq_iff (hu j hj), geom_sum_mul_neg, mul_pow, ← pow_mul, mul_comm j K,
        pow_mul, hη.pow_eq_one, one_pow, one_mul]
    rw [mul_sum, sum_congr rfl hsum, sum_comm, range_eq_Ico, sum_eq_sum_Ico_succ_bot hK]
    simp only [pow_zero, sum_const, card_range, nsmul_eq_mul, mul_one, ← range_eq_Ico]
    rw [sum_eq_zero, add_zero]
    intro m hm
    rw [sum_congr rfl fun x _ => by rw [mul_pow, ← pow_mul, mul_comm x m, pow_mul], ← sum_mul,
      geom_sum_eq (hη.pow_ne_one_of_pos_of_lt (by
      have := (mem_Ico.1 hm).1; omega) (mem_Ico.1 hm).2), ← pow_mul, mul_comm m K, pow_mul,
      hη.pow_eq_one, one_pow, sub_self, zero_div, zero_mul]
  have hrange : (∑ j ∈ Ico 1 K, (j : ℂ) / K ^ 2 * (ζ ^ j * y / (1 - ζ ^ j * y))) =
      ∑ j ∈ range K, (j : ℂ) / K ^ 2 * -(1 / (1 - η ^ j * u)) := by
    conv_rhs => rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hK, Nat.cast_zero, zero_div, zero_mul,
      zero_add]
    exact sum_congr rfl fun j hj => by rw [hterm j (mem_range.2 (mem_Ico.1 hj).2)]
  rw [sum_pow_div_one_sub_pow hK hη hu, hrange]
  have hsplit : (∑ j ∈ range K, (((K : ℂ) - 1) / 2 - j) / (1 - η ^ j * u)) =
      ((K : ℂ) - 1) / 2 * (∑ j ∈ range K, 1 / (1 - η ^ j * u)) +
        K ^ 2 * ∑ j ∈ range K, (j : ℂ) / K ^ 2 * -(1 / (1 - η ^ j * u)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by field_simp; ring
  rw [hsplit]
  field_simp
  linear_combination ((K : ℂ) - 1) * hsum1

/-- The variable `v = (-1) ^ (M + N) exp (-x)`. -/
def dualVar (M N : ℕ) (x : ℂ) : ℂ :=
  (-1) ^ (M + N) * exp (-x)

/-- The variable `y_M = -exp (πiN / M) exp (-x / M)`; that of `N` is `rootVar N M x`. -/
def rootVar (M N : ℕ) (x : ℂ) : ℂ :=
  -exp (Real.pi * I * N / M) * exp (-x / M)

/-- The exponent of the closed form of the quantum dilogarithm at `b ^ 2 = M / N`, as a function
of `x = 2π√(MN) z` with `Re x > 0`. -/
def closedExponent (M N : ℕ) (x : ℂ) : ℂ :=
  Real.pi * I * ((M : ℂ) ^ 2 + (N : ℂ) ^ 2) / (12 * M * N) + I * x ^ 2 / (4 * Real.pi * M * N) +
    I / (2 * Real.pi * M * N) * (x * log (1 - dualVar M N x) - dilog (dualVar M N x)) +
    log (1 - dualVar M N x) * (((M : ℂ) + N) / (2 * M * N) - 1) +
    (∑ j ∈ Ico 1 M, log (1 - rootOfUnity N M ^ j * rootVar M N x) * ((j : ℂ) / M)) +
    ∑ j ∈ Ico 1 N, log (1 - rootOfUnity M N ^ j * rootVar N M x) * ((j : ℂ) / N)

/-- The dual variable has absolute value `exp (-Re x)`. -/
theorem norm_dualVar (M N : ℕ) (x : ℂ) : ‖dualVar M N x‖ = Real.exp (-x.re) := by
  simp [dualVar, norm_exp]

/-- The root variable has absolute value `exp (-Re x / M)`. -/
theorem norm_rootVar (M N : ℕ) (x : ℂ) : ‖rootVar M N x‖ = Real.exp (-x.re / M) := by
  simp [rootVar, norm_exp, div_natCast_re]

/-- The root of unity has absolute value one. -/
theorem norm_rootOfUnity (M N : ℕ) : ‖rootOfUnity M N‖ = 1 := by
  simp [rootOfUnity, norm_exp, div_natCast_re]

/-- The dual variable lies in the open unit disc for `Re x > 0`. -/
theorem norm_dualVar_lt_one {M N : ℕ} {x : ℂ} (hx : 0 < x.re) : ‖dualVar M N x‖ < 1 := by
  rw [norm_dualVar, Real.exp_lt_one_iff]
  linarith

/-- The root variable lies in the open unit disc for `Re x > 0`. -/
theorem norm_rootVar_lt_one {M N : ℕ} (hM : 0 < M) {x : ℂ} (hx : 0 < x.re) :
    ‖rootVar M N x‖ < 1 := by
  rw [norm_rootVar, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by linarith) (Nat.cast_pos.2 hM)

/-- One minus a number of the open unit disc lies in the slit plane. -/
theorem one_sub_mem_slitPlane_of_norm_lt_one {v : ℂ} (hv : ‖v‖ < 1) : 1 - v ∈ slitPlane := by
  refine mem_slitPlane_iff.2 (Or.inl ?_)
  have := (re_le_norm v).trans_lt hv
  simp
  linarith

/-- The rotated root variables lie in the open unit disc for `Re x > 0`. -/
theorem norm_rootOfUnity_pow_mul_rootVar_lt_one {M N : ℕ} (hM : 0 < M) {x : ℂ} (hx : 0 < x.re)
    (j : ℕ) : ‖rootOfUnity N M ^ j * rootVar M N x‖ < 1 := by
  simpa [norm_rootOfUnity] using norm_rootVar_lt_one (N := N) hM hx

/-- The exponential of the closed exponent is the product of powers and cyclic dilogarithms. -/
theorem exp_closedExponent {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {x : ℂ} (hx : 0 < x.re) :
    exp (closedExponent M N x) =
      exp (Real.pi * I * ((M : ℂ) ^ 2 + (N : ℂ) ^ 2) / (12 * M * N) +
          I * x ^ 2 / (4 * Real.pi * M * N) +
          I / (2 * Real.pi * M * N) * (x * log (1 - dualVar M N x) - dilog (dualVar M N x))) *
        (1 - dualVar M N x) ^ (((M : ℂ) + N) / (2 * M * N) - 1) *
        cyclicDilog M (rootVar M N x) (rootOfUnity N M) *
        cyclicDilog N (rootVar N M x) (rootOfUnity M N) := by
  rw [closedExponent, exp_add, exp_add, exp_add, exp_sum, exp_sum,
    cpow_def_of_ne_zero (slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one
      (norm_dualVar_lt_one hx)))]
  simp only [cyclicDilog]
  congr 1
  · congr 1
    exact prod_congr rfl fun j _ => (cpow_def_of_ne_zero (slitPlane_ne_zero
      (one_sub_mem_slitPlane_of_norm_lt_one
        (norm_rootOfUnity_pow_mul_rootVar_lt_one hM hx j))) _).symm
  · exact prod_congr rfl fun j _ => (cpow_def_of_ne_zero (slitPlane_ne_zero
      (one_sub_mem_slitPlane_of_norm_lt_one
        (norm_rootOfUnity_pow_mul_rootVar_lt_one hN hx j))) _).symm

/-- The derivative of the weighted sum of logarithms over the roots. -/
private theorem hasDerivAt_rootSum {M N : ℕ} (hM : 0 < M) {x : ℂ} (hx : 0 < x.re) :
    HasDerivAt
      (fun x => ∑ j ∈ Ico 1 M, log (1 - rootOfUnity N M ^ j * rootVar M N x) * ((j : ℂ) / M))
      (∑ j ∈ Ico 1 M, (j : ℂ) / M ^ 2 *
        (rootOfUnity N M ^ j * rootVar M N x / (1 - rootOfUnity N M ^ j * rootVar M N x))) x := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hs := one_sub_mem_slitPlane_of_norm_lt_one
    (norm_rootOfUnity_pow_mul_rootVar_lt_one (N := N) hM hx j)
  have hy : HasDerivAt (rootVar M N) (rootVar M N x * (-1 / M)) x := by
    refine (((hasDerivAt_id x).neg.div_const (M : ℂ)).cexp.const_mul
      (-exp (Real.pi * I * N / M))).congr_deriv ?_
    simp [rootVar]
    ring
  refine (((hy.const_mul (rootOfUnity N M ^ j)).const_sub 1).clog hs).mul_const ((j : ℂ) / M)
    |>.congr_deriv ?_
  ring

/-- Properties of the residue variable used for the closed exponent. -/
private theorem residueVar_props {M N : ℕ} (hM : 0 < M) (hMN : M.Coprime N) {x : ℂ}
    (hx : 0 < x.re) :
    let u : ℂ := -exp (-(Real.pi * I * N / M)) * exp (x / M)
    let η : ℂ := exp (-(2 * Real.pi * I * N / M))
    IsPrimitiveRoot η M ∧ rootOfUnity N M * η = 1 ∧ u * rootVar M N x = 1 ∧
      (∀ j ∈ range M, 1 - η ^ j * u ≠ 0) ∧ u ^ M = (-1) ^ (M + N) * exp x := by
  intro u η
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hζη : rootOfUnity N M * η = 1 := by
    rw [rootOfUnity, ← exp_add, add_neg_cancel, exp_zero]
  have hζ : IsPrimitiveRoot (rootOfUnity N M) M := by
    have := isPrimitiveRoot_exp_of_coprime N M hM.ne' hMN.symm
    rwa [rootOfUnity, show 2 * (Real.pi : ℂ) * I * N / M = 2 * Real.pi * I * ((N : ℂ) / M) by ring]
  have huy : u * rootVar M N x = 1 := by
    simp only [u, rootVar]
    rw [mul_mul_mul_comm, neg_mul_neg, ← exp_add, ← exp_add, ← exp_add,
      show -(Real.pi * I * N / M) + Real.pi * I * N / M + (x / M + -x / M) = 0 by ring, exp_zero]
  refine ⟨inv_eq_of_mul_eq_one_right hζη ▸ hζ.inv, hζη, huy, fun j _ h => ?_, ?_⟩
  · have h1 : η ^ j * u = 1 := (sub_eq_zero.1 h).symm
    have h2 : rootOfUnity N M ^ j * rootVar M N x = 1 := by
      have h3 : rootOfUnity N M ^ j * rootVar M N x * (η ^ j * u) = 1 := by
        rw [mul_mul_mul_comm, ← mul_pow, hζη, one_pow, one_mul, mul_comm, huy]
      rwa [h1, mul_one] at h3
    have h4 := norm_rootOfUnity_pow_mul_rootVar_lt_one (N := N) hM hx j
    rw [h2, norm_one] at h4
    exact lt_irrefl _ h4
  · simp only [u]
    rw [mul_pow, neg_pow, ← exp_nat_mul, ← exp_nat_mul, mul_neg, mul_div_cancel₀ _ hM',
      mul_div_cancel₀ _ hM', exp_neg, show (Real.pi : ℂ) * I * N = N * (Real.pi * I) by ring,
      exp_nat_mul, exp_pi_mul_I, pow_add]
    rw [show ((-1 : ℂ) ^ N)⁻¹ = (-1) ^ N from
      inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; simp)]

/-- **The derivative of the closed exponent**, multiplied by `1 - ε exp x`, is half the sum of
the residues of the Fourier integral of the reciprocal of two hyperbolic sines at `ξ = x / π`. -/
theorem exists_hasDerivAt_closedExponent {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    {x : ℂ} (hx : 0 < x.re) :
    ∃ D : ℂ, HasDerivAt (closedExponent M N) D x ∧
      (1 - (-1) ^ (M + N) * exp x) * D = 1 / 2 *
        (2 / M * (∑ k ∈ Ico 1 M, (-exp (-(Real.pi * I * N / M)) * exp (x / M)) ^ k /
              (1 - exp (-(2 * Real.pi * I * N / M)) ^ k)) +
          2 / N * (∑ l ∈ Ico 1 N, (-exp (-(Real.pi * I * M / N)) * exp (x / N)) ^ l /
              (1 - exp (-(2 * Real.pi * I * M / N)) ^ l)) +
          -I * (x / Real.pi) * ((-1) ^ (M + N) * exp x) / (M * N)) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set v := dualVar M N x with hv
  have hvne : v ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (exp_ne_zero _)
  have hvs : 1 - v ∈ slitPlane := one_sub_mem_slitPlane_of_norm_lt_one (norm_dualVar_lt_one hx)
  have hv1 : 1 - v ≠ 0 := slitPlane_ne_zero hvs
  have hdv : HasDerivAt (dualVar M N) (-v) x := by
    refine ((hasDerivAt_id x).neg.cexp.const_mul ((-1 : ℂ) ^ (M + N))).congr_deriv ?_
    simp [hv, dualVar]
  have hlog := (hdv.const_sub 1).clog hvs
  have hli := (hasDerivAt_dilog_of_one_sub_mem_slitPlane hvne hvs).comp x hdv
  have hquad : HasDerivAt
      (fun x : ℂ => Real.pi * I * ((M : ℂ) ^ 2 + (N : ℂ) ^ 2) / (12 * M * N) +
        I * x ^ 2 / (4 * Real.pi * M * N)) (I * x / (2 * Real.pi * M * N)) x := by
    refine (((((hasDerivAt_id x).pow 2).const_mul I).div_const
      (4 * (Real.pi : ℂ) * M * N)).const_add _).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  refine ⟨_, ((((hquad.add ((((hasDerivAt_id x).mul hlog).sub hli).const_mul
    (I / (2 * Real.pi * M * N)))).add (hlog.mul_const (((M : ℂ) + N) / (2 * M * N) - 1))).add
    (hasDerivAt_rootSum (N := N) hM hx)).add (hasDerivAt_rootSum (N := M) hN hx)), ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := residueVar_props hM hMN hx
  obtain ⟨k1, k2, k3, k4, k5⟩ := residueVar_props hN hMN.symm hx
  rw [two_div_mul_sum_pow_div_one_sub_pow hM h1 h2 h3 h4,
    two_div_mul_sum_pow_div_one_sub_pow hN k1 k2 k3 k4, h5, k5, add_comm N M]
  have he : (-1 : ℂ) ^ (M + N) * exp x * v = 1 := by
    rw [hv, dualVar, mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, ← exp_add,
      add_neg_cancel, exp_zero]
  generalize (∑ j ∈ Ico 1 M, (j : ℂ) / M ^ 2 *
    (rootOfUnity N M ^ j * rootVar M N x / (1 - rootOfUnity N M ^ j * rootVar M N x))) = SM
  generalize (∑ j ∈ Ico 1 N, (j : ℂ) / N ^ 2 *
    (rootOfUnity M N ^ j * rootVar N M x / (1 - rootOfUnity M N ^ j * rootVar N M x))) = SN
  rw [show (-1 : ℂ) ^ (M + N) * exp x = v⁻¹ from eq_inv_of_mul_eq_one_left he]
  simp only [id, ← hv]
  field_simp
  ring

end StateIntegral

end
