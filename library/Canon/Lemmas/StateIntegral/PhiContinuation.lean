import Canon.Lemmas.StateIntegral.RationalPhi
import Canon.Lemmas.StateIntegral.Summand
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Continuation of the quantum dilogarithm at a rational point

In the coordinate `X = x - iπ(M + N)`, `x = 2π√(MN) z`, the defining strip is
`-2π(M + N) < Im X < 0`.
There the quantum dilogarithm satisfies a functional equation under `X ↦ X - 2πiM`, which
continues it to `|Im X| < 2π`, where it is given by one of two closed exponents.

## Main results

* `StateIntegral.leftExponent_sub_shift`
* `StateIntegral.bandPhi_eq_shiftedPhi`
* `StateIntegral.bandPhi_eq_exp_closedExponent`
* `StateIntegral.bandPhi_eq_exp_leftExponent`
-/

noncomputable section

open Filter Topology Complex

namespace StateIntegral

/-- The coordinate `x = X + iπ(M + N)`. -/
def bandArg (M N : ℕ) (X : ℂ) : ℂ :=
  X + I * Real.pi * ((M : ℂ) + N)

/-- The shifted variable has the same real part. -/
theorem bandArg_re (M N : ℕ) (X : ℂ) : (bandArg M N X).re = X.re := by
  simp [bandArg]

/-- The shifted variable has imaginary part raised by `π (M + N)`. -/
theorem bandArg_im (M N : ℕ) (X : ℂ) : (bandArg M N X).im = X.im + Real.pi * (M + N) := by
  simp [bandArg]

/-- The quadratic part of the logarithm of the quantum dilogarithm. -/
def phiQuadratic (M N : ℕ) (x : ℂ) : ℂ :=
  Real.pi * I * ((M : ℂ) ^ 2 + (N : ℂ) ^ 2) / (12 * M * N) + I * x ^ 2 / (4 * Real.pi * M * N)

/-- The exponent of inversion at a rational point is the quadratic `phiQuadratic`. -/
theorem phiQuadratic_eq {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (x : ℂ) :
    Real.pi * I * ((ratB M N : ℂ) ^ 2 + ((ratB M N : ℂ) ^ 2)⁻¹) / 12 +
      Real.pi * I * ratPoint M N x ^ 2 = phiQuadratic M N x := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [phiQuadratic, ratPoint, div_pow, show (2 * (Real.pi : ℂ) * ratS M N) ^ 2 =
      4 * (Real.pi : ℂ) ^ 2 * ((ratS M N * ratS M N : ℝ) : ℂ) by push_cast; ring,
    ratS_mul_self, ← ofReal_pow (ratB M N), ratB_sq]
  push_cast
  field_simp

/-- The exponent of the quantum dilogarithm for `Re X ≤ 0`. -/
def leftExponent (M N : ℕ) (X : ℂ) : ℂ :=
  phiQuadratic M N (bandArg M N X) - closedExponent M N (-bandArg M N X)

/-- The closed exponent is symmetric in the two parameters. -/
theorem closedExponent_comm (M N : ℕ) : closedExponent M N = closedExponent N M := by
  funext x
  simp only [closedExponent, dualVar, add_comm N M]
  ring

/-- The left exponent is symmetric in the two parameters. -/
theorem leftExponent_comm (M N : ℕ) : leftExponent M N = leftExponent N M := by
  funext X
  simp only [leftExponent, phiQuadratic, bandArg, closedExponent_comm M N, add_comm (M : ℂ) N]
  ring

/-- Up to the sign `(-1) ^ (M + N)` the shifted variable has the same exponential. -/
theorem neg_one_pow_mul_exp_bandArg (M N : ℕ) (X : ℂ) :
    (-1 : ℂ) ^ (M + N) * exp (bandArg M N X) = exp X := by
  rw [bandArg, exp_add, show I * Real.pi * ((M : ℂ) + N) = ((M + N : ℕ) : ℂ) * (Real.pi * I) by
    push_cast; ring, exp_nat_mul, exp_pi_mul_I, mul_left_comm, ← mul_pow]
  simp

/-- The dual variable at the negated shifted variable is the exponential. -/
theorem dualVar_neg_bandArg (M N : ℕ) (X : ℂ) : dualVar M N (-bandArg M N X) = exp X := by
  rw [dualVar, neg_neg, neg_one_pow_mul_exp_bandArg]

/-- The dual variable at the shifted variable is the exponential of the negative. -/
theorem dualVar_bandArg (M N : ℕ) (X : ℂ) : dualVar M N (bandArg M N X) = exp (-X) := by
  rw [dualVar, exp_neg, exp_neg, ← neg_one_pow_mul_exp_bandArg M N X, mul_inv,
    show ((-1 : ℂ) ^ (M + N))⁻¹ = (-1) ^ (M + N) from
      inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; simp)]

/-- One minus a number of the closed unit disc other than one lies in the slit plane. -/
theorem one_sub_mem_slitPlane_of_norm_le_one {v : ℂ} (hv : ‖v‖ ≤ 1) (h1 : v ≠ 1) :
    1 - v ∈ slitPlane := by
  rcases hv.lt_or_eq with h | h
  · exact one_sub_mem_slitPlane_of_norm_lt_one h
  · have hre := re_le_norm v
    rw [h] at hre
    refine mem_slitPlane_iff.2 ?_
    rcases hre.lt_or_eq with h2 | h2
    · left; simpa using h2
    · right
      intro him
      simp only [sub_im, one_im, zero_sub, neg_eq_zero] at him
      exact h1 (Complex.ext (by simpa using h2) (by simpa using him))

/-- The root variable to the power `M` is the dual variable. -/
theorem rootVar_pow {M : ℕ} (N : ℕ) (hM : 0 < M) (x : ℂ) :
    rootVar M N x ^ M = dualVar M N x := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [rootVar, dualVar, mul_pow, neg_pow, ← exp_nat_mul, ← exp_nat_mul, mul_div_cancel₀ _ hM',
    mul_div_cancel₀ _ hM', show (Real.pi : ℂ) * I * N = N * (Real.pi * I) by ring, exp_nat_mul,
    exp_pi_mul_I, pow_add]

/-- The closed exponent is holomorphic up to the line `Re x = 0`, except where `v = 1`. -/
theorem differentiableAt_closedExponent {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    {x : ℂ} (hx : 0 ≤ x.re) (hv : dualVar M N x ≠ 1) :
    DifferentiableAt ℂ (closedExponent M N) x := by
  have hvn : ‖dualVar M N x‖ ≤ 1 := by
    rw [norm_dualVar, Real.exp_le_one_iff]; linarith
  have hs := one_sub_mem_slitPlane_of_norm_le_one hvn hv
  have hdv : DifferentiableAt ℂ (dualVar M N) x := by unfold dualVar; fun_prop
  have hsum : ∀ {K L : ℕ}, 0 < K → K.Coprime L → dualVar K L x ≠ 1 → DifferentiableAt ℂ
      (fun x => ∑ j ∈ Finset.Ico 1 K,
        log (1 - rootOfUnity L K ^ j * rootVar K L x) * ((j : ℂ) / K)) x := by
    intro K L hK hKL hv'
    refine DifferentiableAt.fun_sum fun j _ => DifferentiableAt.mul_const ?_ _
    refine DifferentiableAt.clog (by unfold rootVar; fun_prop)
      (one_sub_mem_slitPlane_of_norm_le_one ?_ fun h => hv' ?_)
    · rw [norm_mul, norm_pow, norm_rootOfUnity, one_pow, one_mul, norm_rootVar, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg K)
    · have := congrArg (· ^ K) h
      rwa [mul_pow, ← pow_mul, mul_comm j K, pow_mul,
        (isPrimitiveRoot_rootOfUnity hK hKL.symm).pow_eq_one, one_pow, one_mul, one_pow,
        rootVar_pow L hK] at this
  have hlog : DifferentiableAt ℂ (fun x => log (1 - dualVar M N x)) x := (hdv.const_sub 1).clog hs
  have hli : DifferentiableAt ℂ (fun x => dilog (dualVar M N x)) x :=
    (differentiableAt_dilog hs).comp x hdv
  have h1 : DifferentiableAt ℂ (fun x : ℂ =>
      Real.pi * I * ((M : ℂ) ^ 2 + (N : ℂ) ^ 2) / (12 * M * N) +
        I * x ^ 2 / (4 * Real.pi * M * N)) x := by fun_prop
  unfold closedExponent
  exact (((h1.add (((differentiableAt_id.mul hlog).sub hli).const_mul _)).add
    (hlog.mul_const _)).add (hsum hM hMN hv)).add
      (hsum hN hMN.symm (by rwa [dualVar, add_comm N M]))

/-- The left exponent is differentiable in the closed left half plane where `exp X ≠ 1`. -/
theorem differentiableAt_leftExponent {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    {X : ℂ} (hX : X.re ≤ 0) (h1 : exp X ≠ 1) : DifferentiableAt ℂ (leftExponent M N) X := by
  have hb : DifferentiableAt ℂ (bandArg M N) X := by unfold bandArg; fun_prop
  have hq : DifferentiableAt ℂ (fun X => phiQuadratic M N (bandArg M N X)) X := by
    unfold phiQuadratic bandArg; fun_prop
  refine hq.sub (DifferentiableAt.comp (g := closedExponent M N) X ?_ hb.neg)
  exact differentiableAt_closedExponent hM hN hMN (by simpa [bandArg_re] using hX)
    (by rwa [dualVar_neg_bandArg])

/-- The exponential is not one in the open left half plane. -/
theorem exp_ne_one_of_re_neg {X : ℂ} (hX : X.re < 0) : exp X ≠ 1 := fun h => by
  have := congrArg norm h
  rw [norm_exp, norm_one, Real.exp_eq_one_iff] at this
  exact hX.ne this

/-- The left exponent tends to zero far to the left. -/
theorem tendsto_leftExponent {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (d : ℂ) :
    Tendsto (fun r : ℝ => leftExponent M N (-(r : ℂ) + d)) atTop (𝓝 0) := by
  have h := (tendsto_closedExponent_sub hM hN (-bandArg M N d)).neg
  rw [neg_zero] at h
  refine h.congr fun r => ?_
  simp only [leftExponent, phiQuadratic, bandArg]
  rw [show -(-(r : ℂ) + d + I * Real.pi * ((M : ℂ) + N)) =
    (r : ℂ) + -(d + I * Real.pi * ((M : ℂ) + N)) by ring]
  ring

/-- A geometric sum times one minus its ratio telescopes. -/
theorem sum_Ico_pow_succ_mul_one_sub (w : ℂ) : ∀ n : ℕ,
    (∑ l ∈ Finset.Ico 1 (n + 1), w ^ l) * (1 - w) = w - w ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), add_mul,
      sum_Ico_pow_succ_mul_one_sub w n]
    ring

/-- The logarithm of the shift equation of the left exponent has derivative zero on the left. -/
theorem leftExponent_shift_hasDerivAt {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    {X : ℂ} (hX : X.re < 0) :
    HasDerivAt (fun X => leftExponent M N (X - 2 * Real.pi * I * M) - leftExponent M N X -
      log (1 - exp (X / N))) 0 X := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  set y : ℂ := -bandArg M N X with hy
  set y' : ℂ := -bandArg M N (X - 2 * Real.pi * I * M) with hy'
  have hyre : 0 < y.re := by rw [hy, neg_re, bandArg_re]; linarith
  have hyre' : 0 < y'.re := by rw [hy', neg_re, bandArg_re]; simp; linarith
  obtain ⟨D, hD, hDe⟩ := exists_hasDerivAt_closedExponent hM hN hMN hyre
  obtain ⟨D', hD', hDe'⟩ := exists_hasDerivAt_closedExponent hM hN hMN hyre'
  have hleft : ∀ {Z E : ℂ}, HasDerivAt (closedExponent M N) E (-bandArg M N Z) →
      HasDerivAt (leftExponent M N) (I * bandArg M N Z / (2 * Real.pi * M * N) + E) Z := by
    intro Z E hE
    have hb : HasDerivAt (bandArg M N) 1 Z := (hasDerivAt_id Z).add_const _
    have hq : HasDerivAt (fun Z => phiQuadratic M N (bandArg M N Z))
        (I * bandArg M N Z / (2 * Real.pi * M * N)) Z := by
      refine ((((hb.pow 2).const_mul I).div_const (4 * (Real.pi : ℂ) * M * N)).const_add
        _).congr_deriv ?_
      field_simp
      ring
    refine (hq.sub (HasDerivAt.comp (h₂ := closedExponent M N) Z hE hb.neg)).congr_deriv ?_
    ring
  have hwlt : ‖exp (X / N)‖ < 1 := by
    rw [norm_exp, Real.exp_lt_one_iff, div_natCast_re]
    exact div_neg_of_neg_of_pos hX (Nat.cast_pos.2 hN)
  have hs := one_sub_mem_slitPlane_of_norm_lt_one hwlt
  have hlog : HasDerivAt (fun X : ℂ => log (1 - exp (X / N)))
      (-(exp (X / N) * (1 / N)) / (1 - exp (X / N))) X :=
    ((((hasDerivAt_id X).div_const (N : ℂ)).cexp).const_sub 1).clog hs
  refine ((((hleft (hy' ▸ hD')).comp X ((hasDerivAt_id X).sub_const _)).sub
    (hleft (hy ▸ hD))).sub hlog).congr_deriv ?_
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = exp (-X / N) := ⟨_, rfl⟩
  have hwX : exp (X / N) = w⁻¹ := by rw [hw, ← exp_neg, neg_div, neg_neg]
  have hw0 : w ≠ 0 := hw ▸ exp_ne_zero _
  have hw1 : 1 - w ≠ 0 := sub_ne_zero.2 fun h => by
    rw [hwX, ← h, inv_one, norm_one] at hwlt
    exact lt_irrefl _ hwlt
  have hwN : w ^ N = (-1) ^ (M + N) * exp y := by
    rw [hw, ← exp_nat_mul, mul_div_cancel₀ _ hN', hy]
    have h := dualVar_bandArg M N X
    rw [dualVar] at h
    exact h.symm
  have hyy : y' = y + 2 * Real.pi * I * M := by rw [hy', hy, bandArg, bandArg]; ring
  have he : exp y' = exp y := by
    rw [hyy, exp_add, show 2 * Real.pi * I * (M : ℂ) = ((M : ℤ) : ℂ) * (2 * Real.pi * I) by
      push_cast; ring, exp_int_mul_two_pi_mul_I, mul_one]
  have heM : exp (y' / M) = exp (y / M) := by
    rw [hyy, add_div, exp_add, mul_div_cancel_right₀ _ hM', exp_two_pi_mul_I, mul_one]
  set u : ℂ := -exp (-(Real.pi * I * M / N)) * exp (y / N) with hu
  set η : ℂ := exp (-(2 * Real.pi * I * M / N)) with hη
  have hζη : rootOfUnity M N * η = 1 := by rw [hη, rootOfUnity, ← exp_add]; simp
  have hηp : IsPrimitiveRoot η N :=
    inv_eq_of_mul_eq_one_right hζη ▸ (isPrimitiveRoot_rootOfUnity hN hMN).inv
  have hu' : -exp (-(Real.pi * I * M / N)) * exp (y' / N) = u * rootOfUnity M N := by
    rw [hyy, add_div, exp_add, hu, rootOfUnity]; ring
  have huw : u * rootOfUnity M N = w := by
    have key : ∀ Y : ℂ, -exp Y = exp (Y + Real.pi * I) := fun Y => by
      rw [exp_add, exp_pi_mul_I]; ring
    rw [hu, rootOfUnity, key, ← exp_add, ← exp_add, hw, hy, bandArg]
    congr 1
    field_simp
    ring
  have hsum : (∑ l ∈ Finset.Ico 1 N, (u * rootOfUnity M N) ^ l / (1 - η ^ l)) -
      (∑ l ∈ Finset.Ico 1 N, u ^ l / (1 - η ^ l)) = ∑ l ∈ Finset.Ico 1 N, w ^ l := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_Ico.1 hl
    have hne : 1 - η ^ l ≠ 0 := sub_ne_zero.2
      (hηp.pow_ne_one_of_pos_of_lt (by omega) hl'.2).symm
    have h1 : (u * rootOfUnity M N) ^ l * η ^ l = u ^ l := by
      rw [← mul_pow, mul_assoc, hζη, mul_one]
    rw [← huw, ← sub_div, div_eq_iff hne]
    linear_combination h1
  rw [he, heM, hu'] at hDe'
  have hgeo : (∑ l ∈ Finset.Ico 1 N, w ^ l) * (1 - w) = w - w ^ N := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    exact sum_Ico_pow_succ_mul_one_sub w n
  have hne : 1 - w ^ N ≠ 0 := by
    rw [hwN]
    refine sub_ne_zero.2 fun h => ?_
    have := congrArg norm h
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_exp] at this
    exact absurd this (Real.one_lt_exp_iff.2 hyre).ne
  have hdiff : (1 - w ^ N) * (D' - D) = 1 / (N : ℂ) * (∑ l ∈ Finset.Ico 1 N, w ^ l) +
      1 / (N : ℂ) * w ^ N := by
    rw [← hwN, hyy] at hDe'
    rw [← hwN] at hDe
    rw [← hsum]
    have hc : -I * ((y + 2 * Real.pi * I * M) / Real.pi) * w ^ N / (M * N) -
        -I * (y / Real.pi) * w ^ N / (M * N) = 2 * w ^ N / N := by
      field_simp
      linear_combination (-2 * (Real.pi : ℂ) * (M : ℂ)) * I_sq
    linear_combination hDe' - hDe + (1 / 2 : ℂ) * hc
  have hD'' : D' - D = w / (N * (1 - w)) := by
    refine mul_left_cancel₀ hne (hdiff.trans ?_)
    field_simp
    linear_combination hgeo
  rw [hwX, show D' = D + w / (N * (1 - w)) by linear_combination hD'']
  simp only [bandArg, id]
  have hw1' : (1 - w⁻¹) ≠ 0 := fun h => hw1 (by
    field_simp at h
    linear_combination -h)
  have hw1'' : w - 1 ≠ 0 := fun h => hw1 (by linear_combination -h)
  field_simp
  linear_combination (2 * (Real.pi : ℂ) * (M : ℂ)) * (1 - w) * (w - 1) * (-1) * I_sq

/-- **The functional equation** under `X ↦ X - 2πiM`, for the exponents. -/
theorem leftExponent_sub_shift {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    {X : ℂ} (hX : X.re < 0) :
    leftExponent M N (X - 2 * Real.pi * I * M) = leftExponent M N X + log (1 - exp (X / N)) := by
  set G : ℂ → ℂ := fun X => leftExponent M N (X - 2 * Real.pi * I * M) - leftExponent M N X -
      log (1 - exp (X / N))
  have hopen : IsOpen {z : ℂ | z.re < 0} := isOpen_lt continuous_re continuous_const
  have hconst : ∀ Y : ℂ, Y.re < 0 → G Y = G X := fun Y hY =>
    (convex_halfSpace_re_lt 0).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (fun z hz => (leftExponent_shift_hasDerivAt hM hN hMN hz).differentiableAt
        |>.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen hopen hz]
        exact ((leftExponent_shift_hasDerivAt hM hN hMN hz).hasFDerivAt.fderiv).trans
          (by ext; simp))
      hY hX
  have hlog : Tendsto (fun r : ℝ => log (1 - exp (-(r : ℂ) / N))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ => exp (-(r : ℂ) / N)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_exp, div_natCast_re, neg_re, ofReal_re]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.atBot_div_const (Nat.cast_pos.2 hN : (0 : ℝ) < N))
    simpa [Function.comp_def] using (continuousAt_clog one_mem_slitPlane).tendsto.comp
      (by simpa using h0.const_sub 1 :
        Tendsto (fun r : ℝ => 1 - exp (-(r : ℂ) / N)) atTop (𝓝 1))
  have hlim : Tendsto (fun r : ℝ => G (-(r : ℂ))) atTop (𝓝 0) := by
    have h := ((tendsto_leftExponent hM hN (-(2 * Real.pi * I * M))).sub
      (tendsto_leftExponent hM hN 0)).sub hlog
    simp only [sub_zero, add_zero, ← sub_eq_add_neg] at h
    exact h
  have hG : G X = 0 := by
    refine tendsto_nhds_unique ?_ hlim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (hconst _ (by simpa using hr)).symm
  linear_combination hG

/-- The shift equation of the left exponent. -/
theorem exp_leftExponent_add_shift {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    {X : ℂ} (hX : X.re < 0) :
    exp (leftExponent M N (X + 2 * Real.pi * I * M)) * (1 - exp (X / N) * rootOfUnity M N) =
      exp (leftExponent M N X) := by
  have h := leftExponent_sub_shift hM hN hMN (X := X + 2 * Real.pi * I * M) (by simpa using hX)
  rw [add_sub_cancel_right] at h
  rw [h, exp_add (leftExponent M N (X + 2 * Real.pi * I * M)), rootOfUnity, ← exp_add, ← add_div,
    exp_log]
  refine slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one ?_)
  rw [norm_exp, Real.exp_lt_one_iff, div_natCast_re]
  exact div_neg_of_neg_of_pos (by simpa using hX) (Nat.cast_pos.2 hN)

/-- The quantum dilogarithm in the coordinate `X`. -/
def shiftedPhi (M N : ℕ) (X : ℂ) : ℂ :=
  faddeevPhi (ratB M N) (ratPoint M N (bandArg M N X))

/-- The continuation of the quantum dilogarithm to the band `|Im X| < 2π`. -/
def bandPhi (M N : ℕ) (X : ℂ) : ℂ :=
  shiftedPhi M N (X - 2 * Real.pi * I * M) / (1 - exp (X / N))

/-- The lower part of the band, inside the defining strip. -/
def lowerBand : Set ℂ :=
  {X | X.im ∈ Set.Ioo (-(2 * Real.pi)) 0}

/-- The lower band is open. -/
theorem isOpen_lowerBand : IsOpen lowerBand :=
  isOpen_Ioo.preimage continuous_im

/-- The lower band is convex. -/
theorem convex_lowerBand : Convex ℝ lowerBand :=
  (convex_Ioo _ _).linear_preimage imLm

/-- The shifted variable stays in the strip for imaginary part between `-2π (M + N)` and zero. -/
theorem abs_bandArg_im_lt {M N : ℕ} {X : ℂ} (h1 : -(2 * Real.pi * (M + N)) < X.im)
    (h2 : X.im < 0) : |(bandArg M N X).im| < Real.pi * (M + N) := by
  rw [bandArg_im, abs_lt]; constructor <;> linarith

/-- The shifted function is differentiable in that band. -/
theorem differentiableAt_shiftedPhi {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {X : ℂ}
    (h1 : -(2 * Real.pi * (M + N)) < X.im) (h2 : X.im < 0) :
    DifferentiableAt ℂ (shiftedPhi M N) X :=
  DifferentiableAt.comp (g := faddeevPhi (ratB M N)) X
    (differentiableAt_faddeevPhi (ratB_pos hM hN)
      (abs_ratPoint_im_lt hM hN (abs_bandArg_im_lt h1 h2)))
    (by unfold ratPoint bandArg; fun_prop)

/-- The shift by `2π M` carries the wide strip into that band. -/
theorem sub_shift_im_mem {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {X : ℂ} (hX : |X.im| < 2 * Real.pi) :
    -(2 * Real.pi * (M + N)) < (X - 2 * Real.pi * I * M).im ∧
      (X - 2 * Real.pi * I * M).im < 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hX
  have hM' : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
  have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have him : (X - 2 * Real.pi * I * M).im = X.im - 2 * Real.pi * M := by simp
  rw [him]
  constructor <;> nlinarith [Real.pi_pos]

/-- The lower band lies in the wide strip. -/
theorem lowerBand_subset {X : ℂ} (hX : X ∈ lowerBand) : |X.im| < 2 * Real.pi :=
  abs_lt.2 ⟨hX.1, hX.2.trans Real.two_pi_pos⟩

/-- In the band `1 - exp (X / N)` vanishes only at the origin. -/
theorem one_sub_exp_div_ne_zero {N : ℕ} (hN : 0 < N) {X : ℂ} (hX : |X.im| < 2 * Real.pi)
    (h0 : X ≠ 0) : 1 - exp (X / N) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 (sub_eq_zero.1 h).symm
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hXk : X = k * (2 * Real.pi * I) * N := by rw [← hk, div_mul_cancel₀ _ hN']
  have him : X.im = k * (2 * Real.pi) * N := by rw [hXk]; simp
  have hk0 : k ≠ 0 := fun h => h0 (by rw [hXk, h]; simp)
  have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  rw [him, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos Real.two_pi_pos] at hX
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  nlinarith [mul_le_mul this hN1 zero_le_one (abs_nonneg _), Real.pi_pos]

/-- The continued function is differentiable in the wide strip away from zero. -/
theorem differentiableAt_bandPhi {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {X : ℂ}
    (hX : |X.im| < 2 * Real.pi) (h0 : X ≠ 0) : DifferentiableAt ℂ (bandPhi M N) X := by
  obtain ⟨h1, h2⟩ := sub_shift_im_mem hM hN hX
  exact (DifferentiableAt.comp X (differentiableAt_shiftedPhi hM hN h1 h2) (by fun_prop)).div
    (by fun_prop) (one_sub_exp_div_ne_zero hN hX h0)

/-- In the strip, to the left, the quantum dilogarithm is given by the left exponent. -/
theorem shiftedPhi_eq_exp_leftExponent {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    {X : ℂ} (hX : X.re < 0) (h1 : -(2 * Real.pi * (M + N)) < X.im) (h2 : X.im < 0) :
    shiftedPhi M N X = exp (leftExponent M N X) := by
  have him := abs_bandArg_im_lt (M := M) (N := N) h1 h2
  have hinv := faddeevPhi_mul_neg (ratB_pos hM hN) (abs_ratPoint_im_lt hM hN him)
  rw [← exp_add, phiQuadratic_eq hM hN, ← ratPoint_neg,
    faddeevPhi_eq_exp_closedExponent hM hN hMN (x := -bandArg M N X)
      (by simpa [bandArg_re] using hX) (by simpa using him)] at hinv
  rw [shiftedPhi, leftExponent, exp_sub, eq_div_iff (exp_ne_zero _), hinv]

/-- To the left the continuation is given by the left exponent. -/
theorem bandPhi_eq_exp_leftExponent_of_neg {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) {X : ℂ} (hX : X.re < 0) (hi : |X.im| < 2 * Real.pi) :
    bandPhi M N X = exp (leftExponent M N X) := by
  obtain ⟨h1, h2⟩ := sub_shift_im_mem hM hN hi
  have h0 : X ≠ 0 := fun h => by simp [h] at hX
  have hne := one_sub_exp_div_ne_zero hN hi h0
  rw [bandPhi, shiftedPhi_eq_exp_leftExponent hM hN hMN (by simpa using hX) h1 h2,
    leftExponent_sub_shift hM hN hMN hX, exp_add, exp_log hne, mul_div_cancel_right₀ _ hne]

/-- In the lower part of the band the continuation is the quantum dilogarithm itself. -/
theorem bandPhi_eq_shiftedPhi {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) {X : ℂ}
    (hX : X ∈ lowerBand) : bandPhi M N X = shiftedPhi M N X := by
  have hlow : ∀ Z ∈ lowerBand, -(2 * Real.pi * (M + N)) < Z.im := fun Z hZ => by
    have : (1 : ℝ) ≤ (M : ℝ) + N := by
      have : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
      linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    nlinarith [hZ.1, Real.pi_pos]
  have hd1 : DifferentiableOn ℂ (bandPhi M N) lowerBand := fun Z hZ =>
    (differentiableAt_bandPhi hM hN (lowerBand_subset hZ)
      (fun h => by simpa [h] using hZ.2)).differentiableWithinAt
  have hd2 : DifferentiableOn ℂ (shiftedPhi M N) lowerBand := fun Z hZ =>
    (differentiableAt_shiftedPhi hM hN (hlow Z hZ) hZ.2).differentiableWithinAt
  have hmem : (-1 - Real.pi * I : ℂ) ∈ lowerBand := by
    simp [lowerBand, Set.mem_Ioo, Real.pi_pos]
  refine (hd1.analyticOnNhd isOpen_lowerBand).eqOn_of_preconnected_of_eventuallyEq
    (hd2.analyticOnNhd isOpen_lowerBand) convex_lowerBand.isPreconnected hmem ?_ hX
  filter_upwards [isOpen_lowerBand.mem_nhds hmem,
    (isOpen_lt continuous_re continuous_const).mem_nhds
      (show (-1 - Real.pi * I : ℂ).re < 0 by simp)] with Z hZ hZre
  rw [bandPhi_eq_exp_leftExponent_of_neg hM hN hMN hZre (lowerBand_subset hZ),
    shiftedPhi_eq_exp_leftExponent hM hN hMN hZre (hlow Z hZ) hZ.2]

/-- To the right the continuation is given by the closed exponent. -/
theorem bandPhi_eq_exp_closedExponent {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    {X : ℂ} (hX : 0 < X.re) (hi : |X.im| < 2 * Real.pi) :
    bandPhi M N X = exp (closedExponent M N (bandArg M N X)) := by
  set U : Set ℂ := {Z | 0 < Z.re} ∩ {Z | Z.im ∈ Set.Ioo (-(2 * Real.pi)) (2 * Real.pi)}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_Ioo.preimage continuous_im)
  have hUc : Convex ℝ U :=
    (convex_halfSpace_re_gt 0).inter ((convex_Ioo _ _).linear_preimage imLm)
  have hd1 : DifferentiableOn ℂ (bandPhi M N) U := fun Z hZ =>
    (differentiableAt_bandPhi hM hN (abs_lt.2 hZ.2)
      (fun h => by simpa [h] using hZ.1)).differentiableWithinAt
  have hd2 : DifferentiableOn ℂ (fun Z => exp (closedExponent M N (bandArg M N Z))) U :=
    fun Z hZ => by
      refine (DifferentiableAt.cexp (DifferentiableAt.comp (g := closedExponent M N) Z ?_
        (by unfold bandArg; fun_prop))).differentiableWithinAt
      refine differentiableAt_closedExponent hM hN hMN (by rw [bandArg_re]; exact hZ.1.le) ?_
      rw [dualVar_bandArg]
      exact exp_ne_one_of_re_neg (by simpa using hZ.1)
  have hmem : (1 - Real.pi * I : ℂ) ∈ U := by
    refine ⟨by simp, ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, sub_im, one_im, mul_im, ofReal_re, ofReal_im, I_re,
      I_im, mul_one, mul_zero, add_zero, zero_sub]
    constructor <;> linarith [Real.pi_pos]
  have hX' : X ∈ U := ⟨hX, abs_lt.1 hi⟩
  refine (hd1.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hd2.analyticOnNhd hU)
    hUc.isPreconnected hmem ?_ hX'
  filter_upwards [hU.mem_nhds hmem, (isOpen_lt continuous_im continuous_const).mem_nhds
      (show (1 - Real.pi * I : ℂ).im < 0 by simp [Real.pi_pos])] with Z hZ hZim
  have hZl : Z ∈ lowerBand := ⟨hZ.2.1, hZim⟩
  rw [bandPhi_eq_shiftedPhi hM hN hMN hZl, shiftedPhi,
    faddeevPhi_eq_exp_closedExponent hM hN hMN (by rw [bandArg_re]; exact hZ.1)]
  refine abs_bandArg_im_lt ?_ hZim
  have : (1 : ℝ) ≤ (M : ℝ) + N := by
    have : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  nlinarith [hZ.2.1, Real.pi_pos]

/-- For `Re X ≤ 0`, off the origin, the continuation is given by the left exponent. -/
theorem bandPhi_eq_exp_leftExponent {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    {X : ℂ} (hX : X.re ≤ 0) (hi : |X.im| < 2 * Real.pi) (h0 : X ≠ 0) :
    bandPhi M N X = exp (leftExponent M N X) := by
  rcases hX.lt_or_eq with h | h
  · exact bandPhi_eq_exp_leftExponent_of_neg hM hN hMN h hi
  · have h1 : exp X ≠ 1 := fun he => by
      have h' := one_sub_exp_div_ne_zero one_pos hi h0
      simp [he] at h'
    have hγ : Tendsto (fun r : ℝ => X - r) (𝓝[>] (0 : ℝ)) (𝓝 X) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have : Continuous fun r : ℝ => X - r := by fun_prop
      simpa using this.tendsto 0
    refine tendsto_nhds_unique ((differentiableAt_bandPhi hM hN hi h0).continuousAt.tendsto.comp hγ)
      (((differentiableAt_leftExponent hM hN hMN hX h1).cexp.continuousAt.tendsto.comp hγ).congr'
        ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (bandPhi_eq_exp_leftExponent_of_neg hM hN hMN
      (by simpa [h] using Set.mem_Ioi.1 hr) (by simpa using hi)).symm

end StateIntegral

end
