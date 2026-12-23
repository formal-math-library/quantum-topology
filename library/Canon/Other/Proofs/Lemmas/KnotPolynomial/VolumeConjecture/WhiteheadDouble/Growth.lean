import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.WhiteheadDouble.CoefficientValue
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.WhiteheadDouble.CompanionSum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.WhiteheadDouble.WeightSums

/-!
# Growth of the coloured Jones values of a Whitehead double of `T(2, b)`

The combination of Morton's sums of `T(2, b)` by the colour coefficients vanishes at the root of
unity, and its derivative is the derivative of Morton's sum in colour `N` times a chirped sum of
the moduli, up to a smaller term. So the quotient by `A^(2N) - A^(-2N)` grows like
`exp (8 Λ(π/4) N / (2 π))`.

## Main results

* `Canon.WhiteheadDouble.eventually_ne_zero_and_tendsto_log_of_eq_sum`
-/

noncomputable section

open Finset Filter Topology Real LaurentPolynomial
open Canon.TorusKnotJones (mortonSum)
open Canon.TorusKnotAsymptotics (valueAt valueAt_mul valueAt_sum rootArg differentiable_valueAt
  exists_valueAt_bounds_int)

namespace Canon.WhiteheadDouble

theorem coefficientPhase_mul_companionPhase (b : ℤ) {N c : ℕ} (hN : 0 < N) :
    coefficientPhase N c * companionPhase b N c =
      (-1) ^ (N + 1) * Complex.exp (Complex.I * ((π / (2 * N) *
          (-2 * ((N : ℝ) - 1) - ((N : ℝ) - 1) ^ 2 / 4) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (π / 2 - 4 * π * b : ℝ) *
          (((c : ℝ) - ((N : ℝ) - 1) / 2 : ℝ) : ℂ) ^ 2 / N) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [coefficientPhase, companionPhase, mul_left_comm (Complex.exp _), ← Complex.exp_add,
    mul_assoc ((-1 : ℂ) ^ (N + 1)),
    ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

variable {b : ℤ} {P R : ℕ → ℤ[T;T⁻¹]}

/-- The value at the root of unity is within the error term of the chirped main term. -/
theorem exists_norm_valueAt_sub_le (b : ℤ) : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ P R : ℤ[T;T⁻¹],
    (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * P =
      ∑ c ∈ range N, colourCoeff N c * mortonSum 2 b (2 * c + 1) →
    (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * R = mortonSum 2 b N →
      |‖valueAt (rootArg N) P‖ - (N : ℝ) * ‖∑ n ∈ range N, (claspWeight N n : ℂ) *
          Complex.exp (Complex.I * (π / 2 - 4 * π * b : ℝ) *
            (((n : ℝ) - ((N : ℝ) - 1) / 2 : ℝ) : ℂ) ^ 2 / N)‖ * ‖valueAt (rootArg N) R‖| ≤
        C * exp (centreLog N) * (N : ℝ) ^ 3 * log N ^ 4 := by
  obtain ⟨C₁, hC₁, hnear⟩ := exists_mortonSum_two_near b
  obtain ⟨C₂, hC₂⟩ := exists_sum_claspWeight_mul_sq_le
  refine ⟨C₁ * 22 * C₂, ?_⟩
  filter_upwards [hC₂, eventually_gt_atTop 0, tendsto_log_natCast.eventually_ge_atTop 1]
    with N hsum hN hl P R hP hR
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hCN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  set t₀ := rootArg N
  set A : ℕ → ℂ → ℂ := fun c t => valueAt t (colourCoeff N c)
  set V : ℕ → ℂ → ℂ := fun c t => valueAt t (mortonSum 2 b (2 * c + 1))
  set V₀ := deriv (fun t => valueAt t (mortonSum 2 b N)) t₀
  have hS : (fun t => valueAt t (∑ c ∈ range N, colourCoeff N c * mortonSum 2 b (2 * c + 1))) =
      fun t => ∑ c ∈ range N, A c t * V c t := by
    funext t
    rw [valueAt_sum]
    exact sum_congr rfl fun c _ => valueAt_mul _ _ _
  have hderiv : deriv (fun t => valueAt t
      (∑ c ∈ range N, colourCoeff N c * mortonSum 2 b (2 * c + 1))) t₀ =
      ∑ c ∈ range N, (deriv (A c) t₀ * V c t₀ + A c t₀ * deriv (V c) t₀) := by
    rw [hS]
    exact (HasDerivAt.fun_sum fun c _ => (differentiable_valueAt _ t₀).hasDerivAt.mul
      (differentiable_valueAt _ t₀).hasDerivAt).deriv
  obtain ⟨-, hPn⟩ := valueAt_eq_zero_and_norm_deriv hN hP
  obtain ⟨-, hRn⟩ := valueAt_eq_zero_and_norm_deriv hN hR
  set K : ℂ := (-1) ^ (N + 1) * Complex.exp (Complex.I * ((π / (2 * N) *
      (-2 * ((N : ℝ) - 1) - ((N : ℝ) - 1) ^ 2 / 4) : ℝ) : ℂ))
  set E : ℕ → ℂ := fun n => Complex.exp (Complex.I * (π / 2 - 4 * π * b : ℝ) *
      (((n : ℝ) - ((N : ℝ) - 1) / 2 : ℝ) : ℂ) ^ 2 / N)
  have hmain : ∑ c ∈ range N, A c t₀ * (companionPhase b N c * V₀) =
      K * N * (∑ n ∈ range N, (claspWeight N n : ℂ) * E n) * V₀ := by
    rw [← sum_range_reflect (fun n => (claspWeight N n : ℂ) * E n) N, mul_sum, sum_mul]
    refine sum_congr rfl fun c hc => ?_
    have hcN := mem_range.1 hc
    have hE : E (N - 1 - c) = E c := by
      simp only [E]
      congr 2
      rw [Nat.cast_sub (show c ≤ N - 1 by omega), Nat.cast_sub (show 1 ≤ N by omega)]
      push_cast
      ring
    have h := coefficientPhase_mul_companionPhase b (c := c) hN
    rw [hE, show A c t₀ = _ from valueAt_colourCoeff hcN]
    simp only [K, E]
    push_cast at h ⊢
    linear_combination ((claspWeight N (N - 1 - c) : ℂ) * N * V₀) * h
  have hK : ‖K‖ = 1 := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_exp_I_mul_ofReal]
  have herr : ‖(∑ c ∈ range N, (deriv (A c) t₀ * V c t₀ + A c t₀ * deriv (V c) t₀)) -
      ∑ c ∈ range N, A c t₀ * (companionPhase b N c * V₀)‖ ≤
        C₁ * 22 * (N : ℝ) ^ 2 * log N * ∑ n ∈ range N,
          claspWeight N n * (|2 * (n : ℝ) + 1 - N| + 1) ^ 2 := by
    rw [← sum_sub_distrib, ← sum_range_reflect (fun n => claspWeight N n * _) N, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun c hc => ?_)
    have hcN := mem_range.1 hc
    obtain ⟨h1, h2⟩ := hnear N hN R hR c hcN
    obtain ⟨D, hD, h3⟩ := exists_hasDerivAt_colourCoeff hcN
    have hw : 0 ≤ claspWeight N (N - 1 - c) := (claspWeight_pos (by omega)).le
    rw [add_sub_assoc, ← mul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hD.deriv, show A c t₀ = _ from valueAt_colourCoeff hcN, norm_mul,
      norm_coefficientPhase, one_mul, Complex.norm_real, norm_of_nonneg (mul_nonneg hN'.le hw),
      show |2 * ((N - 1 - c : ℕ) : ℝ) + 1 - N| = |2 * (c : ℝ) + 1 - N| by
        rw [Nat.cast_sub (show c ≤ N - 1 by omega), Nat.cast_sub (show 1 ≤ N by omega),
          Nat.cast_one, abs_sub_comm (2 * (c : ℝ) + 1)]
        ring_nf]
    set q := (|2 * (c : ℝ) + 1 - N| + 1) ^ 2
    have hq : 0 ≤ q := sq_nonneg _
    have hrate : coefficientRate N ≤ 21 * (N : ℝ) ^ 2 * log N := by
      rw [coefficientRate, productRate]
      nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (N : ℝ))]
    calc ‖D‖ * ‖V c t₀‖ + (N : ℝ) * claspWeight N (N - 1 - c) * _
        ≤ 21 * (N : ℝ) ^ 2 * log N * ((N : ℝ) * claspWeight N (N - 1 - c)) * (C₁ * q / N) +
          (N : ℝ) * claspWeight N (N - 1 - c) * (C₁ * N * q) := by
          refine add_le_add (mul_le_mul (h3.trans ?_) h1 (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left h2 (by positivity))
          exact mul_le_mul_of_nonneg_right hrate (by positivity)
      _ = C₁ * (claspWeight N (N - 1 - c) * q) * (21 * (N : ℝ) ^ 2 * log N + (N : ℝ) ^ 2) := by
          field_simp
      _ ≤ C₁ * (claspWeight N (N - 1 - c) * q) * (22 * ((N : ℝ) ^ 2 * log N)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₁ (mul_nonneg hw hq))
          nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (N : ℝ))]
      _ = _ := by ring
  rw [hderiv] at hPn
  rw [hmain] at herr
  have hnorm := abs_norm_sub_norm_le (∑ c ∈ range N, (deriv (A c) t₀ * V c t₀ + A c t₀ *
    deriv (V c) t₀)) (K * N * (∑ n ∈ range N, (claspWeight N n : ℂ) * E n) * V₀)
  rw [hPn, norm_mul, norm_mul, norm_mul, hK, one_mul, Complex.norm_natCast, hRn] at hnorm
  have h4 := (hnorm.trans herr).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [show 4 * (N : ℝ) * ‖valueAt t₀ P‖ - (N : ℝ) *
      ‖∑ n ∈ range N, (claspWeight N n : ℂ) * E n‖ * (4 * N * ‖valueAt t₀ R‖) =
    4 * N * (‖valueAt t₀ P‖ - (N : ℝ) *
      ‖∑ n ∈ range N, (claspWeight N n : ℂ) * E n‖ * ‖valueAt t₀ R‖) by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * N)] at h4
  refine le_of_mul_le_mul_left (le_trans ?_ (h4.trans_eq ?_)) hN'
  · nlinarith [abs_nonneg (‖valueAt t₀ P‖ - (N : ℝ) *
      ‖∑ n ∈ range N, (claspWeight N n : ℂ) * E n‖ * ‖valueAt t₀ R‖)]
  · ring

/-- For odd `b` other than `± 1` the quotient of the combination of Morton's sums by
`A^(2N) - A^(-2N)` is eventually nonzero at the root of unity and `2 π / N` times the logarithm of
its modulus tends to `8 Λ(π/4)`. -/
theorem eventually_ne_zero_and_tendsto_log_of_eq_sum (hb : Odd b) (hb' : 3 ≤ |b|)
    (hP : ∀ N : ℕ, 0 < N → (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * P N =
      ∑ c ∈ range N, colourCoeff N c * mortonSum 2 b (2 * c + 1))
    (hR : ∀ N : ℕ, 0 < N → (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * R N = mortonSum 2 b N) :
    (∀ᶠ N : ℕ in atTop, valueAt (rootArg N) (P N) ≠ 0) ∧
      Tendsto (fun N : ℕ => 2 * π / N * log ‖valueAt (rootArg N) (P N)‖) atTop
        (𝓝 (8 * lobachevsky (π / 4))) := by
  obtain ⟨C, hC⟩ := exists_norm_valueAt_sub_le b
  obtain ⟨L, hL, hlim⟩ := tendsto_sum_claspWeight_mul_chirp (π / 2 - 4 * π * b)
  obtain ⟨κ, C', hκ, hbounds⟩ := exists_norm_valueAt_two_bounds hb hb' hR
  have hL' : 0 < ‖L‖ := norm_pos_iff.2 hL
  have hlog4 : Tendsto (fun N : ℕ => log N ^ 4 / √(N : ℝ)) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ)
      (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h.congr fun N => ?_
    rw [Function.comp_apply, ← sqrt_eq_rpow, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have hev : ∀ᶠ N : ℕ in atTop,
      ‖L‖ / 4 * κ * exp (centreLog N) ≤ ‖valueAt (rootArg N) (P N)‖ ∧
      ‖valueAt (rootArg N) (P N)‖ ≤ (2 * ‖L‖ * |C'| + 1) * exp (centreLog N) * (N : ℝ) ^ 4 := by
    filter_upwards [hC, hbounds, eventually_gt_atTop 0, hlim.norm.eventually_const_le
        (half_lt_self hL'), hlim.norm.eventually_le_const (show ‖L‖ < 2 * ‖L‖ by linarith),
      (hlog4.const_mul C).eventually_le_const (show C * 0 < ‖L‖ / 4 * κ by
        rw [mul_zero]; positivity),
      (hlog4.const_mul C).eventually_le_const (show C * 0 < (1 : ℝ) by norm_num)]
      with N hN hRN hN0 hlo hhi hsmall hone
    have h := abs_le.1 (hN (P N) (R N) (hP N hN0) (hR N hN0))
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
    have hE := exp_pos (centreLog N)
    have hs : 0 < √(N : ℝ) := sqrt_pos.2 hN'
    have hs1 : 1 ≤ √(N : ℝ) := one_le_sqrt.2 (Nat.one_le_cast.2 hN0)
    rw [norm_div, Complex.norm_real, norm_of_nonneg (by positivity)] at hlo hhi
    rw [le_div_iff₀ (by positivity)] at hlo
    rw [div_le_iff₀ (by positivity)] at hhi
    set S := ‖∑ n ∈ range N, (claspWeight N n : ℂ) * Complex.exp (Complex.I *
      (π / 2 - 4 * π * b : ℝ) * (((n : ℝ) - ((N : ℝ) - 1) / 2 : ℝ) : ℂ) ^ 2 / N)‖
    set r := ‖valueAt (rootArg N) (R N)‖
    rw [← mul_div_assoc, div_le_iff₀ hs] at hsmall hone
    have herr : C * exp (centreLog N) * (N : ℝ) ^ 3 * log N ^ 4 ≤
        ‖L‖ / 4 * κ * exp (centreLog N) * ((N : ℝ) ^ 3 * √N) := by
      calc _ = exp (centreLog N) * (N : ℝ) ^ 3 * (C * log N ^ 4) := by ring
        _ ≤ exp (centreLog N) * (N : ℝ) ^ 3 * (‖L‖ / 4 * κ * √N) :=
            mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = _ := by ring
    constructor
    · have hlow : ‖L‖ / 2 * (exp (centreLog N) * N) * N * (κ * N * √N) ≤ (N : ℝ) * S * r := by
        calc _ = (N : ℝ) * (‖L‖ / 2 * (exp (centreLog N) * N)) * (κ * N * √N) := by ring
          _ ≤ (N : ℝ) * S * r := mul_le_mul (mul_le_mul_of_nonneg_left hlo hN'.le) hRN.1
              (by positivity) (mul_nonneg hN'.le (norm_nonneg _))
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 3 * √N :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Nat.one_le_cast.2 hN0)) hs1
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ‖L‖ / 4 * κ * exp (centreLog N) by positivity)
      linarith
    · have hr : r ≤ |C'| * (N : ℝ) ^ 2 :=
        hRN.2.trans (mul_le_mul_of_nonneg_right (le_abs_self C') (by positivity))
      have hup : (N : ℝ) * S * r ≤ 2 * ‖L‖ * |C'| * exp (centreLog N) * (N : ℝ) ^ 4 := by
        calc (N : ℝ) * S * r ≤ (N : ℝ) * (2 * ‖L‖ * (exp (centreLog N) * N)) *
              (|C'| * (N : ℝ) ^ 2) := mul_le_mul (mul_le_mul_of_nonneg_left hhi hN'.le) hr
                (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hsN : √(N : ℝ) ≤ N := by nlinarith [mul_self_sqrt hN'.le]
      have : C * exp (centreLog N) * (N : ℝ) ^ 3 * log N ^ 4 ≤
          exp (centreLog N) * (N : ℝ) ^ 4 := by
        calc _ = exp (centreLog N) * (N : ℝ) ^ 3 * (C * log N ^ 4) := by ring
          _ ≤ exp (centreLog N) * (N : ℝ) ^ 3 * N :=
              mul_le_mul_of_nonneg_left (hone.trans (by linarith)) (by positivity)
          _ = _ := by ring
      linarith
  refine ⟨hev.mono fun N h => norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h.1), ?_⟩
  have hdiv : ∀ x : ℝ, Tendsto (fun N : ℕ => x / N) atTop (𝓝 0) := fun x =>
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlogN : Tendsto (fun N : ℕ => log N / N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hcentre : Tendsto (fun N : ℕ => centreLog N / N) atTop (𝓝 topRate) := by
    have h0 : Tendsto (fun N : ℕ => 5 * (log N / N) + 20 / N) atTop (𝓝 0) := by
      simpa using (hlogN.const_mul 5).add (hdiv 20)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N : ℕ =>
        topRate - (5 * (log N / N) + 20 / N))
      (h := fun N : ℕ => topRate + (5 * (log N / N) + 20 / N))
      (by simpa using h0.const_sub topRate) (by simpa using h0.const_add topRate) ?_ ?_
    all_goals
      filter_upwards [eventually_ge_atTop 6] with N hN
      have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
      obtain ⟨l, u⟩ := abs_le.1 (abs_centreLog_sub_le hN)
      rw [← mul_div_assoc, ← add_div]
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN']
      linarith
    · rw [← sub_le_iff_le_add', div_sub' hN'.ne', div_le_div_iff_of_pos_right hN']
      linarith
  rw [show 8 * lobachevsky (π / 4) = 2 * π * topRate by
    rw [topRate]; field_simp; ring]
  have hU : 0 < 2 * ‖L‖ * |C'| + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun N : ℕ => 2 * π * (log (‖L‖ / 4 * κ) / N + centreLog N / N))
    (h := fun N : ℕ => 2 * π * (log (2 * ‖L‖ * |C'| + 1) / N + centreLog N / N + 4 * (log N / N)))
    (by simpa using ((hdiv _).add hcentre).const_mul (2 * π))
    (by simpa using (((hdiv _).add hcentre).add (hlogN.const_mul 4)).const_mul (2 * π)) ?_ ?_
  all_goals
    filter_upwards [hev, eventually_gt_atTop 0] with N h hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hlowpos : 0 < ‖L‖ / 4 * κ * exp (centreLog N) := by positivity
    rw [show 2 * π / (N : ℝ) * log ‖valueAt (rootArg N) (P N)‖ =
      2 * π * (log ‖valueAt (rootArg N) (P N)‖ / N) by ring]
    refine mul_le_mul_of_nonneg_left ?_ two_pi_pos.le
  · rw [← add_div]
    refine div_le_div_of_nonneg_right (le_of_eq_of_le ?_ (log_le_log hlowpos h.1)) hN'.le
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp]
  · rw [← mul_div_assoc, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ((log_le_log (hlowpos.trans_le h.1) h.2).trans_eq ?_) hN'.le
    rw [log_mul (by positivity) (by positivity), log_mul hU.ne' (exp_pos _).ne', log_exp, log_pow]
    push_cast
    ring

end Canon.WhiteheadDouble

end
