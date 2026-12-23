import Canon.Lemmas.Analysis.Asymptotics.EulerMaclaurin.Step
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# The logarithm of `2 sin πx` and its sums

The summands of the Kashaev invariant of the figure-eight knot at `exp (2πi/N)` are the
exponentials of `2 ∑_{k ≤ n} log (2 sin (kπ/N))`.  The whole sum is `log N`, the function is
symmetric about `1/2`, and the Euler–Maclaurin formula between the symmetric indices `N - 1 - n` and
`n` gives twice the partial sum with no constant to determine.

## Main results

* `VolumeConjecture.FigureEightExpansion.partialSum_add_partialSum`: the reflection.
* `VolumeConjecture.FigureEightExpansion.exists_two_mul_partialSum_sub_le`: the expansion of the
  partial sums.
-/

noncomputable section

namespace VolumeConjecture.FigureEightExpansion

open Finset Real Filter Topology
open scoped ContDiff

/-- `log (2 sin πx)`. -/
def logSin (x : ℝ) : ℝ := log (2 * sin (π * x))

/-- The primitive of `log (2 sin πx)` that vanishes at `1/2`, followed by the derivatives of
`log (2 sin πx)`. -/
def tower : ℕ → ℝ → ℝ
  | 0 => fun x => ∫ t in (1 / 2 : ℝ)..x, logSin t
  | j + 1 => iteratedDeriv j logSin

/-- The sum `∑_{k ≤ n} log (2 sin (kπ/N))`. -/
def partialSum (N n : ℕ) : ℝ := ∑ k ∈ range n, logSin (((k : ℝ) + 1) / N)

/-- The sine is positive at interior points. -/
theorem sin_pi_mul_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < sin (π * x) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])

/-- The symmetry about `1/2`. -/
theorem logSin_one_sub (x : ℝ) : logSin (1 - x) = logSin x := by
  rw [logSin, logSin, show π * (1 - x) = π - π * x by ring, sin_pi_sub]

/-- `log (2 sin πx)` vanishes at `1/6`. -/
theorem logSin_one_sixth : logSin (1 / 6) = 0 := by
  rw [logSin, show π * (1 / 6) = π / 6 by ring, sin_pi_div_six]; norm_num

/-- `log (2 sin πx)` vanishes at `5/6`. -/
theorem logSin_five_sixths : logSin (5 / 6) = 0 := by
  rw [show (5 / 6 : ℝ) = 1 - 1 / 6 by norm_num, logSin_one_sub, logSin_one_sixth]

/-- Between `1/6` and `5/6` the function is not negative. -/
theorem logSin_nonneg {x : ℝ} (h0 : 1 / 6 ≤ x) (h1 : x ≤ 5 / 6) : 0 ≤ logSin x := by
  rcases le_total x (1 / 2) with h | h
  · refine log_nonneg ?_
    have := sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := π * x) (by linarith [pi_pos])
      (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    rw [sin_pi_div_six] at this
    linarith
  · rw [← logSin_one_sub]
    refine log_nonneg ?_
    have := sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := π * (1 - x))
      (by linarith [pi_pos]) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    rw [sin_pi_div_six] at this
    linarith

/-- Up to `1/6` the function is not positive. -/
theorem logSin_nonpos {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 6) : logSin x ≤ 0 := by
  have hs := sin_pi_mul_pos h0 (by linarith)
  refine log_nonpos (by positivity) ?_
  have := sin_le_sin_of_le_of_le_pi_div_two (x := π * x) (y := π / 6) (by nlinarith [pi_pos])
    (by linarith [pi_pos]) (by nlinarith [pi_pos])
  rw [sin_pi_div_six] at this
  linarith

/-- From `5/6` on the function is not positive. -/
theorem logSin_nonpos' {x : ℝ} (h0 : 5 / 6 ≤ x) (h1 : x < 1) : logSin x ≤ 0 := by
  rw [← logSin_one_sub]
  exact logSin_nonpos (by linarith) (by linarith)

/-- The function is smooth at interior points. -/
theorem contDiffAt_logSin {x : ℝ} (h0 : 0 < x) (h1 : x < 1) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n logSin x :=
  (contDiffAt_const.mul (contDiff_sin.contDiffAt.comp x (contDiffAt_const.mul contDiffAt_id))).log
    (by have := sin_pi_mul_pos h0 h1; positivity)

/-- The tower is a tower of derivatives at interior points. -/
theorem hasDerivAt_tower {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ∀ j, HasDerivAt (tower j) (tower (j + 1) x) x
  | 0 => by
    have hc : ContinuousOn logSin (Set.Ioo 0 1) := fun y hy =>
      (contDiffAt_logSin (n := 0) hy.1 hy.2).continuousAt.continuousWithinAt
    have hint : IntervalIntegrable logSin MeasureTheory.volume (1 / 2) x :=
      (hc.mono fun y hy => by
        rcases Set.mem_uIcc.1 hy with h | h <;>
          exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩).intervalIntegrable
    show HasDerivAt (tower 0) (iteratedDeriv 0 logSin x) x
    rw [iteratedDeriv_zero]
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hc.stronglyMeasurableAtFilter isOpen_Ioo x ⟨h0, h1⟩)
      (contDiffAt_logSin (n := 0) h0 h1).continuousAt
  | j + 1 => by
    show HasDerivAt (iteratedDeriv j logSin) (iteratedDeriv (j + 1) logSin x) x
    rw [iteratedDeriv_succ]
    refine DifferentiableAt.hasDerivAt ?_
    have hon : ContDiffOn ℝ (j + 1 : ℕ) logSin (Set.Ioo 0 1) := fun y hy =>
      (contDiffAt_logSin hy.1 hy.2).contDiffWithinAt
    have hd := (hon.differentiableOn_iteratedDerivWithin (m := j)
      (by exact_mod_cast Nat.lt_succ_self j) isOpen_Ioo.uniqueDiffOn).congr
      fun y hy => (iteratedDerivWithin_of_isOpen isOpen_Ioo hy).symm
    exact hd.differentiableAt (isOpen_Ioo.mem_nhds ⟨h0, h1⟩)

/-- The tower is a tower of derivatives on the interval of expansion. -/
theorem hasDerivAt_tower_of_mem (j : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (1 / 12 : ℝ) (11 / 12)) :
    HasDerivAt (tower j) (tower (j + 1) x) x :=
  hasDerivAt_tower (by linarith [hx.1]) (by linarith [hx.2]) j

/-- Each function of the tower is bounded on the interval of expansion. -/
theorem exists_tower_bound (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ Set.Icc (1 / 12 : ℝ) (11 / 12), |tower j x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn fun x hx =>
    (hasDerivAt_tower_of_mem j x hx).continuousAt.continuousWithinAt
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩

/-- The primitive is odd about `1/2`. -/
theorem tower_zero_one_sub (x : ℝ) : tower 0 (1 - x) = -tower 0 x := by
  show (∫ t in (1 / 2 : ℝ)..(1 - x), logSin t) = -∫ t in (1 / 2 : ℝ)..x, logSin t
  have h := intervalIntegral.integral_comp_sub_left (f := logSin) (a := 1 / 2) (b := x) 1
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  rw [intervalIntegral.integral_symm, ← h]
  simp only [logSin_one_sub]

/-- The derivative at `5/6` is `-√3 π`. -/
theorem tower_two_five_sixths : tower 2 (5 / 6) = -(sqrt 3 * π) := by
  show iteratedDeriv 1 logSin (5 / 6) = _
  rw [iteratedDeriv_one]
  have h : HasDerivAt (fun x : ℝ => log (2 * sin (π * x)))
      (2 * (cos (π * (5 / 6)) * π) / (2 * sin (π * (5 / 6)))) (5 / 6) := by
    refine HasDerivAt.log (((hasDerivAt_sin _).comp _ ?_).const_mul 2) ?_
    · simpa using (hasDerivAt_id (5 / 6 : ℝ)).const_mul π
    · have := sin_pi_mul_pos (show (0 : ℝ) < 5 / 6 by norm_num) (by norm_num)
      positivity
  rw [show logSin = fun x : ℝ => log (2 * sin (π * x)) from rfl, h.deriv,
    show π * (5 / 6) = π - π / 6 by ring, sin_pi_sub, cos_pi_sub, sin_pi_div_six, cos_pi_div_six]
  ring

/-- The derivative at `1/6` is `√3 π`. -/
theorem tower_two_one_sixth : tower 2 (1 / 6) = sqrt 3 * π := by
  show iteratedDeriv 1 logSin (1 / 6) = _
  rw [iteratedDeriv_one]
  have h : HasDerivAt (fun x : ℝ => log (2 * sin (π * x)))
      (2 * (cos (π * (1 / 6)) * π) / (2 * sin (π * (1 / 6)))) (1 / 6) := by
    refine HasDerivAt.log (((hasDerivAt_sin _).comp _ ?_).const_mul 2) ?_
    · simpa using (hasDerivAt_id (1 / 6 : ℝ)).const_mul π
    · have := sin_pi_mul_pos (show (0 : ℝ) < 1 / 6 by norm_num) (by norm_num)
      positivity
  rw [show logSin = fun x : ℝ => log (2 * sin (π * x)) from rfl, h.deriv,
    show π * (1 / 6) = π / 6 by ring, sin_pi_div_six, cos_pi_div_six]
  ring

/-- The primitive is positive at `5/6`. -/
theorem tower_zero_five_sixths_pos : 0 < tower 0 (5 / 6) := by
  show 0 < ∫ t in (1 / 2 : ℝ)..(5 / 6), logSin t
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ ?_ (by norm_num)
  · refine ContinuousOn.intervalIntegrable fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hy
    exact (contDiffAt_logSin (n := 0) (by linarith [hy.1]) (by linarith [hy.2])).continuousAt
      |>.continuousWithinAt
  · intro x hx
    rw [← logSin_one_sub]
    refine log_pos ?_
    have h := sin_lt_sin_of_lt_of_le_pi_div_two (x := π / 6) (y := π * (1 - x))
      (by linarith [pi_pos]) (by nlinarith [pi_pos, hx.1]) (by nlinarith [pi_pos, hx.2])
    rw [sin_pi_div_six] at h
    linarith

/-- The primitive at `5/6` is `Λ(π/6) / π`. -/
theorem tower_zero_five_sixths : tower 0 (5 / 6) = Hyperbolic.lobachevsky (π / 6) / π := by
  have h : Set.EqOn (fun t : ℝ => logSin t) (fun t => log |2 * sin (π * t)|)
      (Set.uIcc (1 / 2) (5 / 6)) := fun t _ => (log_abs _).symm
  show (∫ t in (1 / 2 : ℝ)..(5 / 6), logSin t) = _
  rw [intervalIntegral.integral_congr h,
    intervalIntegral.integral_comp_mul_left (fun t => log |2 * sin t|) pi_ne_zero,
    show π * (1 / 2) = π / 2 by ring, Hyperbolic.integral_log_abs_two_mul_sin_eq_sub,
    Hyperbolic.lobachevsky_pi_div_two, show π * (5 / 6) = -(π / 6) + π by ring,
    Hyperbolic.lobachevsky_add_pi, Hyperbolic.lobachevsky_neg, smul_eq_mul]
  ring

/-- The norm of `1 - exp (2πi x)` for `0 < x < 1`. -/
theorem norm_one_sub_exp {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ‖1 - Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)‖ = 2 * sin (π * x) := by
  have e : 1 - Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I) =
      -(Complex.exp (((π * x : ℝ) : ℂ) * Complex.I)) *
        (Complex.exp (((π * x : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-(((π * x : ℝ) : ℂ) * Complex.I))) := by
    rw [mul_sub, neg_mul, neg_mul, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, show (((2 * π * x : ℝ) : ℂ) * Complex.I) =
        ((π * x : ℝ) : ℂ) * Complex.I + ((π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    ring
  rw [e, norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
    Hyperbolic.norm_exp_sub_exp_neg, abs_of_pos (by have := sin_pi_mul_pos h0 h1; positivity)]

/-- The whole sum is `log N`. -/
theorem partialSum_pred {N : ℕ} (hN : 1 ≤ N) : partialSum N (N - 1) = log N := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have h := congrArg (fun z : ℂ => ‖z‖) (Complex.isPrimitiveRoot_exp (m + 1)
    (by omega)).prod_one_sub_pow_eq_order
  simp only [norm_prod] at h
  rw [show ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast] at h
  have h2 : ∀ k ∈ range m, ‖1 - Complex.exp (2 * π * Complex.I / (m + 1 : ℕ)) ^ (k + 1)‖ =
      2 * sin (π * (((k : ℝ) + 1) / (m + 1 : ℕ))) := by
    intro k hk
    rw [← norm_one_sub_exp (by positivity) ?_, ← Complex.exp_nat_mul]
    · congr 3
      push_cast
      field_simp
    · rw [div_lt_one (by positivity)]
      have := mem_range.1 hk
      exact_mod_cast Nat.succ_lt_succ this
  rw [prod_congr rfl h2] at h
  rw [partialSum, Nat.add_sub_cancel]
  conv_rhs => rw [← h]
  rw [log_prod]
  · rfl
  · intro k hk
    have := sin_pi_mul_pos (x := ((k : ℝ) + 1) / (m + 1 : ℕ)) (by positivity) (by
      rw [div_lt_one (by positivity)]
      exact_mod_cast Nat.succ_lt_succ (mem_range.1 hk))
    positivity

/-- The reflection of the partial sums. -/
theorem partialSum_add_partialSum {N n : ℕ} (hn : n < N) :
    partialSum N n + partialSum N (N - 1 - n) = log N := by
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  rw [← partialSum_pred (show 1 ≤ N by omega), show N - 1 = n + (N - 1 - n) by omega]
  simp only [partialSum, sum_range_add, Nat.add_sub_cancel_left, add_right_inj]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  rw [← logSin_one_sub]
  congr 1
  have hk' := mem_range.1 hk
  rw [eq_div_iff hN, sub_mul, div_mul_cancel₀ _ hN, one_mul, Nat.cast_add,
    Nat.cast_sub (show k ≤ N - 1 - n - 1 by omega), Nat.cast_sub (show 1 ≤ N - 1 - n by omega),
    Nat.cast_sub (show n ≤ N - 1 by omega), Nat.cast_sub (show 1 ≤ N by omega)]
  push_cast
  ring

/-- The Euler–Maclaurin form of twice a partial sum. -/
theorem exists_two_mul_partialSum_sub_le (K : ℕ) (hK : 1 ≤ K) :
    ∃ C, ∀ N n : ℕ, 2 * n ≥ N → n < N → ((n : ℝ) / N) ≤ 7 / 8 → 24 ≤ N →
      |2 * partialSum N n - log N - N *
        (EulerMaclaurin.primitiveSum tower K (1 / N) (n / N) -
          EulerMaclaurin.primitiveSum tower K (1 / N) (1 - n / N - 1 / N))| ≤
      C * (N : ℝ) ^ 2 * (1 / N) ^ K := by
  obtain ⟨B, hB, hBx⟩ := exists_tower_bound K
  refine ⟨(1 + ∑ j ∈ range K, |EulerMaclaurin.coeff j|) * B, fun N n hn2 hnN hn7 hN => ?_⟩
  set m := N - 1 - n with hm
  obtain ⟨d, hd⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hmx : (m : ℝ) / N = 1 - n / N - 1 / N := by
    rw [hm, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    field_simp
    ring
  have hnx : (m : ℝ) / N + d * (1 / N) = n / N := by
    rw [hd]; push_cast; ring
  have h24 : (1 : ℝ) / N ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  have hxn : (1 : ℝ) / 2 ≤ n / N := by
    rw [le_div_iff₀ hN0]
    have : (N : ℝ) ≤ 2 * n := by exact_mod_cast hn2
    linarith
  have hem := EulerMaclaurin.abs_sum_step_sub_le (a := 1 / 12) (b := 11 / 12)
    hasDerivAt_tower_of_mem hK hBx
    (show (0 : ℝ) ≤ 1 / N by positivity) (x := (m : ℝ) / N)
    ⟨by rw [hmx]; linarith, by rw [hmx]; linarith [show (0 : ℝ) ≤ 1 / N by positivity]⟩ (n := d)
    (by rw [hnx]; exact ⟨by linarith, by linarith⟩)
  rw [hnx, hmx] at hem
  have hsum : ∑ k ∈ range d, tower 1 (1 - (n : ℝ) / N - 1 / N + ((k : ℝ) + 1) * (1 / N)) =
      2 * partialSum N n - log N := by
    rw [← partialSum_add_partialSum hnN, ← hm]
    have : partialSum N n = partialSum N m +
        ∑ k ∈ range d, logSin ((((m + k : ℕ) : ℝ) + 1) / N) := by
      rw [hd, partialSum, sum_range_add]; rfl
    rw [this]
    have e : ∀ k ∈ range d, tower 1 (1 - (n : ℝ) / N - 1 / N + ((k : ℝ) + 1) * (1 / N)) =
        logSin ((((m + k : ℕ) : ℝ) + 1) / N) := fun k _ => by
      show iteratedDeriv 0 logSin _ = _
      rw [iteratedDeriv_zero, ← hmx]
      congr 1
      push_cast
      ring
    rw [sum_congr rfl e]
    ring
  rw [hsum] at hem
  have hd' : (d : ℝ) ≤ N := by exact_mod_cast (show d ≤ N by omega)
  have h2 := mul_le_mul_of_nonneg_left (hem.trans (mul_le_mul_of_nonneg_right hd' (by positivity)))
    hN0.le
  rw [← abs_of_pos hN0, ← abs_mul, abs_of_pos hN0] at h2
  refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
  · rw [← abs_neg]
    congr 1
    field_simp
    ring
  · ring

end VolumeConjecture.FigureEightExpansion
