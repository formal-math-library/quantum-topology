import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.LevelShear
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Radial profiles for pushing into the inner solid torus

The times of the levels as functions of the distance from the inner circle, the amplitudes of the
shears at that distance, and a family of increasing changes of the distance that fix the distances
up to `1/5` and end with all distances up to one below `3/5`.

## Main definitions

* `Canon.PretzelTwoThree.levelTime`
* `Canon.PretzelTwoThree.levelAmp`
* `Canon.PretzelTwoThree.pushRadius`
* `Canon.PretzelTwoThree.pullRadius`

## Main results

* `Canon.PretzelTwoThree.contDiff_levelAmp`
* `Canon.PretzelTwoThree.pushRadius_one_lt`
-/

noncomputable section

open Real Set Function
open scoped ContDiff Topology

namespace Canon.PretzelTwoThree

/-- The time in the first half period at which the model knot has the distance `r`. -/
def levelTime (r : ℝ) : ℝ := arcsin (r / (19 / 20)) / π

/-- The share of a step of the sides that is passed at the distance `r`. -/
def levelAmp (a b r : ℝ) : ℝ := step a b (levelTime r)

lemma continuous_levelTime : Continuous levelTime :=
  (continuous_arcsin.comp (continuous_id.div_const _)).div_const _

lemma monotone_levelTime : Monotone levelTime := fun _ _ h =>
  div_le_div_of_nonneg_right (monotone_arcsin (div_le_div_of_nonneg_right h (by norm_num)))
    pi_pos.le

lemma levelTime_knotRadius {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) (1 / 2)) :
    levelTime (knotRadius θ) = θ := by
  rw [levelTime, knotRadius, mul_div_cancel_left₀ _ (by norm_num : (19 : ℝ) / 20 ≠ 0),
    arcsin_sin (by nlinarith [pi_pos, h.1]) (by nlinarith [pi_pos, h.2]),
    mul_div_cancel_left₀ _ pi_ne_zero]

lemma levelTime_mem {r : ℝ} (h : 0 ≤ r) : levelTime r ∈ Icc (0 : ℝ) (1 / 2) :=
  ⟨div_nonneg (arcsin_nonneg.2 (by positivity)) pi_pos.le, by
    rw [levelTime, div_le_iff₀ pi_pos]; linarith [arcsin_le_pi_div_two (r / (19 / 20))]⟩

lemma knotRadius_levelTime {r : ℝ} (h : r ∈ Icc (0 : ℝ) (19 / 20)) :
    knotRadius (levelTime r) = r := by
  have h1 : r / (19 / 20) ≤ 1 := (div_le_one (by norm_num)).2 h.2
  have h0 : 0 ≤ r / (19 / 20) := div_nonneg h.1 (by norm_num)
  rw [knotRadius, levelTime, mul_div_cancel₀ _ pi_ne_zero, sin_arcsin (by linarith) h1]
  ring

lemma levelTime_le_of_le_knotRadius {r θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (1 / 2))
    (h : r ≤ knotRadius θ) : levelTime r ≤ θ :=
  levelTime_knotRadius hθ ▸ monotone_levelTime h

lemma le_levelTime_of_knotRadius_le {r θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (1 / 2))
    (h : knotRadius θ ≤ r) : θ ≤ levelTime r :=
  levelTime_knotRadius hθ ▸ monotone_levelTime h

lemma contDiff_levelAmp {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1 / 2) :
    ContDiff ℝ ∞ (levelAmp a b) := by
  refine contDiff_iff_contDiffAt.2 fun r => ?_
  rcases lt_trichotomy (r / (19 / 20)) (-1) with h | h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_id.div_const (19 / 20 : ℝ)).isOpen_preimage _ isOpen_Iio |>.mem_nhds
      (show r / (19 / 20) ∈ Iio (-1 : ℝ) from h)] with s hs
    refine step_of_le hab (le_trans ?_ ha.le)
    rw [levelTime, arcsin_of_le_neg_one (le_of_lt hs : s / (19 / 20) ≤ -1)]
    exact (div_nonpos_of_nonpos_of_nonneg (by linarith [pi_pos]) pi_pos.le)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_id.div_const (19 / 20 : ℝ)).isOpen_preimage _ isOpen_Iio |>.mem_nhds
      (show r / (19 / 20) ∈ Iio (0 : ℝ) by rw [mem_Iio, h]; norm_num)] with s hs
    exact step_of_le hab (le_trans (div_nonpos_of_nonpos_of_nonneg
      (arcsin_nonpos.2 (le_of_lt hs)) pi_pos.le) ha.le)
  rcases eq_or_ne (r / (19 / 20)) 1 with h1 | h1
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have hb' : b < levelTime r := by
      rw [levelTime, h1, arcsin_one, div_div, mul_comm, ← div_div, div_self pi_ne_zero]
      exact hb
    filter_upwards [continuous_levelTime.continuousAt.eventually (lt_mem_nhds hb')] with s hs
    exact step_of_ge hab hs.le
  · exact (contDiff_step a b).contDiffAt.comp r (((contDiffAt_arcsin (ne_of_gt h) h1).comp r
      (contDiffAt_id.div_const _)).div_const _)

lemma levelAmp_of_le {a b r : ℝ} (ha : 22 / 100 ≤ a) (hab : a < b) (hr : r ≤ 1 / 5) :
    levelAmp a b r = 0 :=
  step_of_le hab ((levelTime_le_of_le_knotRadius ⟨by norm_num, by norm_num⟩
    (by linarith [half_lt_knotRadius] : r ≤ knotRadius (22 / 100))).trans ha)

/-- The distance `r` moved towards the inner circle, up to the time `t`. -/
def pushRadius (t r : ℝ) : ℝ := r - smoothTransition t * (3 / 2) * expNegInvGlue (r - 1 / 5)

lemma contDiff_pushRadius : ContDiff ℝ ∞ fun p : ℝ × ℝ => pushRadius p.1 p.2 :=
  contDiff_snd.sub (((smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).mul
    (expNegInvGlue.contDiff.comp (contDiff_snd.sub contDiff_const)))

lemma contDiff_pushRadius_at (t : ℝ) : ContDiff ℝ ∞ (pushRadius t) :=
  contDiff_pushRadius.comp (contDiff_const.prodMk contDiff_id)

lemma pushRadius_zero (r : ℝ) : pushRadius 0 r = r := by
  simp [pushRadius, smoothTransition.zero]

lemma pushRadius_of_le (t : ℝ) {r : ℝ} (h : r ≤ 1 / 5) : pushRadius t r = r := by
  rw [pushRadius, expNegInvGlue.zero_of_nonpos (by linarith : r - 1 / 5 ≤ 0), mul_zero, sub_zero]

lemma pushRadius_le (t r : ℝ) : pushRadius t r ≤ r :=
  sub_le_self _ (mul_nonneg (mul_nonneg (smoothTransition.nonneg _) (by norm_num))
    (expNegInvGlue.nonneg _))

/-- The slope of the glueing function is less than `2/3`. -/
lemma inv_sq_mul_expNegInvGlue_lt (x : ℝ) : x⁻¹ ^ 2 * expNegInvGlue x < 2 / 3 := by
  rcases le_or_gt x 0 with h | h
  · simp [expNegInvGlue.zero_of_nonpos h]
  have hy : 0 < x⁻¹ := inv_pos.2 h
  have h1 : x⁻¹ / 2 ≤ exp (x⁻¹ / 2 - 1) := by
    linarith [add_one_le_exp (x⁻¹ / 2 - 1)]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [div_pow, sq (exp _), ← exp_add] at h2
  rw [show expNegInvGlue x = exp (-x⁻¹) by simp [expNegInvGlue, not_le.2 h]]
  calc x⁻¹ ^ 2 * exp (-x⁻¹) ≤ 4 * exp (x⁻¹ / 2 - 1 + (x⁻¹ / 2 - 1)) * exp (-x⁻¹) :=
        mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    _ = 4 * (exp (-1) * exp (-1)) := by
        rw [mul_assoc, ← exp_add, ← exp_add]; congr 2; ring
    _ < 2 / 3 := by
        have e := mul_lt_mul'' exp_neg_one_lt_d9 exp_neg_one_lt_d9 (exp_pos _).le (exp_pos _).le
        linarith

lemma exists_hasDerivAt_pushRadius (t r : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (pushRadius t) d r := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (r - 1 / 5)
  simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
    Polynomial.eval_pow, Polynomial.eval_X] at h
  have hp : HasDerivAt (pushRadius t) (1 - smoothTransition t * (3 / 2) *
      ((r - 1 / 5)⁻¹ ^ 2 * expNegInvGlue (r - 1 / 5))) r :=
    (hasDerivAt_id r).sub ((h.comp_sub_const r (1 / 5)).const_mul _)
  refine ⟨_, ?_, hp⟩
  have h1 := inv_sq_mul_expNegInvGlue_lt (r - 1 / 5)
  have h2 : smoothTransition t * ((r - 1 / 5)⁻¹ ^ 2 * expNegInvGlue (r - 1 / 5)) ≤
      (r - 1 / 5)⁻¹ ^ 2 * expNegInvGlue (r - 1 / 5) :=
    mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))
      (smoothTransition.le_one _)
  nlinarith

lemma strictMono_pushRadius (t : ℝ) : StrictMono (pushRadius t) :=
  strictMono_of_deriv_pos fun r => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_pushRadius t r
    exact h.deriv.symm ▸ hd

lemma surjective_pushRadius (t : ℝ) : Surjective (pushRadius t) := fun y => by
  have h : pushRadius t y ≤ y ∧ y ≤ pushRadius t (y + 2) := by
    refine ⟨pushRadius_le t y, ?_⟩
    have h1 : expNegInvGlue (y + 2 - 1 / 5) ≤ 1 := by
      rw [expNegInvGlue]; split_ifs with h
      · norm_num
      · exact exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))
    have h2 : smoothTransition t * expNegInvGlue (y + 2 - 1 / 5) ≤ 1 :=
      mul_le_one₀ (smoothTransition.le_one _) (expNegInvGlue.nonneg _) h1
    rw [pushRadius]
    linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : y ≤ y + 2)
    (contDiff_pushRadius_at t).continuous.continuousOn h
  exact ⟨x, hx⟩

/-- The inverse of the change of distance. -/
def pullRadius (t : ℝ) : ℝ → ℝ := invFun (pushRadius t)

lemma pullRadius_pushRadius (t r : ℝ) : pullRadius t (pushRadius t r) = r :=
  leftInverse_invFun (strictMono_pushRadius t).injective r

lemma pullRadius_of_le (t : ℝ) {r : ℝ} (h : r ≤ 1 / 5) : pullRadius t r = r := by
  conv_lhs => rw [← pushRadius_of_le t h]
  exact pullRadius_pushRadius t r

lemma contDiff_pullRadius (t : ℝ) : ContDiff ℝ ∞ (pullRadius t) := by
  set F := ((strictMono_pushRadius t).orderIsoOfSurjective _ (surjective_pushRadius t)).toHomeomorph
  choose d hd hder using exists_hasDerivAt_pushRadius t
  have hsymm : (pullRadius t) = F.symm := funext fun y => by
    obtain ⟨x, rfl⟩ := surjective_pushRadius t y
    rw [pullRadius_pushRadius]
    exact (F.symm_apply_apply x).symm
  rw [hsymm]
  exact F.contDiff_symm_deriv (fun r => (hd r).ne') hder (contDiff_pushRadius_at t)

lemma pushRadius_pos (t : ℝ) {r : ℝ} (h : 0 < r) : 0 < pushRadius t r := by
  have := strictMono_pushRadius t h
  rwa [pushRadius_of_le t (by norm_num : (0 : ℝ) ≤ 1 / 5)] at this

lemma fifth_lt_pushRadius (t : ℝ) {r : ℝ} (h : 1 / 5 < r) : 1 / 5 < pushRadius t r := by
  have := strictMono_pushRadius t h
  rwa [pushRadius_of_le t le_rfl] at this

/-- At the end every distance up to one is less than `3/5`. -/
lemma pushRadius_one_lt {r : ℝ} (h : r ≤ 1) : pushRadius 1 r < 3 / 5 := by
  refine lt_of_le_of_lt ((strictMono_pushRadius 1).monotone h) ?_
  rw [pushRadius, smoothTransition.one, one_mul,
    show expNegInvGlue (1 - 1 / 5) = exp (-1) * exp (-(1 / 4)) by
      rw [← exp_add]; norm_num [expNegInvGlue]]
  have h2 := add_one_le_exp (-(1 / 4) : ℝ)
  have h1 := exp_neg_one_gt_d9
  nlinarith

end Canon.PretzelTwoThree

end
