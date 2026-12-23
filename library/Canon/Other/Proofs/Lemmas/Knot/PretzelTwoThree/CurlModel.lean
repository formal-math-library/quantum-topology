import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CurledLoop
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.SelfCrossing

/-!
# The curl with one crossing

A loop that runs up right of the moving side, turns left over it, down on its left, and right
below it over itself, and then on as a graph. All of it is at one time but for the bump over the
crossing, and every piece that is not straight moves one of the two angles one way.

## Main definitions

* `Canon.PretzelTwoThree.curlPlane`
* `Canon.PretzelTwoThree.curlCrossing`

## Main results

* `Canon.PretzelTwoThree.isSelfCrossing_curlCrossing`
-/

noncomputable section

open Real Set Function
open scoped ContDiff Topology

namespace Canon.PretzelTwoThree

/-! ### Steps -/

variable {p q t : ℝ}

lemma hasDerivAt_step (p q t : ℝ) :
    HasDerivAt (step p q) (deriv (step p q) t) t :=
  ((contDiff_step p q).differentiable (by simp) t).hasDerivAt

lemma deriv_step_eq (p q t : ℝ) :
    deriv (step p q) t = deriv smoothTransition ((t - p) / (q - p)) * (1 / (q - p)) :=
  ((smoothTransition.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasDerivAt.comp
    (h₂ := smoothTransition) t (((hasDerivAt_id t).sub_const p).div_const _)).deriv

lemma deriv_step_nonneg (hpq : p < q) (t : ℝ) : 0 ≤ deriv (step p q) t :=
  (step_mono hpq).deriv_nonneg

lemma deriv_step_pos (hpq : p < q) (h : t ∈ Ioo p q) : 0 < deriv (step p q) t := by
  rw [deriv_step_eq]
  have h0 : 0 < q - p := sub_pos.2 hpq
  exact mul_pos (deriv_smoothTransition_pos (div_pos (by linarith [h.1]) h0)
    ((div_lt_one h0).2 (by linarith [h.2]))) (by positivity)

lemma deriv_step_of_off (hpq : p < q) (h : t ≤ p ∨ q ≤ t) : deriv (step p q) t = 0 := by
  rw [deriv_step_eq, deriv_smoothTransition_eq_zero, zero_mul]
  exact h.imp (fun h => div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    fun h => (one_le_div (by linarith)).2 (by linarith)

lemma step_mid (hpq : p < q) : step p q ((p + q) / 2) = 1 / 2 := by
  rw [step, show ((p + q) / 2 - p) / (q - p) = 1 / 2 by
    have := sub_ne_zero.2 hpq.ne'; field_simp; ring, smoothTransition_half]

lemma step_lt_half (hpq : p < q) (h : t < (p + q) / 2) : step p q t < 1 / 2 := by
  rcases le_or_gt t p with c | c
  · rw [step_of_le hpq c]; norm_num
  · exact step_mid hpq ▸ step_strictMonoOn hpq ⟨c.le, by linarith⟩ ⟨by linarith, by linarith⟩ h

lemma half_lt_step (hpq : p < q) (h : (p + q) / 2 < t) : 1 / 2 < step p q t := by
  rcases le_or_gt q t with c | c
  · rw [step_of_ge hpq c]; norm_num
  · exact step_mid hpq ▸ step_strictMonoOn hpq ⟨by linarith, by linarith⟩ ⟨by linarith, c.le⟩ h

/-! ### The shadow -/

/-- The graph that stands right of the moving side until after it and winds `n` times. -/
def curlBase (n a : ℤ) (t : ℝ) : ℝ :=
  5 / 6 + a + step (45 / 100) (65 / 100) t + ((n : ℝ) - 1) * step (85 / 100) (95 / 100) t

/-- How far the curl stands aside of the vertical. -/
def curlAside (t : ℝ) : ℝ :=
  -(1 / 6 * step (255 / 1000) (295 / 1000) t) +
    step (305 / 1000) (321 / 1000) t * (1 / 6 + (t - 325 / 1000)) +
      step (329 / 1000) (345 / 1000) t * (1 / 12 - (t - 325 / 1000)) -
        1 / 12 * step (350 / 1000) (365 / 1000) t

/-- The height of the curl. -/
def curlRise (t : ℝ) : ℝ :=
  t + step (262 / 1000) (274 / 1000) t * (33 / 100 - t) -
      16 / 100 * step (290 / 1000) (310 / 1000) t +
    step (335 / 1000) (350 / 1000) t * (t - 17 / 100)

/-- The shadow of the curl with one crossing, on one period. -/
def curlPlane (n a : ℤ) (t : ℝ) : ℝ × ℝ := (curlBase n a t + curlAside t, curlRise t)

variable {n a : ℤ}

lemma contDiff_curlBase : ContDiff ℝ ∞ (curlBase n a) :=
  (contDiff_const.add (contDiff_step _ _)).add (contDiff_const.mul (contDiff_step _ _))

lemma contDiff_curlPlane : ContDiff ℝ ∞ (curlPlane n a) := by
  have h := fun p q => contDiff_step p q
  have hu : ContDiff ℝ ∞ fun t : ℝ => t - 325 / 1000 := contDiff_id.sub contDiff_const
  exact (contDiff_curlBase.add ((((contDiff_const.mul (h _ _)).neg.add
    ((h _ _).mul (contDiff_const.add hu))).add ((h _ _).mul (contDiff_const.sub hu))).sub
      (contDiff_const.mul (h _ _)))).prodMk
    (((contDiff_id.add ((h _ _).mul (contDiff_const.sub contDiff_id))).sub
      (contDiff_const.mul (h _ _))).add ((h _ _).mul (contDiff_id.sub contDiff_const)))

lemma curlBase_of_le (h : t ≤ 45 / 100) : curlBase n a t = 5 / 6 + a := by
  rw [curlBase, step_of_le (by norm_num) h, step_of_le (by norm_num) (by linarith)]
  ring

lemma curlAside_of_off (h : t ≤ 255 / 1000 ∨ 365 / 1000 ≤ t) : curlAside t = 0 := by
  rcases h with h | h
  · rw [curlAside, step_of_le (a := 255 / 1000) (by norm_num) h,
      step_of_le (a := 305 / 1000) (by norm_num) (by linarith : t ≤ _),
      step_of_le (a := 329 / 1000) (by norm_num) (by linarith : t ≤ _),
      step_of_le (a := 350 / 1000) (by norm_num) (by linarith : t ≤ _)]
    ring
  · rw [curlAside, step_of_ge (a := 255 / 1000) (by norm_num) (by linarith : _ ≤ t),
      step_of_ge (a := 305 / 1000) (by norm_num) (by linarith : _ ≤ t),
      step_of_ge (a := 329 / 1000) (by norm_num) (by linarith : _ ≤ t),
      step_of_ge (a := 350 / 1000) (by norm_num) h]
    ring

lemma curlAside_of_early (h : t ≤ 305 / 1000) :
    curlAside t = -(1 / 6 * step (255 / 1000) (295 / 1000) t) := by
  rw [curlAside, step_of_le (a := 305 / 1000) (by norm_num) h,
    step_of_le (a := 329 / 1000) (by norm_num) (by linarith : t ≤ _),
    step_of_le (a := 350 / 1000) (by norm_num) (by linarith : t ≤ _)]
  ring

lemma curlAside_of_mid (h : t ∈ Icc (295 / 1000 : ℝ) (329 / 1000)) :
    curlAside t = -(1 / 6) + step (305 / 1000) (321 / 1000) t * (1 / 6 + (t - 325 / 1000)) := by
  rw [curlAside, step_of_ge (a := 255 / 1000) (by norm_num) h.1,
    step_of_le (a := 329 / 1000) (by norm_num) h.2,
    step_of_le (a := 350 / 1000) (by norm_num) (by linarith [h.2] : t ≤ _)]
  ring

lemma curlAside_of_late (h : t ∈ Icc (321 / 1000 : ℝ) (350 / 1000)) :
    curlAside t = t - 325 / 1000 +
      step (329 / 1000) (345 / 1000) t * (1 / 12 - (t - 325 / 1000)) := by
  rw [curlAside, step_of_ge (a := 255 / 1000) (by norm_num) (by linarith [h.1] : _ ≤ t),
    step_of_ge (a := 305 / 1000) (by norm_num) h.1,
    step_of_le (a := 350 / 1000) (by norm_num) h.2]
  ring

lemma curlAside_of_end (h : 345 / 1000 ≤ t) :
    curlAside t = 1 / 12 * (1 - step (350 / 1000) (365 / 1000) t) := by
  rw [curlAside, step_of_ge (a := 255 / 1000) (by norm_num) (by linarith : _ ≤ t),
    step_of_ge (a := 305 / 1000) (by norm_num) (by linarith : _ ≤ t),
    step_of_ge (a := 329 / 1000) (by norm_num) h]
  ring

lemma curlRise_of_le (h : t ≤ 262 / 1000) : curlRise t = t := by
  rw [curlRise, step_of_le (a := 262 / 1000) (by norm_num) h,
    step_of_le (a := 290 / 1000) (by norm_num) (by linarith : t ≤ _),
    step_of_le (a := 335 / 1000) (by norm_num) (by linarith : t ≤ _)]
  ring

lemma curlRise_of_ge (h : 350 / 1000 ≤ t) : curlRise t = t := by
  rw [curlRise, step_of_ge (a := 262 / 1000) (by norm_num) (by linarith : _ ≤ t),
    step_of_ge (a := 290 / 1000) (by norm_num) (by linarith : _ ≤ t),
    step_of_ge (a := 335 / 1000) (by norm_num) h]
  ring

lemma curlRise_of_turn (h : t ≤ 290 / 1000) :
    curlRise t = t + step (262 / 1000) (274 / 1000) t * (33 / 100 - t) := by
  rw [curlRise, step_of_le (a := 290 / 1000) (by norm_num) h,
    step_of_le (a := 335 / 1000) (by norm_num) (by linarith : t ≤ _)]
  ring

lemma curlRise_of_fall (h : t ∈ Icc (274 / 1000 : ℝ) (335 / 1000)) :
    curlRise t = 33 / 100 - 16 / 100 * step (290 / 1000) (310 / 1000) t := by
  rw [curlRise, step_of_ge (a := 262 / 1000) (by norm_num) h.1,
    step_of_le (a := 335 / 1000) (by norm_num) h.2]
  ring

lemma curlRise_of_climb (h : 310 / 1000 ≤ t) :
    curlRise t = 17 / 100 + step (335 / 1000) (350 / 1000) t * (t - 17 / 100) := by
  rw [curlRise, step_of_ge (a := 262 / 1000) (by norm_num) (by linarith : _ ≤ t),
    step_of_ge (a := 290 / 1000) (by norm_num) h]
  ring

lemma curlRise_turn_mem (h : t ∈ Icc (262 / 1000 : ℝ) (290 / 1000)) :
    t ≤ curlRise t ∧ curlRise t ≤ 33 / 100 := by
  rw [curlRise_of_turn h.2]
  have h0 := step_nonneg (262 / 1000) (274 / 1000) t
  have h1 := step_le_one (262 / 1000) (274 / 1000) t
  exact ⟨by nlinarith [h.2], by nlinarith [h.2]⟩

lemma curlRise_fall_mem (h : t ∈ Icc (290 / 1000 : ℝ) (335 / 1000)) :
    curlRise t ∈ Icc (17 / 100 : ℝ) (33 / 100) := by
  rw [curlRise_of_fall ⟨by linarith [h.1], h.2⟩]
  have h0 := step_nonneg (290 / 1000) (310 / 1000) t
  have h1 := step_le_one (290 / 1000) (310 / 1000) t
  constructor <;> linarith

lemma curlRise_climb_mem (h : 310 / 1000 ≤ t) : curlRise t ∈ Icc (17 / 100 : ℝ) t := by
  rw [curlRise_of_climb h]
  have h0 := step_nonneg (335 / 1000) (350 / 1000) t
  have h1 := step_le_one (335 / 1000) (350 / 1000) t
  constructor <;> nlinarith

/-- Above the angle of the moving side before the middle of the fall, below it after. -/
lemma quarter_lt_curlRise (h : t ∈ Ioo (1 / 4 : ℝ) (300 / 1000)) : 1 / 4 < curlRise t := by
  rcases le_or_gt t (262 / 1000) with c | c
  · rw [curlRise_of_le c]; exact h.1
  rcases le_or_gt t (290 / 1000) with d | d
  · linarith [(curlRise_turn_mem ⟨c.le, d⟩).1, h.1]
  · rw [curlRise_of_fall ⟨by linarith, by linarith [h.2]⟩]
    linarith [step_lt_half (p := 290 / 1000) (q := 310 / 1000) (by norm_num)
      (show t < (290 / 1000 + 310 / 1000) / 2 by linarith [h.2])]

lemma curlRise_lt_quarter (h : t ∈ Ioc (300 / 1000 : ℝ) (335 / 1000)) : curlRise t < 1 / 4 := by
  rw [curlRise_of_fall ⟨by linarith [h.1], h.2⟩]
  linarith [half_lt_step (p := 290 / 1000) (q := 310 / 1000) (by norm_num)
    (show (290 / 1000 + 310 / 1000) / 2 < t by linarith [h.1])]

/-- Right of the moving side before the middle of the turn, left of it on the fall. -/
lemma neg_twelfth_lt_curlAside (h : t < 275 / 1000) : -(1 / 12) < curlAside t := by
  rw [curlAside_of_early (by linarith)]
  linarith [step_lt_half (p := 255 / 1000) (q := 295 / 1000) (by norm_num)
    (show t < (255 / 1000 + 295 / 1000) / 2 by linarith)]

lemma curlAside_lt_neg_twelfth (h : t ∈ Ioc (275 / 1000 : ℝ) (310 / 1000)) :
    curlAside t < -(1 / 12) := by
  rcases le_or_gt t (305 / 1000) with c | c
  · rw [curlAside_of_early c]
    linarith [half_lt_step (p := 255 / 1000) (q := 295 / 1000) (by norm_num)
      (show (255 / 1000 + 295 / 1000) / 2 < t by linarith [h.1])]
  · rw [curlAside_of_mid ⟨by linarith, by linarith [h.2]⟩]
    nlinarith [step_lt_half (p := 305 / 1000) (q := 321 / 1000) (by norm_num)
      (show t < (305 / 1000 + 321 / 1000) / 2 by linarith [h.2]),
      step_nonneg (305 / 1000) (321 / 1000) t, h.2]

lemma curlAside_mid_mem (h : t ∈ Icc (295 / 1000 : ℝ) (321 / 1000)) :
    curlAside t ∈ Icc (-(1 / 6) : ℝ) (t - 325 / 1000) := by
  rw [curlAside_of_mid ⟨h.1, by linarith [h.2]⟩]
  have h0 := step_nonneg (305 / 1000) (321 / 1000) t
  have h1 := step_le_one (305 / 1000) (321 / 1000) t
  constructor <;> nlinarith [h.1]

lemma curlAside_late_mem (h : t ∈ Icc (321 / 1000 : ℝ) (350 / 1000)) :
    curlAside t ∈ Icc (t - 325 / 1000) (1 / 12 : ℝ) := by
  rw [curlAside_of_late h]
  have h0 := step_nonneg (329 / 1000) (345 / 1000) t
  have h1 := step_le_one (329 / 1000) (345 / 1000) t
  constructor <;> nlinarith [h.2]

lemma curlAside_mem (t : ℝ) : curlAside t ∈ Icc (-(1 / 6) : ℝ) (1 / 12) := by
  rcases le_or_gt t (305 / 1000) with c | c
  · rw [curlAside_of_early c]
    constructor <;> linarith [step_nonneg (255 / 1000) (295 / 1000) t,
      step_le_one (255 / 1000) (295 / 1000) t]
  rcases le_or_gt t (321 / 1000) with d | d
  · obtain ⟨h1, h2⟩ := curlAside_mid_mem ⟨by linarith, d⟩
    exact ⟨h1, by linarith⟩
  rcases le_or_gt t (350 / 1000) with e | e
  · obtain ⟨h1, h2⟩ := curlAside_late_mem ⟨d.le, e⟩
    exact ⟨by linarith, h2⟩
  · rw [curlAside_of_end (by linarith)]
    constructor <;> linarith [step_nonneg (350 / 1000) (365 / 1000) t,
      step_le_one (350 / 1000) (365 / 1000) t]

/-! ### The speeds -/

lemma hasDerivAt_curlAside (t : ℝ) :
    HasDerivAt curlAside (-(1 / 6 * deriv (step (255 / 1000) (295 / 1000)) t) +
      (deriv (step (305 / 1000) (321 / 1000)) t * (1 / 6 + (t - 325 / 1000)) +
        step (305 / 1000) (321 / 1000) t) +
      (deriv (step (329 / 1000) (345 / 1000)) t * (1 / 12 - (t - 325 / 1000)) -
        step (329 / 1000) (345 / 1000) t) -
      1 / 12 * deriv (step (350 / 1000) (365 / 1000)) t) t := by
  have hu : HasDerivAt (fun t : ℝ => t - 325 / 1000) 1 t := (hasDerivAt_id t).sub_const _
  exact (((((hasDerivAt_step _ _ t).const_mul (1 / 6)).neg.add
    ((hasDerivAt_step _ _ t).mul (hu.const_add (1 / 6)))).add
    ((hasDerivAt_step _ _ t).mul (hu.const_sub (1 / 12)))).sub
      ((hasDerivAt_step _ _ t).const_mul (1 / 12))).congr_deriv (by ring)

lemma hasDerivAt_curlRise (t : ℝ) :
    HasDerivAt curlRise (1 + (deriv (step (262 / 1000) (274 / 1000)) t * (33 / 100 - t) -
      step (262 / 1000) (274 / 1000) t) -
      16 / 100 * deriv (step (290 / 1000) (310 / 1000)) t +
      (deriv (step (335 / 1000) (350 / 1000)) t * (t - 17 / 100) +
        step (335 / 1000) (350 / 1000) t)) t := by
  exact ((((hasDerivAt_id t).add ((hasDerivAt_step _ _ t).mul
    ((hasDerivAt_id t).const_sub (33 / 100)))).sub
    ((hasDerivAt_step _ _ t).const_mul (16 / 100))).add
    ((hasDerivAt_step _ _ t).mul ((hasDerivAt_id t).sub_const (17 / 100)))).congr_deriv
      (by simp only [id]; ring)

lemma deriv_curlRise_pos (h : t < 274 / 1000 ∨ 335 / 1000 < t) : 0 < deriv curlRise t := by
  rw [(hasDerivAt_curlRise t).deriv]
  rcases h with h | h
  · rw [deriv_step_of_off (p := 290 / 1000) (by norm_num) (.inl (by linarith)),
      deriv_step_of_off (p := 335 / 1000) (by norm_num) (.inl (by linarith)),
      step_of_le (a := 335 / 1000) (by norm_num) (by linarith : t ≤ _)]
    have h1 := step_lt_one (a := 262 / 1000) (b := 274 / 1000) (by norm_num) h
    nlinarith [deriv_step_nonneg (p := 262 / 1000) (q := 274 / 1000) (by norm_num) t]
  · rw [deriv_step_of_off (p := 262 / 1000) (by norm_num) (.inr (by linarith)),
      step_of_ge (a := 262 / 1000) (by norm_num) (by linarith : _ ≤ t),
      deriv_step_of_off (p := 290 / 1000) (by norm_num) (.inr (by linarith))]
    nlinarith [step_pos (a := 335 / 1000) (b := 350 / 1000) (by norm_num) h,
      deriv_step_nonneg (p := 335 / 1000) (q := 350 / 1000) (by norm_num) t]

lemma deriv_curlRise_fall (h : t ∈ Icc (274 / 1000 : ℝ) (335 / 1000)) :
    deriv curlRise t = -(16 / 100 * deriv (step (290 / 1000) (310 / 1000)) t) := by
  rw [(hasDerivAt_curlRise t).deriv,
    deriv_step_of_off (p := 262 / 1000) (by norm_num) (.inr h.1),
    step_of_ge (a := 262 / 1000) (by norm_num) h.1,
    deriv_step_of_off (p := 335 / 1000) (by norm_num) (.inl h.2),
    step_of_le (a := 335 / 1000) (by norm_num) h.2]
  ring

lemma deriv_curlAside_early (h : t ≤ 305 / 1000) :
    deriv curlAside t = -(1 / 6 * deriv (step (255 / 1000) (295 / 1000)) t) := by
  rw [(hasDerivAt_curlAside t).deriv,
    deriv_step_of_off (p := 305 / 1000) (by norm_num) (.inl h),
    step_of_le (a := 305 / 1000) (by norm_num) h,
    deriv_step_of_off (p := 329 / 1000) (by norm_num) (.inl (by linarith)),
    step_of_le (a := 329 / 1000) (by norm_num) (by linarith : t ≤ _),
    deriv_step_of_off (p := 350 / 1000) (by norm_num) (.inl (by linarith))]
  ring

lemma deriv_curlAside_pos (h : t ∈ Ioo (305 / 1000 : ℝ) (345 / 1000)) :
    0 < deriv curlAside t := by
  rw [(hasDerivAt_curlAside t).deriv,
    deriv_step_of_off (p := 255 / 1000) (by norm_num) (.inr (by linarith [h.1])),
    deriv_step_of_off (p := 350 / 1000) (by norm_num) (.inl (by linarith [h.2]))]
  have d1 := deriv_step_nonneg (p := 305 / 1000) (q := 321 / 1000) (by norm_num) t
  have d2 := deriv_step_nonneg (p := 329 / 1000) (q := 345 / 1000) (by norm_num) t
  have q1 := mul_nonneg d1 (show (0 : ℝ) ≤ 1 / 6 + (t - 325 / 1000) by linarith [h.1])
  have q2 := mul_nonneg d2 (show (0 : ℝ) ≤ 1 / 12 - (t - 325 / 1000) by linarith [h.2])
  rcases lt_or_ge t (321 / 1000) with c | c
  · rw [step_of_le (a := 329 / 1000) (by norm_num) (by linarith : t ≤ _)]
    linarith [step_pos (a := 305 / 1000) (b := 321 / 1000) (by norm_num) h.1]
  · rw [step_of_ge (a := 305 / 1000) (by norm_num) c]
    linarith [step_lt_one (a := 329 / 1000) (b := 345 / 1000) (by norm_num) h.2]

lemma strictMonoOn_curlAside : StrictMonoOn curlAside (Icc (305 / 1000 : ℝ) (345 / 1000)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t _ => (hasDerivAt_curlAside t).continuousAt.continuousWithinAt) fun t ht =>
      deriv_curlAside_pos (by rwa [interior_Icc] at ht)

lemma strictMonoOn_curlRise : StrictMonoOn curlRise (Ici (335 / 1000 : ℝ)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun t _ => (hasDerivAt_curlRise t).continuousAt.continuousWithinAt) fun t ht =>
      deriv_curlRise_pos (.inr (by rwa [interior_Ici] at ht))

/-- The shadow never rests. -/
lemma deriv_curlPlane_ne (t : ℝ) : deriv (fun u => curlBase n a u + curlAside u) t ≠ 0 ∨
    deriv curlRise t ≠ 0 := by
  have hX : deriv (fun u => curlBase n a u + curlAside u) t = deriv (curlBase n a) t + deriv curlAside t :=
    (((contDiff_curlBase (n := n) (a := a)).differentiable (by simp) t).hasDerivAt.add
      (hasDerivAt_curlAside t).differentiableAt.hasDerivAt).deriv
  have hB : t ≤ 45 / 100 → deriv (curlBase n a) t = 0 := fun h => by
    have e : HasDerivAt (curlBase n a) (deriv (step (45 / 100) (65 / 100)) t +
        ((n : ℝ) - 1) * deriv (step (85 / 100) (95 / 100)) t) t :=
      ((hasDerivAt_step _ _ t).const_add (5 / 6 + (a : ℝ))).add
        ((hasDerivAt_step _ _ t).const_mul _)
    rw [e.deriv, deriv_step_of_off (by norm_num) (.inl h),
      deriv_step_of_off (by norm_num) (.inl (by linarith))]
    ring
  rcases lt_or_ge t (274 / 1000) with c | c
  · exact .inr (deriv_curlRise_pos (.inl c)).ne'
  rcases lt_or_ge (335 / 1000) t with d | d
  · exact .inr (deriv_curlRise_pos (.inr d)).ne'
  rcases lt_or_ge t (295 / 1000) with e | e
  · refine .inl (ne_of_lt ?_)
    rw [hX, hB (by linarith), deriv_curlAside_early (by linarith)]
    linarith [deriv_step_pos (p := 255 / 1000) (q := 295 / 1000) (by norm_num)
      ⟨by linarith, e⟩]
  rcases lt_or_ge t (310 / 1000) with g | g
  · refine .inr (ne_of_lt ?_)
    rw [deriv_curlRise_fall ⟨c, d⟩]
    linarith [deriv_step_pos (p := 290 / 1000) (q := 310 / 1000) (by norm_num)
      ⟨by linarith, g⟩]
  · refine .inl (ne_of_gt ?_)
    rw [hX, hB (by linarith), zero_add]
    exact deriv_curlAside_pos ⟨by linarith, by linarith⟩

/-! ### One crossing -/

lemma curlRise_mem (h : t ∈ Ico (0 : ℝ) 1) : curlRise t ∈ Ico (0 : ℝ) 1 := by
  rcases le_or_gt t (262 / 1000) with c | c
  · rwa [curlRise_of_le c]
  rcases le_or_gt t (290 / 1000) with d | d
  · obtain ⟨h1, h2⟩ := curlRise_turn_mem ⟨c.le, d⟩
    exact ⟨by linarith, by linarith⟩
  rcases le_or_gt t (335 / 1000) with e | e
  · obtain ⟨h1, h2⟩ := curlRise_fall_mem ⟨d.le, e⟩
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := curlRise_climb_mem (t := t) (by linarith)
    exact ⟨by linarith, by linarith [h.2]⟩

/-- The shadow comes to a point twice only at the crossing. -/
lemma curlPlane_eq_or {p q : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) (hq : q ∈ Ico (0 : ℝ) 1) (hpq : p < q)
    {k l : ℤ} (h : curlPlane n a p = curlPlane n a q + ((k : ℝ), (l : ℝ))) :
    p = 17 / 100 ∧ q = 325 / 1000 := by
  simp only [curlPlane, Prod.mk_add_mk, Prod.mk.injEq] at h
  obtain ⟨hx, hw⟩ := h
  have hl : l = 0 := by
    obtain ⟨p1, p2⟩ := curlRise_mem hp
    obtain ⟨q1, q2⟩ := curlRise_mem hq
    have a1 : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith)
    have a2 : l < 1 := by exact_mod_cast (show (l : ℝ) < 1 by linarith)
    omega
  rw [hl, Int.cast_zero, add_zero] at hw
  rcases le_or_gt q (262 / 1000) with c | c
  · rw [curlRise_of_le (hpq.le.trans c), curlRise_of_le c] at hw
    exact absurd hw hpq.ne
  rcases le_or_gt (350 / 1000) q with d | d
  · rw [curlRise_of_ge d] at hw
    rcases le_or_gt (350 / 1000) p with d' | d'
    · rw [curlRise_of_ge d'] at hw
      exact absurd hw hpq.ne
    refine absurd hw (ne_of_lt ?_)
    rcases le_or_gt p (262 / 1000) with e | e
    · rw [curlRise_of_le e]; linarith
    rcases le_or_gt p (290 / 1000) with f | f
    · linarith [(curlRise_turn_mem ⟨e.le, f⟩).2]
    rcases le_or_gt p (335 / 1000) with g | g
    · linarith [(curlRise_fall_mem ⟨f.le, g⟩).2]
    · linarith [(curlRise_climb_mem (t := p) (by linarith)).2]
  -- both stand in the flat stretch of the base
  have hq17 : 17 / 100 ≤ curlRise q := by
    rcases le_or_gt q (290 / 1000) with e | e
    · linarith [(curlRise_turn_mem ⟨c.le, e⟩).1]
    rcases le_or_gt q (335 / 1000) with f | f
    · exact (curlRise_fall_mem ⟨e.le, f⟩).1
    · exact (curlRise_climb_mem (t := q) (by linarith)).1
  have hp10 : 1 / 10 < p := by
    by_contra hh
    push Not at hh
    rw [curlRise_of_le (by linarith)] at hw
    linarith
  have hB : curlBase n a p = curlBase n a q := by
    rw [curlBase_of_le (by linarith), curlBase_of_le (by linarith)]
  obtain rfl : k = 0 := by
    obtain ⟨p1, p2⟩ := curlAside_mem p
    obtain ⟨q1, q2⟩ := curlAside_mem q
    have a1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
    have a2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
    omega
  have hs : curlAside p = curlAside q := by
    rw [Int.cast_zero, add_zero] at hx
    linarith
  have anti : StrictAntiOn curlRise (Icc (290 / 1000 : ℝ) (310 / 1000)) := fun u hu v hv huv => by
    rw [curlRise_of_fall (t := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      curlRise_of_fall (t := v) ⟨by linarith [hv.1], by linarith [hv.2]⟩]
    linarith [step_strictMonoOn (a := 290 / 1000) (b := 310 / 1000) (by norm_num) hu hv huv]
  rcases le_or_gt q (295 / 1000) with e | e
  · rw [curlAside_of_early (by linarith), curlAside_of_early (by linarith)] at hs
    rcases le_or_gt p (255 / 1000) with f | f
    · rw [step_of_le (a := 255 / 1000) (by norm_num) f] at hs
      linarith [step_pos (a := 255 / 1000) (b := 295 / 1000) (by norm_num)
        (show 255 / 1000 < q by linarith)]
    · linarith [step_strictMonoOn (a := 255 / 1000) (b := 295 / 1000) (by norm_num)
        ⟨f.le, by linarith⟩ ⟨by linarith, e⟩ hpq]
  rcases le_or_gt q (305 / 1000) with f | f
  · rw [curlAside_of_early (by linarith), curlAside_of_early f,
      step_of_ge (a := 255 / 1000) (by norm_num) e.le] at hs
    have hp295 : 295 / 1000 ≤ p := by
      by_contra hh
      push Not at hh
      linarith [step_lt_one (a := 255 / 1000) (b := 295 / 1000) (by norm_num) hh]
    exact absurd hw (ne_of_gt (anti ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hpq))
  have hqa : q ≤ 345 / 1000 → 305 / 1000 ≤ p → False := fun g hp' =>
    absurd hs (strictMonoOn_curlAside ⟨hp', by linarith⟩ ⟨f.le, g⟩ hpq).ne
  rcases le_or_gt q (310 / 1000) with g | g
  · rcases le_or_gt (305 / 1000) p with i | i
    · exact (hqa (by linarith) i).elim
    rcases le_or_gt (290 / 1000) p with j | j
    · exact absurd hw (ne_of_gt (anti ⟨j, by linarith⟩ ⟨by linarith, g⟩ hpq))
    have hq25 := curlRise_lt_quarter (t := q) ⟨by linarith, by linarith⟩
    rcases le_or_gt p (262 / 1000) with m | m
    · rw [curlRise_of_le m] at hw
      rw [curlAside_of_off (t := p) (.inl (by linarith))] at hs
      linarith [curlAside_lt_neg_twelfth (t := q) ⟨by linarith, g⟩]
    · linarith [(curlRise_turn_mem ⟨m.le, j.le⟩).1]
  rcases le_or_gt q (335 / 1000) with i | i
  · rw [curlRise_of_climb g.le, step_of_le (a := 335 / 1000) (by norm_num) i, zero_mul,
      add_zero] at hw
    rcases le_or_gt (305 / 1000) p with j | j
    · exact (hqa (by linarith) j).elim
    rcases le_or_gt p (262 / 1000) with m | m
    · rw [curlRise_of_le m] at hw
      refine ⟨hw, strictMonoOn_curlAside.injOn ⟨by linarith, by linarith⟩ (by norm_num) ?_⟩
      rw [← hs, curlAside_of_off (.inl (by linarith)),
        curlAside_of_late (t := 325 / 1000) (by norm_num),
        step_of_le (a := 329 / 1000) (by norm_num) (by norm_num)]
      ring
    rcases le_or_gt p (290 / 1000) with o | o
    · linarith [(curlRise_turn_mem ⟨m.le, o⟩).1]
    · have h2 := anti ⟨o.le, by linarith⟩ (right_mem_Icc.2 (by norm_num)) (show p < 310 / 1000 by
        linarith)
      rw [curlRise_of_fall (t := 310 / 1000) (by norm_num),
        step_of_ge (a := 290 / 1000) (by norm_num) le_rfl] at h2
      linarith
  · rcases le_or_gt p (335 / 1000) with j | j
    · rcases le_or_gt p (305 / 1000) with m | m
      · have := curlAside_of_early m
        linarith [step_nonneg (255 / 1000) (295 / 1000) p,
          (curlAside_late_mem (t := q) ⟨by linarith, d.le⟩).1]
      rcases le_or_gt q (345 / 1000) with o | o
      · exact (hqa o m.le).elim
      · rw [curlAside_of_end o.le, step_of_le (a := 350 / 1000) (by norm_num) d.le] at hs
        have h2 := strictMonoOn_curlAside ⟨m.le, by linarith⟩ (right_mem_Icc.2 (by norm_num))
          (show p < 345 / 1000 by linarith)
        linarith [(curlAside_mem (345 / 1000)).2]
    · exact absurd hw (strictMonoOn_curlRise (mem_Ici.2 j.le) (mem_Ici.2 i.le) hpq).ne

/-- The shadow passes neither side. -/
lemma isSideFree_curlPlane (ht : t ∈ Ico (0 : ℝ) 1) : IsSideFree (curlPlane n a t) := fun k l => by
  obtain ⟨w1, w2⟩ := curlRise_mem ht
  simp only [curlPlane, ne_eq, Prod.mk.injEq, not_and]
  refine ⟨fun hx hy => ?_, fun hx hy => ?_⟩
  all_goals
    have hl : l = 0 := by
      have a1 : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith)
      have a2 : l < 1 := by exact_mod_cast (show (l : ℝ) < 1 by linarith)
      omega
    rw [hl, Int.cast_zero, add_zero] at hy
  · have key : ∀ c : ℝ, curlBase n a t + curlAside t = 3 / 4 + (a : ℝ) + c → 0 < |c| → |c| < 1 →
        False := fun c e h0 h1 => by
      have hk : ((k - a : ℤ) : ℝ) = c := by push_cast; linarith
      rw [← hk, ← Int.cast_abs] at h0 h1
      have : 0 < |k - a| ∧ |k - a| < 1 := ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
      omega
    rcases le_or_gt t (262 / 1000) with c | c
    · rw [curlRise_of_le c] at hy
      subst hy
      refine key (1 / 12) ?_ (by norm_num) (by norm_num)
      rw [curlBase_of_le (by norm_num), curlAside_of_off (.inl (by norm_num))]
      ring
    rcases lt_trichotomy t (300 / 1000) with d | d | d
    · linarith [quarter_lt_curlRise ⟨by linarith, d⟩]
    · subst d
      refine key (-(1 / 12)) ?_ (by norm_num) (by norm_num)
      rw [curlBase_of_le (by norm_num), curlAside_of_early (by norm_num),
        step_of_ge (a := 255 / 1000) (by norm_num) (by norm_num)]
      ring
    rcases le_or_gt t (335 / 1000) with e | e
    · linarith [curlRise_lt_quarter ⟨d, e⟩]
    rcases le_or_gt (350 / 1000) t with f | f
    · rw [curlRise_of_ge f] at hy
      linarith
    obtain ⟨a1, a2⟩ := curlAside_late_mem (t := t) ⟨by linarith, f.le⟩
    refine key (1 / 12 + curlAside t) ?_ ?_ ?_
    · rw [curlBase_of_le (by linarith)]; ring
    all_goals rw [abs_of_pos (by linarith : 0 < 1 / 12 + curlAside t)]; linarith
  · have h34 : t = 3 / 4 := by
      rcases le_or_gt t (262 / 1000) with c | c
      · rwa [curlRise_of_le c] at hy
      rcases le_or_gt t (290 / 1000) with d | d
      · linarith [(curlRise_turn_mem ⟨c.le, d⟩).2]
      rcases le_or_gt t (335 / 1000) with e | e
      · linarith [(curlRise_fall_mem ⟨d.le, e⟩).2]
      rcases le_or_gt (350 / 1000) t with f | f
      · rwa [curlRise_of_ge f] at hy
      · linarith [(curlRise_climb_mem (t := t) (by linarith)).2]
    subst h34
    rw [curlAside_of_off (.inr (by norm_num)), add_zero, curlBase,
      step_of_ge (a := 45 / 100) (by norm_num) (by norm_num),
      step_of_le (a := 85 / 100) (by norm_num) (by norm_num)] at hx
    have hk : (12 * (k - a - 1) : ℤ) = 7 := by
      exact_mod_cast (show ((12 * (k - a - 1) : ℤ) : ℝ) = 7 by push_cast; linarith)
    omega

/-! ### The knot -/

/-- The curl with one crossing, on one period. -/
def curlLift (n a : ℤ) (t : ℝ) : ℝ × ℝ × ℝ :=
  ((curlPlane n a t).1, (curlPlane n a t).2,
    20 / 100 + 1 / 100 * Skein.bend (((t - 325 / 1000) / (2 / 1000)) ^ 2))

/-- The curl with one crossing. -/
def curlCrossing (n a : ℤ) : ℝ → ℝ × ℝ × ℝ :=
  unitRepeat ((n : ℝ), ((1 : ℤ) : ℝ), 0) (curlLift n a)

lemma bend_eq_zero_off (h : 2 / 1000 / 2 ≤ |t|) : Skein.bend ((t / (2 / 1000)) ^ 2) = 0 := by
  refine Skein.bend_eq_zero ?_
  rw [← sq_abs, abs_div, abs_of_pos (show (0 : ℝ) < 2 / 1000 by norm_num), div_pow,
    le_div_iff₀ (by norm_num)]
  nlinarith [sq_abs t, abs_nonneg t]

lemma contDiff_curlLift : ContDiff ℝ ∞ (curlLift n a) :=
  contDiff_curlPlane.fst.prodMk (contDiff_curlPlane.snd.prodMk (contDiff_const.add
    (contDiff_const.mul
      (Skein.contDiff_bend.comp (((contDiff_id.sub contDiff_const).div_const _).pow 2)))))

lemma eventually_curlPlane_add_one :
    ∀ᶠ x in 𝓝 (0 : ℝ), curlPlane n a (x + 1) = curlPlane n a x + ((n : ℝ), 1) := by
  filter_upwards [Ioo_mem_nhds (show (-1 / 50 : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1 / 50 by norm_num)] with x hx
  have e1 : curlAside (x + 1) = 0 := curlAside_of_off (.inr (by linarith [hx.1]))
  have e2 : curlAside x = 0 := curlAside_of_off (.inl (by linarith [hx.2]))
  simp only [curlPlane, e1, e2, Prod.mk_add_mk, curlBase_of_le (show x ≤ 45 / 100 by linarith [hx.2]),
    curlRise_of_le (show x ≤ 262 / 1000 by linarith [hx.2]),
    curlRise_of_ge (show 350 / 1000 ≤ x + 1 by linarith [hx.1])]
  rw [curlBase, step_of_ge (a := 45 / 100) (by norm_num) (by linarith [hx.1] : _ ≤ x + 1),
    step_of_ge (a := 85 / 100) (by norm_num) (by linarith [hx.1] : _ ≤ x + 1)]
  exact Prod.ext (by simp) (by simp)

lemma eventually_curlLift_add_one :
    ∀ᶠ x in 𝓝 (0 : ℝ), curlLift n a (x + 1) = curlLift n a x + ((n : ℝ), ((1 : ℤ) : ℝ), 0) := by
  filter_upwards [eventually_curlPlane_add_one (n := n) (a := a),
    Ioo_mem_nhds (show (-1 / 50 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 50 by norm_num)]
    with x hx hx'
  simp only [curlLift, hx, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Int.cast_one,
    bend_eq_zero_off (t := x + 1 - 325 / 1000) (le_abs.2 (.inl (by linarith [hx'.1]))),
    bend_eq_zero_off (t := x - 325 / 1000) (le_abs.2 (.inr (by linarith [hx'.2]))), add_zero]

lemma curlLift_time_mem (t : ℝ) : (curlLift n a t).2.2 ∈ Icc (20 / 100 : ℝ) (21 / 100) := by
  have h1 := Skein.bend_nonneg (((t - 325 / 1000) / (2 / 1000)) ^ 2)
  have h2 := Skein.bend_le (((t - 325 / 1000) / (2 / 1000)) ^ 2)
  simp only [curlLift]
  constructor <;> linarith

lemma curlCrossing_injOn {p q : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) (hq : q ∈ Ico (0 : ℝ) 1) {k l : ℤ}
    (h : curlLift n a p = curlLift n a q + ((k : ℝ), (l : ℝ), 0)) : p = q := by
  wlog hle : p ≤ q generalizing p q k l
  · exact (this hq hp (k := -k) (l := -l) (by rw [h]; ext <;> simp) (le_of_not_ge hle)).symm
  rcases hle.eq_or_lt with e | e
  · exact e
  simp only [curlLift, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at h
  obtain ⟨hx, hw, ht⟩ := h
  obtain ⟨rfl, rfl⟩ := curlPlane_eq_or hp hq e (Prod.ext hx hw)
  rw [bend_eq_zero_off (by norm_num), sub_self, zero_div, zero_pow two_ne_zero] at ht
  linarith [Skein.bend_pos (s := 0) (by norm_num)]

theorem isSelfCrossing_curlCrossing (n a : ℤ) :
    IsSelfCrossing (curlCrossing n a) (5 / 6 + (a : ℝ), 17 / 100, 20 / 100) (1 / 100) (2 / 1000)
      (4 / 1000) (17 / 100) (325 / 1000) n 1 where
  knot := isStraightKnot_unitRepeat contDiff_curlLift eventually_curlLift_add_one
    (fun t _ => ⟨by linarith [(curlLift_time_mem (n := n) (a := a) t).1],
      by linarith [(curlLift_time_mem (n := n) (a := a) t).2]⟩)
    (fun p hp q hq k l h => curlCrossing_injOn hp hq h) fun t _ => by
      have hd : HasDerivAt (curlLift n a) (deriv (fun u => curlBase n a u + curlAside u) t,
          deriv curlRise t, deriv (fun u => (curlLift n a u).2.2) t) t :=
        ((contDiff_curlPlane.fst.differentiable (by simp) t).hasDerivAt).prodMk
          ((contDiff_curlPlane.snd.differentiable (by simp) t).hasDerivAt.prodMk
            (contDiff_curlLift.snd.snd.differentiable (by simp) t).hasDerivAt)
      rw [hd.deriv]
      exact deriv_curlPlane_ne t
  avoids t k l := by
    have h := isSideFree_curlPlane (n := n) (a := a)
      (t := Int.fract t) ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    have := h (k - ⌊t⌋ * n) (l - ⌊t⌋)
    simp only [curlCrossing, unitRepeat, curlLift, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Int.cast_one, mul_one, ne_eq, Prod.ext_iff, Int.cast_sub,
      Int.cast_mul] at this ⊢
    exact ⟨fun e => this.1 ⟨by linarith [e.1], by linarith [e.2]⟩,
      fun e => this.2 ⟨by linarith [e.1], by linarith [e.2]⟩⟩
  add_one t := unitRepeat_add_one _ _ t
  window := by
    refine ⟨.inr rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      fun u w hu hw k l => ?_⟩
    obtain ⟨u1, u2⟩ := abs_le.1 hu
    obtain ⟨w1, w2⟩ := abs_le.1 hw
    simp only [ne_eq, Prod.mk.injEq, not_and]
    refine ⟨fun _ e => ?_, fun _ e => ?_⟩
    · have h1 : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith)
      have h2 : l < 0 := by exact_mod_cast (show (l : ℝ) < 0 by linarith)
      omega
    · have h1 : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith)
      have h2 : l < 0 := by exact_mod_cast (show (l : ℝ) < 0 by linarith)
      omega
  scale := by norm_num
  radius := by norm_num
  le₁ := by norm_num
  lt₂ := by norm_num
  vertical t ht := by
    obtain ⟨t1, t2⟩ := abs_le.1 ht
    rw [curlCrossing, unitRepeat, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩,
      Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩]
    simp only [curlLift, curlPlane, curlBase_of_le (show t ≤ 45 / 100 by linarith),
      curlAside_of_off (t := t) (.inl (by linarith)), curlRise_of_le (show t ≤ 262 / 1000 by linarith),
      bend_eq_zero_off (t := t - 325 / 1000) (le_abs.2 (.inr (by linarith)))]
    simp
  level t ht := by
    obtain ⟨t1, t2⟩ := abs_le.1 ht
    rw [curlCrossing, unitRepeat, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩,
      Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩]
    simp only [curlLift, curlPlane, curlBase_of_le (show t ≤ 45 / 100 by linarith),
      curlAside_of_late (t := t) ⟨by linarith, by linarith⟩,
      curlRise_of_climb (show 310 / 1000 ≤ t by linarith),
      step_of_le (a := (329 / 1000 : ℝ)) (b := 345 / 1000) (t := t) (by norm_num) (by linarith),
      step_of_le (a := (335 / 1000 : ℝ)) (b := 350 / 1000) (t := t) (by norm_num) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  exclusive t k l hu hw := by
    refine ⟨⌊t⌋, ?_⟩
    rw [← show Int.fract t + ⌊t⌋ = t from Int.fract_add_floor t] at hu hw
    simp only [curlCrossing, unitRepeat, curlLift, curlPlane, Int.fract_add_floor, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_one, mul_one] at hu hw
    set z := Int.fract t with hz
    have hz01 : z ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    obtain ⟨u1, u2⟩ := abs_le.1 hu
    obtain ⟨w1, w2⟩ := abs_le.1 hw
    obtain ⟨r1, r2⟩ := curlRise_mem hz01
    have hl : (⌊t⌋ : ℝ) + l = 0 := by
      have a1 : (-1 : ℤ) < ⌊t⌋ + l := by exact_mod_cast (show (-1 : ℝ) < ⌊t⌋ + l by linarith)
      have a2 : ⌊t⌋ + l < 1 := by exact_mod_cast (show (⌊t⌋ : ℝ) + l < 1 by linarith)
      exact_mod_cast (show ⌊t⌋ + l = 0 by omega)
    have et : t = z + ⌊t⌋ := (Int.fract_add_floor t).symm
    rcases le_or_gt z (262 / 1000) with c | c
    · rw [curlRise_of_le c] at w1 w2
      exact .inl (abs_le.2 ⟨by linarith, by linarith⟩)
    rcases le_or_gt z (290 / 1000) with d | d
    · linarith [(curlRise_turn_mem ⟨c.le, d⟩).1]
    rcases le_or_gt (350 / 1000) z with e | e
    · rw [curlRise_of_ge e] at w1 w2
      linarith
    rw [curlBase_of_le (by linarith)] at u1 u2
    have hk : (⌊t⌋ : ℝ) * n + k = 0 := by
      obtain ⟨a1, a2⟩ := curlAside_mem z
      have b1 : (-1 : ℤ) < ⌊t⌋ * n + k := by
        exact_mod_cast (show (-1 : ℝ) < ⌊t⌋ * n + k by linarith)
      have b2 : ⌊t⌋ * n + k < 1 := by
        exact_mod_cast (show (⌊t⌋ : ℝ) * n + k < 1 by linarith)
      exact_mod_cast (show ⌊t⌋ * n + k = 0 by omega)
    rcases le_or_gt z (305 / 1000) with f | f
    · linarith [curlAside_lt_neg_twelfth (t := z) ⟨by linarith, by linarith⟩]
    rcases lt_or_ge z (321 / 1000) with g | g
    · linarith [(curlAside_mid_mem (t := z) ⟨by linarith, g.le⟩).2]
    rcases le_or_gt z (329 / 1000) with i | i
    · exact .inr (abs_le.2 ⟨by linarith, by linarith⟩)
    · linarith [(curlAside_late_mem (t := z) ⟨g, e.le⟩).1]

end Canon.PretzelTwoThree

end
