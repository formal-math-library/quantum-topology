/-
The profile functions of the zigzag of a cap and a cup (Cooke, Excision of skein categories
and factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.ZigzagCurves

/-!
# The profile functions of a zigzag

Values, bounds, monotonicity and derivatives of the functions of one variable from which the
curves of the zigzag of a cap and a cup are built: the steps of the time, the change of
parameter, the height, the sideways position and the tilt.
-/

open Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

/-! ### The steps of the time -/

/-- A step of the straightening takes its values between `0` and `1`. -/
theorem zigStep_mem_Icc (a u : ℝ) : zigStep a u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

/-- A step of the straightening is `0` before its start. -/
theorem zigStep_of_le {a u : ℝ} (h : u ≤ a) : zigStep a u = 0 :=
  smoothStep_of_le (by linarith) h

/-- A step of the straightening is `1` after its end. -/
theorem zigStep_of_ge {a u : ℝ} (h : a + 1 / 4 ≤ u) : zigStep a u = 1 :=
  smoothStep_of_ge (by linarith) h

/-- A step of the straightening is smooth. -/
theorem contDiff_zigStep (a : ℝ) : ContDiff ℝ ∞ (zigStep a) :=
  contDiff_smoothStep _ _

/-! ### The change of parameter -/

/-- Up to `1 / 3` the change of parameter halves. -/
theorem zigParam_of_le {τ : ℝ} (h : τ ≤ 1 / 3) : zigParam τ = τ / 2 := by
  rw [zigParam, smoothStep_of_le (by norm_num) h, add_zero]

/-- From `2 / 3` on the change of parameter is `(1 + τ) / 2`. -/
theorem zigParam_of_ge {τ : ℝ} (h : 2 / 3 ≤ τ) : zigParam τ = (1 + τ) / 2 := by
  rw [zigParam, smoothStep_of_ge (by norm_num) h, add_comm]

/-- The change of parameter fixes `0`. -/
theorem zigParam_zero : zigParam 0 = 0 := by
  rw [zigParam_of_le (by norm_num)]
  norm_num

/-- The change of parameter fixes `1`. -/
theorem zigParam_one : zigParam 1 = 1 := by
  rw [zigParam_of_ge (by norm_num)]
  norm_num

/-- The change of parameter is smooth. -/
theorem contDiff_zigParam : ContDiff ℝ ∞ zigParam :=
  (contDiff_id.add (contDiff_smoothStep _ _)).div_const _

/-- The derivative of the change of parameter. -/
theorem hasDerivAt_zigParam (τ : ℝ) :
    HasDerivAt zigParam ((1 + deriv (smoothStep (1 / 3) (2 / 3)) τ) / 2) τ := by
  have hS := ((contDiff_smoothStep (1 / 3) (2 / 3)).differentiable
    (by simp)).differentiableAt.hasDerivAt (x := τ)
  exact ((hasDerivAt_id τ).add hS).div_const 2

/-- The derivative of the change of parameter is positive. -/
theorem deriv_zigParam_pos (τ : ℝ) : 0 < deriv zigParam τ := by
  rw [(hasDerivAt_zigParam τ).deriv]
  have := deriv_smoothStep_nonneg (a := 1 / 3) (b := 2 / 3) (by norm_num) τ
  linarith

/-- The change of parameter is strictly increasing. -/
theorem strictMono_zigParam : StrictMono zigParam := by
  intro τ τ' h
  have := monotone_smoothStep (a := 1 / 3) (b := 2 / 3) (by norm_num) h.le
  unfold zigParam
  linarith

/-- The change of parameter maps the open interval `(0, 1)` into itself. -/
theorem zigParam_mem_Ioo {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) : zigParam τ ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · rw [← zigParam_zero]
    exact strictMono_zigParam hτ.1
  · rw [← zigParam_one]
    exact strictMono_zigParam hτ.2

/-! ### The height of the zigzag -/

/-- Up to the parameter `7 / 12` the height of the zigzag is the height of the first arc. -/
theorem zigHeight_cup {r : ℝ} (h : r ≤ 7 / 12) :
    zigHeight r = 1 / 2 + arcHeight (4 * r - 1) / 2 := by
  rw [zigHeight, arcHeight, smoothStep_of_le (a := 1 / 3) (b := 2 / 3) (t := 4 * r - 2)
    (by norm_num) (by linarith)]
  ring

/-- From the parameter `5 / 12` on the height of the zigzag is the height of the second arc. -/
theorem zigHeight_cap {r : ℝ} (h : 5 / 12 ≤ r) :
    zigHeight r = (1 - arcHeight (4 * r - 2)) / 2 := by
  rw [zigHeight, arcHeight, smoothStep_of_ge (a := 1 / 3) (b := 2 / 3) (t := 4 * r - 1)
    (by norm_num) (by linarith)]
  ring

/-- Up to the parameter `1 / 3` the zigzag rises with speed `2` from the bottom. -/
theorem zigHeight_of_le {r : ℝ} (h : r ≤ 1 / 3) : zigHeight r = 2 * r := by
  rw [zigHeight_cup (by linarith), arcHeight_of_le (by linarith)]
  ring

/-- From the parameter `2 / 3` on the zigzag rises with speed `2` to the top. -/
theorem zigHeight_of_ge {r : ℝ} (h : 2 / 3 ≤ r) : zigHeight r = 2 * r - 1 := by
  rw [zigHeight_cap (by linarith), arcHeight_of_ge (by linarith)]
  ring

/-- The height of the zigzag is smooth. -/
theorem contDiff_zigHeight : ContDiff ℝ ∞ zigHeight := by
  unfold zigHeight
  have h1 : ContDiff ℝ ∞ fun r : ℝ => 4 * r - 1 := (contDiff_const.mul contDiff_id).sub
    contDiff_const
  have h2 : ContDiff ℝ ∞ fun r : ℝ => 4 * r - 2 := (contDiff_const.mul contDiff_id).sub
    contDiff_const
  exact ((contDiff_const.mul contDiff_id).sub
    (((contDiff_const.mul contDiff_id).sub contDiff_const).mul
      ((contDiff_smoothStep _ _).comp h1))).add
    (((contDiff_const.mul contDiff_id).sub contDiff_const).mul
      ((contDiff_smoothStep _ _).comp h2))

/-- The height of the zigzag is the reflection of itself about the middle. -/
theorem zigHeight_one_sub (r : ℝ) : zigHeight (1 - r) = 1 - zigHeight r := by
  have e1 : 4 * (1 - r) - 1 = 1 - (4 * r - 2) := by ring
  have e2 : 4 * (1 - r) - 2 = 1 - (4 * r - 1) := by ring
  rw [zigHeight, zigHeight, e1, e2, smoothStep_third_one_sub, smoothStep_third_one_sub]
  ring

/-- The height profile of an arc is strictly decreasing from the middle on. -/
theorem arcHeight_gt {s s' : ℝ} (h : s < s') (h' : 1 / 2 ≤ s) : arcHeight s' < arcHeight s := by
  rw [← arcHeight_one_sub s, ← arcHeight_one_sub s']
  exact arcHeight_lt (by linarith) (by linarith)

/-- The height of the zigzag is strictly increasing up to the parameter `3 / 8`. -/
theorem zigHeight_lt_of_le {r r' : ℝ} (h : r < r') (h' : r' ≤ 3 / 8) :
    zigHeight r < zigHeight r' := by
  rw [zigHeight_cup (by linarith), zigHeight_cup (by linarith)]
  have := arcHeight_lt (s := 4 * r - 1) (s' := 4 * r' - 1) (by linarith) (by linarith)
  linarith

/-- The height of the zigzag is strictly decreasing between the parameters `3 / 8` and
`5 / 8`. -/
theorem zigHeight_gt_of_mem {r r' : ℝ} (h : r < r') (h1 : 3 / 8 ≤ r) (h2 : r' ≤ 5 / 8) :
    zigHeight r' < zigHeight r := by
  have key1 : ∀ {a b : ℝ}, a < b → 3 / 8 ≤ a → b ≤ 7 / 12 → zigHeight b < zigHeight a := by
    intro a b hab ha hb
    rw [zigHeight_cup (r := a) (by linarith), zigHeight_cup hb]
    have := arcHeight_gt (s := 4 * a - 1) (s' := 4 * b - 1) (by linarith) (by linarith)
    linarith
  have key2 : ∀ {a b : ℝ}, a < b → 5 / 12 ≤ a → b ≤ 5 / 8 → zigHeight b < zigHeight a := by
    intro a b hab ha hb
    rw [zigHeight_cap ha, zigHeight_cap (r := b) (by linarith)]
    have := arcHeight_lt (s := 4 * a - 2) (s' := 4 * b - 2) (by linarith) (by linarith)
    linarith
  rcases le_total r' (7 / 12) with h3 | h3
  · exact key1 h h1 h3
  · rcases le_total (5 / 12) r with h4 | h4
    · exact key2 h h4 h2
    · exact (key2 (by linarith : (1 : ℝ) / 2 < r') (by norm_num) h2).trans
        (key1 (by linarith : r < 1 / 2) h1 (by norm_num))

/-- The height of the zigzag is strictly increasing from the parameter `5 / 8` on. -/
theorem zigHeight_lt_of_ge {r r' : ℝ} (h : r < r') (h' : 5 / 8 ≤ r) :
    zigHeight r < zigHeight r' := by
  have := zigHeight_lt_of_le (r := 1 - r') (r' := 1 - r) (by linarith) (by linarith)
  rw [zigHeight_one_sub, zigHeight_one_sub] at this
  linarith

/-- The second turn of the zigzag is at the height `1 / 4`. -/
theorem zigHeight_five_eighths : zigHeight (5 / 8) = 1 / 4 := by
  rw [zigHeight_cap (by norm_num)]
  norm_num [arcHeight_half]

/-- From its first turn on, the zigzag stays at the height `1 / 4` or above. -/
theorem quarter_le_zigHeight {r : ℝ} (h : 3 / 8 ≤ r) : 1 / 4 ≤ zigHeight r := by
  rw [← zigHeight_five_eighths]
  rcases le_total r (5 / 8) with h1 | h1
  · rcases h1.eq_or_lt with h2 | h2
    · rw [h2]
    · exact (zigHeight_gt_of_mem h2 h le_rfl).le
  · rcases h1.eq_or_lt with h2 | h2
    · rw [← h2]
    · exact (zigHeight_lt_of_ge h2 le_rfl).le

/-- Up to its second turn, the zigzag stays at the height `3 / 4` or below. -/
theorem zigHeight_le_three_quarters {r : ℝ} (h : r ≤ 5 / 8) : zigHeight r ≤ 3 / 4 := by
  have := quarter_le_zigHeight (r := 1 - r) (by linarith)
  rw [zigHeight_one_sub] at this
  linarith

/-- After a parameter before `1 / 8` the zigzag is higher than at that parameter. -/
theorem lt_zigHeight {r₀ r : ℝ} (h₀ : r₀ < 1 / 8) (h : r₀ < r) : 2 * r₀ < zigHeight r := by
  rcases le_total r (3 / 8) with h1 | h1
  · rw [← zigHeight_of_le (by linarith : r₀ ≤ 1 / 3)]
    exact zigHeight_lt_of_le h h1
  · linarith [quarter_le_zigHeight h1]

/-- Before a parameter after `7 / 8` the zigzag is lower than at that parameter. -/
theorem zigHeight_lt {r₁ r : ℝ} (h₁ : 7 / 8 < r₁) (h : r < r₁) : zigHeight r < 2 * r₁ - 1 := by
  have := lt_zigHeight (r₀ := 1 - r₁) (r := 1 - r) (by linarith) (by linarith)
  rw [zigHeight_one_sub] at this
  linarith

/-- Between its ends the zigzag lies strictly between the bottom and the top. -/
theorem zigHeight_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : zigHeight r ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · have := lt_zigHeight (r₀ := 0) (r := r) (by norm_num) hr.1
    linarith
  · have := zigHeight_lt (r₁ := 1) (r := r) (by norm_num) hr.2
    linarith

/-- The derivative of the height of the zigzag before the parameter `7 / 12`. -/
theorem hasDerivAt_zigHeight_cup {r : ℝ} (h : r < 7 / 12) :
    HasDerivAt zigHeight (2 * deriv arcHeight (4 * r - 1)) r := by
  have hin : HasDerivAt (fun r : ℝ => 4 * r - 1) 4 r := by
    simpa using ((hasDerivAt_id r).const_mul 4).sub_const 1
  have ha : HasDerivAt arcHeight (deriv arcHeight (4 * r - 1)) (4 * r - 1) :=
    (contDiff_arcHeight.differentiable (by simp)).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (fun r : ℝ => arcHeight (4 * r - 1))
      (deriv arcHeight (4 * r - 1) * 4) r :=
    HasDerivAt.comp (h₂ := arcHeight) (h := fun r : ℝ => 4 * r - 1) r ha hin
  have hc : HasDerivAt (fun r : ℝ => 1 / 2 + arcHeight (4 * r - 1) / 2)
      (deriv arcHeight (4 * r - 1) * 4 / 2) r :=
    (hcomp.div_const 2).const_add (1 / 2)
  have hev : zigHeight =ᶠ[nhds r] fun r : ℝ => 1 / 2 + arcHeight (4 * r - 1) / 2 := by
    filter_upwards [Iio_mem_nhds h] with x hx
    exact zigHeight_cup (le_of_lt hx)
  exact (hc.congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- The derivative of the height of the zigzag after the parameter `5 / 12`. -/
theorem hasDerivAt_zigHeight_cap {r : ℝ} (h : 5 / 12 < r) :
    HasDerivAt zigHeight (-(2 * deriv arcHeight (4 * r - 2))) r := by
  have hin : HasDerivAt (fun r : ℝ => 4 * r - 2) 4 r := by
    simpa using ((hasDerivAt_id r).const_mul 4).sub_const 2
  have ha : HasDerivAt arcHeight (deriv arcHeight (4 * r - 2)) (4 * r - 2) :=
    (contDiff_arcHeight.differentiable (by simp)).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (fun r : ℝ => arcHeight (4 * r - 2))
      (deriv arcHeight (4 * r - 2) * 4) r :=
    HasDerivAt.comp (h₂ := arcHeight) (h := fun r : ℝ => 4 * r - 2) r ha hin
  have hc : HasDerivAt (fun r : ℝ => (1 - arcHeight (4 * r - 2)) / 2)
      (-(deriv arcHeight (4 * r - 2) * 4) / 2) r :=
    (hcomp.const_sub 1).div_const 2
  have hev : zigHeight =ᶠ[nhds r] fun r : ℝ => (1 - arcHeight (4 * r - 2)) / 2 := by
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact zigHeight_cap (le_of_lt hx)
  exact (hc.congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- The derivative of the height of the zigzag is positive before the first turn. -/
theorem deriv_zigHeight_pos_of_lt {r : ℝ} (h : r < 3 / 8) : 0 < deriv zigHeight r := by
  rw [(hasDerivAt_zigHeight_cup (by linarith)).deriv]
  have := deriv_arcHeight_pos (s := 4 * r - 1) (by linarith)
  linarith

/-- The derivative of the height of the zigzag is negative between the two turns. -/
theorem deriv_zigHeight_neg {r : ℝ} (h1 : 3 / 8 < r) (h2 : r < 5 / 8) : deriv zigHeight r < 0 := by
  rcases lt_or_ge r (1 / 2) with h3 | h3
  · rw [(hasDerivAt_zigHeight_cup (by linarith)).deriv]
    have := deriv_arcHeight_neg (s := 4 * r - 1) (by linarith)
    linarith
  · rw [(hasDerivAt_zigHeight_cap (by linarith)).deriv]
    have := deriv_arcHeight_pos (s := 4 * r - 2) (by linarith)
    linarith

/-- The derivative of the height of the zigzag is positive after the second turn. -/
theorem deriv_zigHeight_pos_of_gt {r : ℝ} (h : 5 / 8 < r) : 0 < deriv zigHeight r := by
  rw [(hasDerivAt_zigHeight_cap (by linarith)).deriv]
  have := deriv_arcHeight_neg (s := 4 * r - 2) (by linarith)
  linarith

/-! ### The sideways position -/

/-- Up to the parameter `1 / 3` a ribbon of the zigzag is in its first place. -/
theorem zigSlide_of_le {r : ℝ} (h : r ≤ 1 / 3) : zigSlide r = 2 / 3 := by
  rw [zigSlide, smoothStep_of_le (by norm_num) (by linarith),
    smoothStep_of_le (by norm_num) (by linarith)]
  norm_num

/-- From the parameter `2 / 3` on a ribbon of the zigzag is in its last place. -/
theorem zigSlide_of_ge {r : ℝ} (h : 2 / 3 ≤ r) : zigSlide r = 0 := by
  rw [zigSlide, smoothStep_of_ge (by norm_num) (by linarith),
    smoothStep_of_ge (by norm_num) (by linarith)]
  norm_num

/-- Between the parameters `5 / 12` and `7 / 12` a ribbon of the zigzag is in its middle
place. -/
theorem zigSlide_of_mem {r : ℝ} (h : r ∈ Icc (5 / 12 : ℝ) (7 / 12)) : zigSlide r = 1 / 3 := by
  rw [zigSlide, smoothStep_of_ge (by norm_num) (by linarith [h.1]),
    smoothStep_of_le (by norm_num) (by linarith [h.2])]
  norm_num

/-- The sideways position of a ribbon of the zigzag lies between `0` and `2 / 3`. -/
theorem zigSlide_mem_Icc (r : ℝ) : zigSlide r ∈ Icc (0 : ℝ) (2 / 3) := by
  have h1 := smoothStep_nonneg (1 / 3) (2 / 3) (4 * r - 1)
  have h2 := smoothStep_le_one (1 / 3) (2 / 3) (4 * r - 1)
  have h3 := smoothStep_nonneg (1 / 3) (2 / 3) (4 * r - 2)
  have h4 := smoothStep_le_one (1 / 3) (2 / 3) (4 * r - 2)
  unfold zigSlide
  constructor <;> linarith

/-- The sideways position of a ribbon of the zigzag is smooth. -/
theorem contDiff_zigSlide : ContDiff ℝ ∞ zigSlide := by
  unfold zigSlide
  have h1 : ContDiff ℝ ∞ fun r : ℝ => 4 * r - 1 := (contDiff_const.mul contDiff_id).sub
    contDiff_const
  have h2 : ContDiff ℝ ∞ fun r : ℝ => 4 * r - 2 := (contDiff_const.mul contDiff_id).sub
    contDiff_const
  exact ((contDiff_const.sub ((contDiff_smoothStep _ _).comp h1)).sub
    ((contDiff_smoothStep _ _).comp h2)).div_const _

/-- The sideways position of a ribbon of the zigzag is reflected with the parameter. -/
theorem zigSlide_one_sub (r : ℝ) : zigSlide (1 - r) = 2 / 3 - zigSlide r := by
  have e1 : 4 * (1 - r) - 1 = 1 - (4 * r - 2) := by ring
  have e2 : 4 * (1 - r) - 2 = 1 - (4 * r - 1) := by ring
  rw [zigSlide, zigSlide, e1, e2, smoothStep_third_one_sub, smoothStep_third_one_sub]
  ring

/-- The sideways position of a ribbon of the zigzag does not increase. -/
theorem antitone_zigSlide : Antitone zigSlide := by
  intro r r' h
  have hm := monotone_smoothStep (a := 1 / 3) (b := 2 / 3) (by norm_num)
  have h1 := hm (by linarith : 4 * r - 1 ≤ 4 * r' - 1)
  have h2 := hm (by linarith : 4 * r - 2 ≤ 4 * r' - 2)
  unfold zigSlide
  linarith

/-- Up to the first turn a ribbon of the zigzag has not passed the middle of its first step. -/
theorem half_le_zigSlide {r : ℝ} (h : r ≤ 3 / 8) : 1 / 2 ≤ zigSlide r := by
  have hm := monotone_smoothStep (a := 1 / 3) (b := 2 / 3) (by norm_num)
    (by linarith : 4 * r - 1 ≤ 1 / 2)
  rw [smoothStep_half (by norm_num) (by norm_num)] at hm
  rw [zigSlide, smoothStep_of_le (a := 1 / 3) (b := 2 / 3) (t := 4 * r - 2) (by norm_num)
    (by linarith)]
  linarith

/-- After the first turn a ribbon of the zigzag has passed the middle of its first step. -/
theorem zigSlide_lt_half {r : ℝ} (h : 3 / 8 < r) : zigSlide r < 1 / 2 := by
  have h1 := half_lt_smoothStep_third (s := 4 * r - 1) (by linarith)
  have h2 := smoothStep_nonneg (1 / 3) (2 / 3) (4 * r - 2)
  unfold zigSlide
  linarith

/-- Before the second turn a ribbon of the zigzag has not reached the middle of its second
step. -/
theorem sixth_lt_zigSlide {r : ℝ} (h : r < 5 / 8) : 1 / 6 < zigSlide r := by
  have := zigSlide_lt_half (r := 1 - r) (by linarith)
  rw [zigSlide_one_sub] at this
  linarith

/-- From the second turn on a ribbon of the zigzag has passed the middle of its second step. -/
theorem zigSlide_le_sixth {r : ℝ} (h : 5 / 8 ≤ r) : zigSlide r ≤ 1 / 6 := by
  have := half_le_zigSlide (r := 1 - r) (by linarith)
  rw [zigSlide_one_sub] at this
  linarith

/-- The derivative of the sideways position of a ribbon of the zigzag. -/
theorem hasDerivAt_zigSlide (r : ℝ) :
    HasDerivAt zigSlide (-(4 / 3) * (deriv (smoothStep (1 / 3) (2 / 3)) (4 * r - 1) +
      deriv (smoothStep (1 / 3) (2 / 3)) (4 * r - 2))) r := by
  have hS : ∀ x : ℝ, HasDerivAt (smoothStep (1 / 3) (2 / 3))
      (deriv (smoothStep (1 / 3) (2 / 3)) x) x := fun x =>
    ((contDiff_smoothStep (1 / 3) (2 / 3)).differentiable (by simp)).differentiableAt.hasDerivAt
  have hin1 : HasDerivAt (fun r : ℝ => 4 * r - 1) 4 r := by
    simpa using ((hasDerivAt_id r).const_mul 4).sub_const 1
  have hin2 : HasDerivAt (fun r : ℝ => 4 * r - 2) 4 r := by
    simpa using ((hasDerivAt_id r).const_mul 4).sub_const 2
  have h1 : HasDerivAt (fun r : ℝ => smoothStep (1 / 3) (2 / 3) (4 * r - 1))
      (deriv (smoothStep (1 / 3) (2 / 3)) (4 * r - 1) * 4) r :=
    HasDerivAt.comp (h₂ := smoothStep (1 / 3) (2 / 3)) (h := fun r : ℝ => 4 * r - 1) r
      (hS _) hin1
  have h2 : HasDerivAt (fun r : ℝ => smoothStep (1 / 3) (2 / 3) (4 * r - 2))
      (deriv (smoothStep (1 / 3) (2 / 3)) (4 * r - 2) * 4) r :=
    HasDerivAt.comp (h₂ := smoothStep (1 / 3) (2 / 3)) (h := fun r : ℝ => 4 * r - 2) r
      (hS _) hin2
  have h := (((hasDerivAt_const r (2 : ℝ)).sub h1).sub h2).div_const 3
  exact h.congr_deriv (by ring)

/-- At the first turn a ribbon of the zigzag moves sideways. -/
theorem deriv_zigSlide_three_eighths : deriv zigSlide (3 / 8) < 0 := by
  rw [(hasDerivAt_zigSlide (3 / 8)).deriv]
  have h1 := deriv_smoothStep_pos (a := 1 / 3) (b := 2 / 3) (t := 4 * (3 / 8) - 1) (by norm_num)
    ⟨by norm_num, by norm_num⟩
  have h2 := deriv_smoothStep_nonneg (a := 1 / 3) (b := 2 / 3) (by norm_num) (4 * (3 / 8) - 2)
  linarith

/-- At the second turn a ribbon of the zigzag moves sideways. -/
theorem deriv_zigSlide_five_eighths : deriv zigSlide (5 / 8) < 0 := by
  rw [(hasDerivAt_zigSlide (5 / 8)).deriv]
  have h1 := deriv_smoothStep_nonneg (a := 1 / 3) (b := 2 / 3) (by norm_num) (4 * (5 / 8) - 1)
  have h2 := deriv_smoothStep_pos (a := 1 / 3) (b := 2 / 3) (t := 4 * (5 / 8) - 2) (by norm_num)
    ⟨by norm_num, by norm_num⟩
  linarith

/-! ### The tilt -/

/-- Up to the parameter `1 / 4` a tilted ribbon is in its first place. -/
theorem zigTilt_of_le {r : ℝ} (h : r ≤ 1 / 4) : zigTilt r = 2 / 3 := by
  rw [zigTilt, smoothStep_of_le (by norm_num) h]
  norm_num

/-- From the parameter `3 / 4` on a tilted ribbon is in its last place. -/
theorem zigTilt_of_ge {r : ℝ} (h : 3 / 4 ≤ r) : zigTilt r = 0 := by
  rw [zigTilt, smoothStep_of_ge (by norm_num) h]
  norm_num

/-- The sideways position of a tilted ribbon lies between `0` and `2 / 3`. -/
theorem zigTilt_mem_Icc (r : ℝ) : zigTilt r ∈ Icc (0 : ℝ) (2 / 3) := by
  have h1 := smoothStep_nonneg (1 / 4) (3 / 4) r
  have h2 := smoothStep_le_one (1 / 4) (3 / 4) r
  unfold zigTilt
  constructor <;> linarith

/-- The sideways position of a tilted ribbon is smooth. -/
theorem contDiff_zigTilt : ContDiff ℝ ∞ zigTilt :=
  contDiff_const.mul (contDiff_const.sub (contDiff_smoothStep _ _))

/-- The sideways position of a tilted ribbon does not increase. -/
theorem antitone_zigTilt : Antitone zigTilt := by
  intro r r' h
  have := monotone_smoothStep (a := 1 / 4) (b := 3 / 4) (by norm_num) h
  unfold zigTilt
  linarith

/-- The sideways position of a tilted ribbon decreases strictly between the parameters `1 / 4`
and `3 / 4`. -/
theorem zigTilt_lt {r r' : ℝ} (h : r < r') (h1 : 1 / 4 ≤ r) (h2 : r' ≤ 3 / 4) :
    zigTilt r' < zigTilt r := by
  have := strictMonoOn_smoothStep (a := 1 / 4) (b := 3 / 4) (by norm_num)
    ⟨h1, by linarith⟩ ⟨by linarith, h2⟩ h
  unfold zigTilt
  linarith

/-- The derivative of the sideways position of a tilted ribbon. -/
theorem hasDerivAt_zigTilt (r : ℝ) :
    HasDerivAt zigTilt (-(2 / 3) * deriv (smoothStep (1 / 4) (3 / 4)) r) r := by
  have hS := ((contDiff_smoothStep (1 / 4) (3 / 4)).differentiable
    (by simp)).differentiableAt.hasDerivAt (x := r)
  have h := (hS.const_sub 1).const_mul (2 / 3 : ℝ)
  exact h.congr_deriv (by ring)

/-- The derivative of the sideways position of a tilted ribbon is negative strictly between the
parameters `1 / 4` and `3 / 4`. -/
theorem deriv_zigTilt_neg {r : ℝ} (h : r ∈ Ioo (1 / 4 : ℝ) (3 / 4)) : deriv zigTilt r < 0 := by
  rw [(hasDerivAt_zigTilt r).deriv]
  have := deriv_smoothStep_pos (a := 1 / 4) (b := 3 / 4) (by norm_num) h
  linarith

/-! ### The middle part -/

/-- The profile of the middle part vanishes up to the parameter `1 / 24`. -/
theorem zigMid_of_le {r : ℝ} (h : r ≤ 1 / 24) : zigMid r = 0 := by
  rw [zigMid, smoothStep_of_le (by norm_num) h, smoothStep_of_le (by norm_num) (by linarith)]
  norm_num

/-- The profile of the middle part vanishes from the parameter `23 / 24` on. -/
theorem zigMid_of_ge {r : ℝ} (h : 23 / 24 ≤ r) : zigMid r = 0 := by
  rw [zigMid, smoothStep_of_ge (by norm_num) (by linarith), smoothStep_of_ge (by norm_num) h]
  norm_num

/-- The profile of the middle part is `1` between the parameters `1 / 12` and `11 / 12`. -/
theorem zigMid_of_mem {r : ℝ} (h : r ∈ Icc (1 / 12 : ℝ) (11 / 12)) : zigMid r = 1 := by
  rw [zigMid, smoothStep_of_ge (by norm_num) h.1, smoothStep_of_le (by norm_num) h.2]
  norm_num

/-- The profile of the middle part takes its values between `0` and `1`. -/
theorem zigMid_mem_Icc (r : ℝ) : zigMid r ∈ Icc (0 : ℝ) 1 := by
  have h1 := smoothStep_nonneg (1 / 24) (1 / 12) r
  have h2 := smoothStep_le_one (1 / 24) (1 / 12) r
  have h3 := smoothStep_nonneg (11 / 12) (23 / 24) r
  have hm := monotone_smoothStep (a := 1 / 24) (b := 1 / 12) (by norm_num)
  unfold zigMid
  refine ⟨?_, by linarith⟩
  rcases le_total r (11 / 12) with h | h
  · rw [smoothStep_of_le (a := 11 / 12) (by norm_num) h]
    linarith
  · rw [smoothStep_of_ge (a := 1 / 24) (by norm_num) (by linarith)]
    linarith [smoothStep_le_one (11 / 12) (23 / 24) r]

/-- The profile of the middle part is smooth. -/
theorem contDiff_zigMid : ContDiff ℝ ∞ zigMid :=
  (contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)

/-! ### The two arcs -/

/-- The profiles of the middles of the two arcs of the zigzag are not both different from zero;
in particular their sum is at most `1`. -/
theorem arcBump_add_arcBump_le_one (r : ℝ) :
    arcBump (4 * r - 1) + arcBump (4 * r - 2) ≤ 1 := by
  rcases le_total r (1 / 2) with h | h
  · rw [arcBump_of_le (s := 4 * r - 2) (by linarith), add_zero]
    exact arcBump_le_one _
  · rw [arcBump_of_ge (s := 4 * r - 1) (by linarith), zero_add]
    exact arcBump_le_one _

end RibbonGraphB

end
