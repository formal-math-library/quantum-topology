import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A finger with far legs and top

A straight piece of a curve is pushed up to a finger that leaves a great ball along the axis on
both sides, rises and passes straight over the ball. The finger is then rolled about the axis into
the horizontal plane. All stages are regular and injective, and seen from infinity the far part
projects regularly and injectively to the axis.

## Main definitions

* `FingerProfile.fingerRise`, `FingerProfile.fingerRoll`.

## Main results

* `FingerProfile.fingerRise_injective`, `FingerProfile.fingerRoll_injective`;
* `FingerProfile.deriv_fingerRise_ne_zero`, `FingerProfile.deriv_fingerRoll_ne_zero`;
* `FingerProfile.axisPart_injOn`, `FingerProfile.deriv_axisPart_ne_zero`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Real
open Real (smoothTransition sin cos)

namespace Canon.FingerProfile

/-- An even step that rises from `0` at `c` to `1` at `d`, for `c < d ≤ 0`. -/
def rise (c d u : ℝ) : ℝ :=
  smoothTransition ((u - c) / (d - c)) * smoothTransition ((-u - c) / (d - c))

/-- The step of the first lift. -/
def liftStep : ℝ → ℝ := rise (-5 / 6) (-3 / 16)

/-- The step up to the legs. -/
def legStep : ℝ → ℝ := rise (-5 / 6) (-29 / 48)

/-- The step from the legs to the top. -/
def topStep : ℝ → ℝ := rise (-9 / 16) (-3 / 16)

/-- An odd cubic that turns at `3 / 8` with the value `2`. -/
def turnCubic (u : ℝ) : ℝ := 8 * u - 512 / 27 * u ^ 3

/-- How far out the finger is, an odd function that turns once on each side. -/
def wide (u : ℝ) : ℝ := turnCubic u * rise (-5 / 8) (-29 / 48) u

/-- The position of the finger along the axis. -/
def along (η M u : ℝ) : ℝ := η * u * (1 - legStep u) + M * wide u

/-- The stages of the rise. -/
def fingerRise (η M τ u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - smoothTransition (3 * τ - 1)) * (η * u) + smoothTransition (3 * τ - 1) * along η M u, 0,
    -1 + smoothTransition (3 * τ) * ((1 - smoothTransition (3 * τ - 2)) * ((4 * M + 1) * liftStep u)
      + smoothTransition (3 * τ - 2) * (legStep u + 4 * M * topStep u))]

/-- The finger rolled to the angle `θ` from the horizontal plane. -/
def fingerRoll (η M θ u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[along η M u, cos θ * (4 * M * topStep u),
    -1 + legStep u + sin θ * (4 * M * topStep u)]

/-- The projection of the rolled finger to the axis, seen from infinity. -/
def axisPart (u : ℝ) : ℝ := wide u / (wide u ^ 2 + (4 * topStep u) ^ 2)

theorem smoothTransition_le_self {x : ℝ} (h₀ : 0 ≤ x) (h : x ≤ 1 / 2) :
    smoothTransition x ≤ x := by
  rcases h₀.eq_or_lt with rfl | h₀
  · simp
  have h1 : 0 < 1 - x := by linarith
  simp only [smoothTransition, expNegInvGlue, if_neg h₀.not_ge, if_neg h1.not_ge]
  rw [div_le_iff₀ (by positivity)]
  have hdiv : (1 - 2 * x) / x ≤ x⁻¹ - (1 - x)⁻¹ := by
    rw [inv_sub_inv h₀.ne' h1.ne', show 1 - x - x = 1 - 2 * x by ring]
    exact div_le_div_of_nonneg_left (by linarith) (mul_pos h₀ h1)
      (mul_le_of_le_one_right h₀.le (by linarith))
  have he : Real.exp (-(1 - x)⁻¹) = Real.exp (-x⁻¹) * Real.exp (x⁻¹ - (1 - x)⁻¹) := by
    rw [← Real.exp_add]
    ring_nf
  have hge : (1 - x) / x ≤ Real.exp (x⁻¹ - (1 - x)⁻¹) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [show (1 - x) / x = (1 - 2 * x) / x + 1 by field_simp; ring]
    linarith
  rw [div_le_iff₀ h₀] at hge
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hge (Real.exp_pos (-x⁻¹)).le]

theorem contDiff_rise (c d : ℝ) : ContDiff ℝ ∞ (rise c d) :=
  (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (smoothTransition.contDiff.comp ((contDiff_id.neg.sub contDiff_const).div_const _))

theorem rise_neg (c d u : ℝ) : rise c d (-u) = rise c d u := by
  simp only [rise, neg_neg, mul_comm]

section rise

variable {c d u : ℝ} (hcd : c < d) (hd : d < 0)

include hcd hd

theorem rise_eventuallyEq (hu : u ≤ 0) :
    rise c d =ᶠ[𝓝 u] fun v => smoothTransition ((v - c) / (d - c)) := by
  filter_upwards [eventually_lt_nhds (show u < -d by linarith)] with v hv
  rw [rise, smoothTransition.one_of_one_le (x := (-v - c) / (d - c))
    ((one_le_div (by linarith)).2 (by linarith)), mul_one]

theorem rise_eq (hu : u ≤ 0) : rise c d u = smoothTransition ((u - c) / (d - c)) :=
  (rise_eventuallyEq hcd hd hu).eq_of_nhds

theorem rise_of_le (hu : u ≤ c) : rise c d u = 0 := by
  rw [rise_eq hcd hd (by linarith), smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]

theorem rise_of_mem (h₁ : d ≤ u) (h₂ : u ≤ 0) : rise c d u = 1 := by
  rw [rise_eq hcd hd h₂,
    smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]

theorem rise_pos (h₁ : c < u) (h₂ : u ≤ 0) : 0 < rise c d u := by
  rw [rise_eq hcd hd h₂]
  exact smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith))

theorem rise_mono {v : ℝ} (huv : u ≤ v) (hv : v ≤ 0) : rise c d u ≤ rise c d v := by
  rw [rise_eq hcd hd (huv.trans hv), rise_eq hcd hd hv]
  exact smoothTransition.monotone ((div_le_div_iff_of_pos_right (by linarith)).2 (by linarith))

theorem rise_strictMono {v : ℝ} (huv : u < v) (hv : v ≤ 0) (hu : u < d) (hv' : c < v) :
    rise c d u < rise c d v := by
  rw [rise_eq hcd hd (by linarith), rise_eq hcd hd hv]
  have hd' : 0 < d - c := by linarith
  set x := (u - c) / (d - c)
  set y := (v - c) / (d - c)
  have hxy : x < y := (div_lt_div_iff_of_pos_right hd').2 (by linarith)
  have hx1 : x < 1 := (div_lt_one hd').2 (by linarith)
  have hy0 : 0 < y := div_pos (by linarith) hd'
  refine lt_of_lt_of_le ?_ (smoothTransition.monotone (min_le_left y 1))
  rcases le_or_gt x 0 with h | h
  · rw [smoothTransition.zero_of_nonpos h]
    exact smoothTransition.pos_of_pos (lt_min hy0 one_pos)
  · exact smoothTransition_strictMonoOn ⟨h.le, hx1.le⟩ ⟨(lt_min hy0 one_pos).le, min_le_right _ _⟩
      (lt_min hxy hx1)

theorem deriv_rise_eq (hu : u ≤ 0) :
    deriv (rise c d) u = deriv smoothTransition ((u - c) / (d - c)) / (d - c) := by
  rw [(rise_eventuallyEq hcd hd hu).deriv_eq]
  refine (HasDerivAt.comp u ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
    _).hasDerivAt (((hasDerivAt_id u).sub_const c).div_const (d - c))).deriv.trans ?_
  rw [mul_one_div]
  rfl

theorem deriv_rise_nonneg (hu : u ≤ 0) : 0 ≤ deriv (rise c d) u := by
  rw [deriv_rise_eq hcd hd hu]
  refine div_nonneg ?_ (by linarith)
  exact smoothTransition.monotone.deriv_nonneg

theorem deriv_rise_pos (h₁ : c < u) (h₂ : u < d) : 0 < deriv (rise c d) u := by
  rw [deriv_rise_eq hcd hd (by linarith)]
  exact div_pos (deriv_smoothTransition_pos (div_pos (by linarith) (by linarith))
    ((div_lt_one (by linarith)).2 (by linarith))) (by linarith)

theorem deriv_rise_of_mem (h : u ≤ c ∨ d ≤ u) (hu : u ≤ 0) : deriv (rise c d) u = 0 := by
  rw [deriv_rise_eq hcd hd hu, deriv_smoothTransition_eq_zero, zero_div]
  exact h.imp (fun h => div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    fun h => (one_le_div (by linarith)).2 (by linarith)

end rise

section abs

variable {c d u : ℝ}

theorem rise_mem (c d u : ℝ) : rise c d u ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

theorem rise_neg_abs (c d u : ℝ) : rise c d (-|u|) = rise c d u := by
  rcases abs_choice u with h | h <;> rw [h]
  · exact rise_neg c d u
  · rw [neg_neg]

theorem rise_of_le_abs (hcd : c < d) (hd : d < 0) (h : -c ≤ |u|) : rise c d u = 0 := by
  rw [← rise_neg_abs]
  exact rise_of_le hcd hd (by linarith)

theorem rise_of_abs_le (hcd : c < d) (hd : d < 0) (h : |u| ≤ -d) : rise c d u = 1 := by
  rw [← rise_neg_abs]
  exact rise_of_mem hcd hd (by linarith) (neg_nonpos.2 (abs_nonneg _))

end abs

theorem wide_neg (u : ℝ) : wide (-u) = -wide u := by
  simp only [wide, turnCubic, rise_neg]
  ring

theorem legStep_neg (u : ℝ) : legStep (-u) = legStep u := rise_neg _ _ u

theorem topStep_neg (u : ℝ) : topStep (-u) = topStep u := rise_neg _ _ u

theorem liftStep_neg (u : ℝ) : liftStep (-u) = liftStep u := rise_neg _ _ u

theorem along_neg (η M u : ℝ) : along η M (-u) = -along η M u := by
  rw [along, along, legStep_neg, wide_neg]
  ring

theorem contDiff_wide : ContDiff ℝ ∞ wide :=
  ((contDiff_const.mul contDiff_id).sub (contDiff_const.mul (contDiff_id.pow 3))).mul
    (contDiff_rise _ _)

theorem contDiff_along (η M : ℝ) : ContDiff ℝ ∞ (along η M) :=
  ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub (contDiff_rise _ _))).add
    (contDiff_const.mul contDiff_wide)

theorem contDiff_fingerRise (η M : ℝ) : ContDiff ℝ ∞ (uncurry (fingerRise η M)) := by
  have h₁ := (contDiff_along η M).comp (contDiff_snd (E := ℝ))
  have hl : ContDiff ℝ ∞ fun z : ℝ × ℝ => liftStep z.2 := (contDiff_rise _ _).comp contDiff_snd
  have hg : ContDiff ℝ ∞ fun z : ℝ × ℝ => legStep z.2 := (contDiff_rise _ _).comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun z : ℝ × ℝ => topStep z.2 := (contDiff_rise _ _).comp contDiff_snd
  have hk : ∀ k : ℝ, ContDiff ℝ ∞ fun z : ℝ × ℝ => smoothTransition (3 * z.1 - k) := fun k =>
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have h₀ : ContDiff ℝ ∞ fun z : ℝ × ℝ => smoothTransition (3 * z.1) :=
    smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [uncurry_def, fingerRise]
  · exact ((contDiff_const.sub (hk 1)).mul (contDiff_const.mul contDiff_snd)).add ((hk 1).mul h₁)
  · exact contDiff_const
  · exact contDiff_const.add (h₀.mul (((contDiff_const.sub (hk 2)).mul (contDiff_const.mul hl)).add
      ((hk 2).mul (hg.add (contDiff_const.mul ht)))))

theorem contDiff_fingerRoll (η M : ℝ) : ContDiff ℝ ∞ (uncurry (fingerRoll η M)) := by
  have h₁ := (contDiff_along η M).comp (contDiff_snd (E := ℝ))
  have hg : ContDiff ℝ ∞ fun z : ℝ × ℝ => legStep z.2 := (contDiff_rise _ _).comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun z : ℝ × ℝ => topStep z.2 := (contDiff_rise _ _).comp contDiff_snd
  have hT := (contDiff_const (c := 4 * M)).mul ht
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [uncurry_def, fingerRoll]
  · exact h₁
  · exact (Real.contDiff_cos.comp contDiff_fst).mul hT
  · exact (contDiff_const.add hg).add ((Real.contDiff_sin.comp contDiff_fst).mul hT)

theorem wide_of_mem {u : ℝ} (h₁ : -29 / 48 ≤ u) (h₂ : u ≤ 0) : wide u = turnCubic u := by
  rw [wide, rise_of_mem (by norm_num) (by norm_num) h₁ h₂, mul_one]

theorem wide_of_le {u : ℝ} (h : u ≤ -5 / 8) : wide u = 0 := by
  rw [wide, rise_of_le (by norm_num) (by norm_num) h, mul_zero]

theorem turnCubic_neg_of_mem {u : ℝ} (h₁ : -5 / 8 ≤ u) (h₂ : u < 0) : turnCubic u < 0 := by
  have : 0 < 8 - 512 / 27 * u ^ 2 := by nlinarith
  rw [turnCubic]
  nlinarith [mul_neg_of_neg_of_pos h₂ this]

theorem wide_neg_of_mem {u : ℝ} (h₁ : -5 / 8 < u) (h₂ : u < 0) : wide u < 0 :=
  mul_neg_of_neg_of_pos (turnCubic_neg_of_mem h₁.le h₂)
    (rise_pos (by norm_num) (by norm_num) h₁ h₂.le)

theorem wide_zero : wide 0 = 0 := by simp [wide, turnCubic]

theorem wide_nonpos {u : ℝ} (hu : u ≤ 0) : wide u ≤ 0 := by
  rcases le_or_gt u (-5 / 8) with h | h
  · exact (wide_of_le h).le
  rcases hu.lt_or_eq with h' | rfl
  exacts [(wide_neg_of_mem h h').le, wide_zero.le]

theorem along_zero (η M : ℝ) : along η M 0 = 0 := by simp [along, wide_zero]

theorem hasDerivAt_turnCubic (u : ℝ) : HasDerivAt turnCubic (8 - 512 / 9 * u ^ 2) u := by
  refine (((hasDerivAt_id u).const_mul 8).sub ((hasDerivAt_pow 3 u).const_mul (512 / 27))
    ).congr_deriv ?_
  push_cast
  ring

theorem deriv_wide {u : ℝ} (h₁ : -29 / 48 ≤ u) (h₂ : u ≤ 0) :
    deriv wide u = 8 - 512 / 9 * u ^ 2 := by
  refine ((hasDerivAt_turnCubic u).mul
    ((contDiff_rise (-5 / 8) (-29 / 48)).differentiable (by simp) u).hasDerivAt).deriv.trans ?_
  rw [deriv_rise_of_mem (by norm_num) (by norm_num) (.inr h₁) h₂,
    rise_of_mem (by norm_num) (by norm_num) h₁ h₂]
  ring

theorem deriv_wide_leg {u : ℝ} (h₁ : -29 / 48 ≤ u) (h₂ : u < -3 / 8) : deriv wide u < 0 := by
  rw [deriv_wide h₁ (by linarith)]
  nlinarith

theorem deriv_wide_top {u : ℝ} (h₁ : -3 / 8 < u) (h₂ : u ≤ 0) : 0 < deriv wide u := by
  rw [deriv_wide (by linarith) h₂]
  nlinarith

theorem legStep_of_le {u : ℝ} (h : u ≤ -5 / 6) : legStep u = 0 :=
  rise_of_le (by norm_num) (by norm_num) h

theorem legStep_of_mem {u : ℝ} (h₁ : -29 / 48 ≤ u) (h₂ : u ≤ 0) : legStep u = 1 :=
  rise_of_mem (by norm_num) (by norm_num) h₁ h₂

theorem topStep_of_mem {u : ℝ} (h₁ : -3 / 16 ≤ u) (h₂ : u ≤ 0) : topStep u = 1 :=
  rise_of_mem (by norm_num) (by norm_num) h₁ h₂

theorem along_of_leg_le {η M u : ℝ} (h₁ : -29 / 48 ≤ u) (h₂ : u ≤ 0) :
    along η M u = M * wide u := by
  rw [along, legStep_of_mem h₁ h₂]
  ring

theorem along_of_le {η M u : ℝ} (h : u ≤ -5 / 6) : along η M u = η * u := by
  rw [along, legStep_of_le h, wide_of_le (by linarith)]
  ring

theorem deriv_along_eq (η M u : ℝ) : deriv (along η M) u =
    η * (1 - legStep u) - η * u * deriv (rise (-5 / 6) (-29 / 48)) u + M * deriv wide u := by
  have hl := ((contDiff_rise (-5 / 6) (-29 / 48)).differentiable (by simp) u).hasDerivAt
  have hw := (contDiff_wide.differentiable (by simp) u).hasDerivAt
  refine (((((hasDerivAt_id u).const_mul η).mul (hl.const_sub 1)).add
    (hw.const_mul M))).deriv.trans ?_
  simp [legStep]
  ring

section

variable {η M : ℝ} (hη : 0 < η) (hM : 0 < M)

include hη hM

theorem along_lt_zero {u : ℝ} (hu : u < 0) : along η M u < 0 := by
  rcases lt_or_ge (-5 / 8) u with h | h
  · have h1 : legStep u ≤ 1 := mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)
    have := mul_neg_of_pos_of_neg hM (wide_neg_of_mem h hu)
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hη.le hu.le)
      (sub_nonneg.2 h1)
    simp only [along]
    linarith
  · have h1 : legStep u < 1 := (rise_strictMono (c := -5 / 6) (d := -29 / 48) (by norm_num)
      (by norm_num) (v := -29 / 48) (by linarith) (by norm_num) (by linarith) (by norm_num)
      ).trans_le (rise_of_mem (by norm_num) (by norm_num) le_rfl (by norm_num)).le
    have := mul_nonpos_of_nonneg_of_nonpos hM.le (wide_nonpos hu.le)
    have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hη hu) (sub_pos.2 h1)
    simp only [along]
    linarith

/-- A combination of the two positions has the sign of the parameter. -/
theorem mix_lt_zero {σ u : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hu : u < 0) :
    (1 - σ) * (η * u) + σ * along η M u < 0 := by
  rcases hσ.2.lt_or_eq with h | rfl
  · linarith [mul_neg_of_pos_of_neg (sub_pos.2 h) (mul_neg_of_pos_of_neg hη hu),
      mul_nonpos_of_nonneg_of_nonpos hσ.1 (along_lt_zero hη hM hu).le]
  · linarith [along_lt_zero hη hM hu]

omit hη in
theorem deriv_along_leg {u : ℝ} (h₁ : -29 / 48 ≤ u) (h₂ : u < -3 / 8) :
    deriv (along η M) u < 0 := by
  rw [deriv_along_eq, deriv_rise_of_mem (by norm_num) (by norm_num) (.inr h₁) (by linarith),
    legStep_of_mem h₁ (by linarith)]
  linarith [mul_neg_of_pos_of_neg hM (deriv_wide_leg h₁ h₂)]

theorem along_eq_zero {u : ℝ} : along η M u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, along_zero]⟩
  rcases lt_trichotomy u 0 with hu | hu | hu
  · exact absurd h (along_lt_zero hη hM hu).ne
  · exact hu
  · have := along_lt_zero hη hM (neg_lt_zero.2 hu)
    rw [along_neg, h, neg_zero] at this
    exact absurd this (lt_irrefl 0)

omit hη in
theorem along_strictAnti_leg {u v : ℝ} (h₁ : -29 / 48 ≤ u) (huv : u < v) (h₂ : v ≤ -9 / 16) :
    along η M v < along η M u := by
  rw [along_of_leg_le (by linarith) (by linarith), along_of_leg_le h₁ (by linarith),
    wide_of_mem (by linarith) (by linarith), wide_of_mem h₁ (by linarith),
    mul_lt_mul_iff_right₀ hM, turnCubic, turnCubic]
  have : 0 < 512 / 27 * (u ^ 2 + u * v + v ^ 2) - 8 := by nlinarith
  nlinarith [mul_pos (sub_pos.2 huv) this]

omit hη in
theorem along_strictMono_top {u v : ℝ} (h₁ : -3 / 16 ≤ u) (huv : u < v) (h₂ : v ≤ 0) :
    along η M u < along η M v := by
  rw [along_of_leg_le (by linarith) h₂, along_of_leg_le (by linarith) (by linarith),
    wide_of_mem (by linarith) (by linarith), wide_of_mem (by linarith) h₂,
    mul_lt_mul_iff_right₀ hM, turnCubic, turnCubic]
  have : 0 < 8 - 512 / 27 * (u ^ 2 + u * v + v ^ 2) := by nlinarith
  nlinarith [mul_pos (sub_pos.2 huv) this]

omit hη in
theorem deriv_along_top {u : ℝ} (h₁ : -3 / 8 < u) (h₂ : u ≤ 0) : 0 < deriv (along η M) u := by
  rw [deriv_along_eq, deriv_rise_of_mem (by norm_num) (by norm_num) (.inr (by linarith)) h₂,
    legStep_of_mem (by linarith) h₂]
  linarith [mul_pos hM (deriv_wide_top h₁ h₂)]

omit hη hM in
theorem deriv_along_outer {u : ℝ} (h : u ≤ -5 / 6) : deriv (along η M) u = η := by
  rw [deriv_along_eq, deriv_rise_of_mem (by norm_num) (by norm_num) (.inl h) (by linarith),
    legStep_of_le h]
  have : deriv wide u = 0 := by
    have he : wide =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds (show u < -5 / 8 by linarith)] with v hv
      exact wide_of_le hv.le
    rw [he.deriv_eq, deriv_const]
  rw [this]
  ring

omit hη in
/-- The height of the finger grows, apart from the legs and the top. -/
theorem stepSum_lt {u v : ℝ} (huv : u < v) (hv : v ≤ 0) :
    legStep u + 4 * M * topStep u < legStep v + 4 * M * topStep v ∨ v ≤ -5 / 6 ∨
      (-29 / 48 ≤ u ∧ v ≤ -9 / 16) ∨ -3 / 16 ≤ u := by
  have h₁ : legStep u ≤ legStep v := rise_mono (by norm_num) (by norm_num) huv.le hv
  have h₂ : topStep u ≤ topStep v := rise_mono (by norm_num) (by norm_num) huv.le hv
  by_contra hcon
  simp only [not_or, not_and, not_lt, not_le] at hcon
  obtain ⟨hle, hv', hmid, hu'⟩ := hcon
  rcases lt_or_ge u (-29 / 48) with hu | hu
  · have := rise_strictMono (c := -5 / 6) (d := -29 / 48) (by norm_num) (by norm_num) huv hv hu hv'
    simp only [legStep] at hle h₁
    linarith [mul_le_mul_of_nonneg_left h₂ hM.le]
  · have := rise_strictMono (c := -9 / 16) (d := -3 / 16) (by norm_num) (by norm_num) huv hv hu'
      (hmid hu)
    simp only [topStep] at hle h₂
    linarith [mul_lt_mul_of_pos_left this hM]

/-- On the plateaux of the height the position is strictly monotone. -/
theorem along_ne_of_plateau {u v : ℝ} (huv : u < v) (hv : v ≤ 0)
    (h : v ≤ -5 / 6 ∨ (-29 / 48 ≤ u ∧ v ≤ -9 / 16) ∨ -3 / 16 ≤ u) :
    along η M u ≠ along η M v := by
  rcases h with h | h | h
  · rw [along_of_le h, along_of_le (by linarith)]
    exact (mul_lt_mul_of_pos_left huv hη).ne
  · exact (along_strictAnti_leg hM h.1 huv h.2).ne'
  · exact (along_strictMono_top hM h huv hv).ne

omit hη hM in
/-- A map with odd first and even third part is injective when it is to the left of the middle. -/
theorem injective_of_left {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₀ : ∀ u, u < 0 → f u 0 < 0) (hodd : ∀ u, f (-u) 0 = -f u 0)
    (heven₁ : ∀ u, f (-u) 1 = f u 1) (heven₂ : ∀ u, f (-u) 2 = f u 2)
    (hinj : ∀ u v, u < v → v ≤ 0 → f u ≠ f v) : Injective f := by
  have hsign : ∀ u, (f u 0 < 0 ↔ u < 0) ∧ (0 < f u 0 ↔ 0 < u) := fun u => by
    have hz : f 0 0 = 0 := by
      have h1 := hodd 0
      rw [neg_zero] at h1
      linarith
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · exact ⟨iff_of_true (h₀ u hu) hu, iff_of_false (by linarith [h₀ u hu]) (by linarith)⟩
    · simp [hz]
    · have := h₀ (-u) (by linarith)
      rw [hodd] at this
      exact ⟨iff_of_false (by linarith) (by linarith), iff_of_true (by linarith) hu⟩
  have hneg : ∀ u v, f u = f v → f (-u) = f (-v) := fun u v e => by
    ext j
    fin_cases j
    · show f (-u) 0 = f (-v) 0
      rw [hodd, hodd, e]
    · show f (-u) 1 = f (-v) 1
      rw [heven₁, heven₁, e]
    · show f (-u) 2 = f (-v) 2
      rw [heven₂, heven₂, e]
  intro u v e
  by_contra hne
  wlog huv : u < v generalizing u v
  · exact this e.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 huv) (Ne.symm hne))
  rcases le_or_gt v 0 with hv | hv
  · exact hinj u v huv hv e
  · have hu : 0 < u := (hsign u).2.1 (e ▸ (hsign v).2.2 hv)
    exact hinj (-v) (-u) (by linarith) (by linarith) (hneg u v e).symm

omit hη hM in
theorem fingerRise_apply (τ u : ℝ) :
    (fingerRise η M τ u 0 =
      (1 - smoothTransition (3 * τ - 1)) * (η * u) + smoothTransition (3 * τ - 1) * along η M u) ∧
    fingerRise η M τ u 1 = 0 ∧
    fingerRise η M τ u 2 = -1 + smoothTransition (3 * τ) *
      ((1 - smoothTransition (3 * τ - 2)) * ((4 * M + 1) * liftStep u) +
        smoothTransition (3 * τ - 2) * (legStep u + 4 * M * topStep u)) :=
  ⟨rfl, rfl, rfl⟩

omit hη hM in
theorem stage_cases (τ : ℝ) :
    smoothTransition (3 * τ - 1) = 0 ∨ (smoothTransition (3 * τ) = 1 ∧
      (smoothTransition (3 * τ - 2) < 1 ∨
        (smoothTransition (3 * τ - 2) = 1 ∧ smoothTransition (3 * τ - 1) = 1))) := by
  rcases le_or_gt (3 * τ - 1) 0 with h | h
  · exact .inl (smoothTransition.zero_of_nonpos h)
  refine .inr ⟨smoothTransition.one_of_one_le (by linarith), ?_⟩
  rcases lt_or_ge (3 * τ - 2) 1 with h' | h'
  · exact .inl (smoothTransition.lt_one_of_lt_one h')
  · exact .inr ⟨smoothTransition.one_of_one_le h', smoothTransition.one_of_one_le (by linarith)⟩

theorem fingerRise_injective (τ : ℝ) : Injective (fingerRise η M τ) := by
  set σ := smoothTransition (3 * τ - 1)
  have hσ : σ ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  refine injective_of_left (fun u hu => mix_lt_zero hη hM hσ hu) (fun u => ?_) (fun _ => rfl)
    (fun u => ?_) fun u v huv hv e => ?_
  · simp only [(fingerRise_apply _ _).1, along_neg]; ring
  · simp only [(fingerRise_apply _ _).2.2, legStep_neg, topStep_neg, liftStep_neg]
  have e₀ := congrArg (fun w => w 0) e
  have e₂ := congrArg (fun w => w 2) e
  simp only [(fingerRise_apply _ _).1, (fingerRise_apply _ _).2.2] at e₀ e₂
  change (1 - σ) * (η * u) + σ * along η M u = (1 - σ) * (η * v) + σ * along η M v at e₀
  rcases stage_cases τ with h | ⟨h₁, h | ⟨h₃, h₂⟩⟩
  · simp only [σ, h] at e₀
    nlinarith [mul_lt_mul_of_pos_left huv hη]
  · -- the lift still grows
    rw [h₁] at e₂
    set ρ := smoothTransition (3 * τ - 2)
    have hl : liftStep u ≤ liftStep v := rise_mono (by norm_num) (by norm_num) huv.le hv
    have hsum : legStep u + 4 * M * topStep u ≤ legStep v + 4 * M * topStep v :=
      add_le_add (rise_mono (by norm_num) (by norm_num) huv.le hv) (mul_le_mul_of_nonneg_left
        (rise_mono (by norm_num) (by norm_num) huv.le hv) (by linarith))
    rcases le_or_gt v (-5 / 6) with hv' | hv'
    · rw [along_of_le hv', along_of_le (by linarith)] at e₀
      nlinarith [mul_lt_mul_of_pos_left huv hη]
    rcases le_or_gt (-3 / 16) u with hu' | hu'
    · rcases hσ.2.lt_or_eq with h' | h'
      · nlinarith [mul_lt_mul_of_pos_left huv hη, along_strictMono_top (η := η) hM hu' huv hv,
          hσ.1]
      · rw [h'] at e₀
        linarith [along_strictMono_top (η := η) hM hu' huv hv]
    have := rise_strictMono (c := -5 / 6) (d := -3 / 16) (by norm_num) (by norm_num) huv hv hu' hv'
    simp only [liftStep] at hl e₂
    nlinarith [mul_le_mul_of_nonneg_left hsum (smoothTransition.nonneg (3 * τ - 2)),
      mul_lt_mul_of_pos_left this (mul_pos (sub_pos.2 h) (by linarith : (0 : ℝ) < 4 * M + 1))]
  · simp only [σ, h₂] at e₀
    rw [h₁, h₃] at e₂
    rcases stepSum_lt hM huv hv with h | h
    · linarith
    · exact along_ne_of_plateau hη hM huv hv h (by linarith)

theorem fingerRoll_injective {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) :
    Injective (fingerRoll η M θ) := by
  refine injective_of_left (fun u hu => along_lt_zero hη hM hu) (fun u => along_neg η M u)
    (fun u => by simp [fingerRoll, topStep_neg]) (fun u => by
      simp [fingerRoll, topStep_neg, legStep_neg]) fun u v huv hv e => ?_
  have e₀ : along η M u = along η M v := congrArg (fun w => w 0) e
  have e₁ : cos θ * (4 * M * topStep u) = cos θ * (4 * M * topStep v) := congrArg (fun w => w 1) e
  have e₂ : -1 + legStep u + sin θ * (4 * M * topStep u) =
      -1 + legStep v + sin θ * (4 * M * topStep v) := congrArg (fun w => w 2) e
  rcases stepSum_lt hM huv hv with h | h
  · have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    rcases eq_or_ne (cos θ) 0 with hc | hc
    · have : sin θ = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [this] at e₂
      linarith
    · have := mul_left_cancel₀ hc e₁
      rw [this] at e₂
      linarith
  · exact along_ne_of_plateau hη hM huv hv h e₀

omit hη hM in
/-- Regularity to the left of the middle gives regularity. -/
theorem deriv_ne_zero_of_left {f : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f)
    (hsym : ∀ j, ∃ c : ℝ, ∀ u, f (-u) j = c * f u j)
    (h : ∀ u, u ≤ 0 → ∃ j, deriv (fun v => f v j) u ≠ 0) (u : ℝ) : deriv f u ≠ 0 := by
  have hcomp : ∀ u j, deriv f u j = deriv (fun v => f v j) u := fun u j =>
    (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt u
      ((hf.differentiable (by simp)) u).hasDerivAt)).deriv.symm
  intro e
  have hz : ∀ j, deriv (fun v => f v j) u = 0 := fun j => by rw [← hcomp, e]; rfl
  rcases le_or_gt u 0 with hu | hu
  · exact (h u hu).elim fun j hj => hj (hz j)
  obtain ⟨j, hj⟩ := h (-u) (by linarith)
  obtain ⟨c, hc⟩ := hsym j
  have he : (fun v => f v j) = fun v => c * (fun w => f w j) (-v) := funext fun v => by
    simp only [← hc, neg_neg]
  have hfj : HasDerivAt (fun w => f w j) 0 (-(-u)) := by
    rw [neg_neg, ← hz j]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) j).differentiable.comp
      (hf.differentiable (by simp))) u).hasDerivAt
  refine hj ?_
  rw [he]
  have h' := (HasDerivAt.comp (-u) (h₂ := fun w => f w j) hfj (hasDerivAt_neg (-u))).const_mul c
  exact h'.deriv.trans (by simp)

theorem deriv_fingerRise_ne_zero (τ u : ℝ) : deriv (fingerRise η M τ) u ≠ 0 := by
  refine deriv_ne_zero_of_left (f := fingerRise η M τ)
    ((contDiff_fingerRise η M).comp (contDiff_const.prodMk contDiff_id) :) (fun j => ?_)
    (fun u hu => ?_) u
  · fin_cases j
    · refine ⟨-1, fun u => ?_⟩
      show fingerRise η M τ (-u) 0 = -1 * fingerRise η M τ u 0
      simp only [(fingerRise_apply _ _).1, along_neg]; ring
    · exact ⟨1, fun u => (one_mul _).symm⟩
    · refine ⟨1, fun u => ?_⟩
      show fingerRise η M τ (-u) 2 = 1 * fingerRise η M τ u 2
      simp only [(fingerRise_apply _ _).2.2, legStep_neg, topStep_neg, liftStep_neg, one_mul]
  have hx := ((hasDerivAt_id u).const_mul η).const_mul (1 - smoothTransition (3 * τ - 1)) |>.add
    ((((contDiff_along η M).differentiable (by simp)) u).hasDerivAt.const_mul
      (smoothTransition (3 * τ - 1)))
  have hl := ((contDiff_rise (-5 / 6) (-3 / 16)).differentiable (by simp) u).hasDerivAt
  have hg := ((contDiff_rise (-5 / 6) (-29 / 48)).differentiable (by simp) u).hasDerivAt
  have ht := ((contDiff_rise (-9 / 16) (-3 / 16)).differentiable (by simp) u).hasDerivAt
  have hz := ((((hl.const_mul (4 * M + 1)).const_mul (1 - smoothTransition (3 * τ - 2))).add
    ((hg.add (ht.const_mul (4 * M))).const_mul (smoothTransition (3 * τ - 2)))).const_mul
      (smoothTransition (3 * τ))).const_add (-1)
  have hzd : deriv (fun v => fingerRise η M τ v 2) u = _ := hz.deriv
  have hxd : deriv (fun v => fingerRise η M τ v 0) u = _ := hx.deriv
  have hl0 := deriv_rise_nonneg (c := -5 / 6) (d := -3 / 16) (by norm_num) (by norm_num) hu
  have hg0 := deriv_rise_nonneg (c := -5 / 6) (d := -29 / 48) (by norm_num) (by norm_num) hu
  have ht0 := deriv_rise_nonneg (c := -9 / 16) (d := -3 / 16) (by norm_num) (by norm_num) hu
  have hρ := smoothTransition.nonneg (3 * τ - 2)
  rcases stage_cases τ with h | ⟨h₁, h | ⟨h₃, h₂⟩⟩
  · exact ⟨0, by rw [hxd, h]; simp [hη.ne']⟩
  · have hσ := smoothTransition.le_one (3 * τ - 1)
    rcases le_or_gt u (-5 / 6) with h' | h'
    · exact ⟨0, by rw [hxd, deriv_along_outer h']; nlinarith⟩
    rcases le_or_gt (-3 / 16) u with h'' | h''
    · refine ⟨0, ?_⟩
      rw [hxd]
      rcases hσ.lt_or_eq with hlt | heq
      · nlinarith [mul_pos (sub_pos.2 hlt) hη, mul_nonneg (smoothTransition.nonneg (3 * τ - 1))
          (deriv_along_top (η := η) hM (u := u) (by linarith) hu).le]
      · rw [heq]
        linarith [deriv_along_top (η := η) hM (u := u) (by linarith) hu]
    refine ⟨2, ?_⟩
    rw [hzd, h₁, one_mul]
    have := deriv_rise_pos (c := -5 / 6) (d := -3 / 16) (by norm_num) (by norm_num) h' h''
    nlinarith [mul_pos (sub_pos.2 h) (mul_pos (by linarith : (0 : ℝ) < 4 * M + 1) this),
      mul_nonneg hρ (add_nonneg hg0 (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * M) ht0))]
  · by_cases hp : u ≤ -5 / 6 ∨ (-29 / 48 ≤ u ∧ u ≤ -9 / 16) ∨ -3 / 16 ≤ u
    · refine ⟨0, ?_⟩
      rw [hxd, h₂, sub_self, zero_mul, zero_add, one_mul]
      rcases hp with h' | h' | h'
      · rw [deriv_along_outer h']; exact hη.ne'
      · exact (deriv_along_leg hM h'.1 (by linarith)).ne
      · exact (deriv_along_top hM (by linarith) hu).ne'
    simp only [not_or, not_and, not_le] at hp
    refine ⟨2, ?_⟩
    rw [hzd, h₁, h₃, sub_self, zero_mul, zero_add, one_mul, one_mul]
    rcases lt_or_ge u (-29 / 48) with h' | h'
    · linarith [deriv_rise_pos (c := -5 / 6) (d := -29 / 48) (by norm_num) (by norm_num) hp.1 h',
        mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * M) ht0]
    · linarith [mul_pos (by linarith : (0 : ℝ) < 4 * M)
        (deriv_rise_pos (c := -9 / 16) (d := -3 / 16) (by norm_num) (by norm_num) (hp.2.1 h')
          hp.2.2)]

theorem deriv_fingerRoll_ne_zero {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) (u : ℝ) :
    deriv (fingerRoll η M θ) u ≠ 0 := by
  refine deriv_ne_zero_of_left (f := fingerRoll η M θ)
    ((contDiff_fingerRoll η M).comp (contDiff_const.prodMk contDiff_id) :) (fun j => ?_)
    (fun u hu => ?_) u
  · fin_cases j
    · exact ⟨-1, fun u => by simp [fingerRoll, along_neg]⟩
    · exact ⟨1, fun u => by simp [fingerRoll, topStep_neg]⟩
    · exact ⟨1, fun u => by simp [fingerRoll, topStep_neg, legStep_neg]⟩
  have hg := ((contDiff_rise (-5 / 6) (-29 / 48)).differentiable (by simp) u).hasDerivAt
  have ht := ((contDiff_rise (-9 / 16) (-3 / 16)).differentiable (by simp) u).hasDerivAt
  have hzd : deriv (fun v => fingerRoll η M θ v 2) u = _ :=
    ((hg.const_add (-1)).add ((ht.const_mul (4 * M)).const_mul (sin θ))).deriv
  have hyd : deriv (fun v => fingerRoll η M θ v 1) u = _ :=
    ((ht.const_mul (4 * M)).const_mul (cos θ)).deriv
  by_cases hp : u ≤ -5 / 6 ∨ (-29 / 48 ≤ u ∧ u ≤ -9 / 16) ∨ -3 / 16 ≤ u
  · refine ⟨0, ?_⟩
    show deriv (along η M) u ≠ 0
    rcases hp with h' | h' | h'
    · rw [deriv_along_outer h']; exact hη.ne'
    · exact (deriv_along_leg hM h'.1 (by linarith)).ne
    · exact (deriv_along_top hM (by linarith) hu).ne'
  simp only [not_or, not_and, not_le] at hp
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have hy := hcon 1
  have hz := hcon 2
  rw [hyd] at hy
  rw [hzd] at hz
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hg0 := deriv_rise_nonneg (c := -5 / 6) (d := -29 / 48) (by norm_num) (by norm_num) hu
  have ht0 := deriv_rise_nonneg (c := -9 / 16) (d := -3 / 16) (by norm_num) (by norm_num) hu
  rcases lt_or_ge u (-29 / 48) with h' | h'
  · linarith [deriv_rise_pos (c := -5 / 6) (d := -29 / 48) (by norm_num) (by norm_num) hp.1 h',
      mul_nonneg hs (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * M) ht0)]
  · have hpos := mul_pos (by linarith : (0 : ℝ) < 4 * M)
      (deriv_rise_pos (c := -9 / 16) (d := -3 / 16) (by norm_num) (by norm_num) (hp.2.1 h') hp.2.2)
    have hc : cos θ = 0 := (mul_eq_zero.1 hy).resolve_right hpos.ne'
    have : sin θ = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [this] at hz
    linarith

end

theorem deriv_axisPart_pos {u : ℝ} (h₁ : -7 / 12 < u) (h₂ : u < 7 / 12) :
    0 < deriv axisPart u := by
  wlog hu : u ≤ 0 generalizing u
  · have he : axisPart = fun v => -(axisPart (-v)) := funext fun v => by
      simp [axisPart, wide_neg, topStep_neg, neg_div]
    have hpos := this (u := -u) (by linarith) (by linarith) (by linarith)
    have h' := (HasDerivAt.comp u (h₂ := axisPart)
      (differentiableAt_of_deriv_ne_zero hpos.ne').hasDerivAt (hasDerivAt_neg u)).neg
    rw [he]
    exact lt_of_lt_of_eq hpos ((h'.deriv.trans (by simp)).symm)
  have hw := (contDiff_wide.differentiable (by simp) u).hasDerivAt
  have ht :=
    (((contDiff_rise (-9 / 16) (-3 / 16)).differentiable (by simp) u).hasDerivAt).const_mul 4
  have hD : 0 < wide u ^ 2 + (4 * topStep u) ^ 2 := by
    rcases hu.lt_or_eq with h | rfl
    · linarith [sq_pos_of_neg (wide_neg_of_mem (by linarith) h), sq_nonneg (4 * topStep u)]
    · rw [wide_zero, topStep_of_mem (by norm_num) le_rfl]
      norm_num
  have hd : HasDerivAt axisPart _ u := hw.div ((hw.pow 2).add (ht.pow 2)) hD.ne'
  rw [hd.deriv]
  refine div_pos ?_ (pow_pos hD 2)
  rw [show rise (-9 / 16) (-3 / 16) u = topStep u from rfl]
  set W := wide u
  set T := topStep u
  set W' := deriv wide u
  set T' := deriv (rise (-9 / 16) (-3 / 16)) u
  have hW : W ≤ 0 := wide_nonpos hu
  have hT : 0 ≤ T := mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  have hT' : 0 ≤ T' := deriv_rise_nonneg (by norm_num) (by norm_num) hu
  suffices 0 < W' * (16 * T ^ 2 - W ^ 2) - 32 * W * T * T' by
    refine lt_of_lt_of_eq this ?_
    push_cast
    ring
  have hcross : 0 ≤ -(32 * W * T * T') := by
    nlinarith [mul_nonneg (mul_nonneg hT hT') (neg_nonneg.2 hW)]
  have hWu : W = turnCubic u := wide_of_mem (by linarith) hu
  have hTu : T = smoothTransition ((u - -9 / 16) / (-3 / 16 - -9 / 16)) :=
    rise_eq (by norm_num) (by norm_num) hu
  rcases lt_trichotomy u (-3 / 8) with h | rfl | h
  · -- out along the legs
    have hW' : W' < 0 := deriv_wide_leg (by linarith) h
    have hT8 : 4 * T < -W := by
      rw [hWu, turnCubic, hTu]
      set x := (u - -9 / 16) / (-3 / 16 - -9 / 16) with hx
      rcases le_or_gt x 0 with h' | h'
      · rw [smoothTransition.zero_of_nonpos h']
        have := turnCubic_neg_of_mem (show -5 / 8 ≤ u by linarith) (by linarith)
        rw [turnCubic] at this
        linarith
      · have hle : x ≤ 1 / 2 := by rw [hx, div_le_iff₀ (by norm_num)]; linarith
        have := smoothTransition_le_self h'.le hle
        have hx' : x = 8 / 3 * (u + 9 / 16) := by rw [hx]; ring
        have hq : 512 / 27 * u ^ 2 - 64 / 9 * u - 16 < 0 := by nlinarith
        nlinarith [mul_pos (sub_pos.2 h) (neg_pos.2 hq)]
    nlinarith [mul_pos (neg_pos.2 hW') (show 0 < W ^ 2 - 16 * T ^ 2 by nlinarith)]
  · -- the turning point
    have hW'0 : W' = 0 := by
      rw [show W' = deriv wide (-3 / 8) from rfl, deriv_wide (by norm_num) (by norm_num)]
      norm_num
    have hT0 : 0 < T := rise_pos (by norm_num) (by norm_num) (by norm_num) hu
    have hT'0 : 0 < T' := deriv_rise_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hW0 : W < 0 := wide_neg_of_mem (by norm_num) (by norm_num)
    rw [hW'0]
    nlinarith [mul_pos (mul_pos hT0 hT'0) (neg_pos.2 hW0)]
  · -- over
    have hW' : 0 < W' := deriv_wide_top h hu
    have hT2 : 1 / 2 < T := by
      rw [hTu]
      refine lt_of_lt_of_le ?_ (smoothTransition.monotone (min_le_left _ 1))
      rw [← smoothTransition_half]
      exact smoothTransition_strictMonoOn ⟨by norm_num, by norm_num⟩
        ⟨le_min (div_nonneg (by linarith) (by norm_num)) zero_le_one, min_le_right _ _⟩
        (lt_min (by rw [lt_div_iff₀ (by norm_num)]; linarith) (by norm_num))
    have hW1 : -2 ≤ W := by
      rw [hWu, turnCubic]
      nlinarith [mul_nonneg (sq_nonneg (u + 3 / 8)) (show 0 ≤ 3 / 4 - u by linarith)]
    nlinarith [mul_pos hW' (show 0 < 16 * T ^ 2 - W ^ 2 by nlinarith)]

theorem deriv_axisPart_ne_zero {u : ℝ} (h₁ : -7 / 12 < u) (h₂ : u < 7 / 12) :
    deriv axisPart u ≠ 0 :=
  (deriv_axisPart_pos h₁ h₂).ne'

theorem axisPart_injOn : InjOn axisPart (Ioo (-7 / 12) (7 / 12)) := by
  refine (strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun u hu => ?_) fun u hu => ?_).injOn
  · have := deriv_axisPart_pos hu.1 hu.2
    exact (differentiableAt_of_deriv_ne_zero this.ne').continuousAt.continuousWithinAt
  · rw [interior_Ioo] at hu
    exact deriv_axisPart_pos hu.1 hu.2

end Canon.FingerProfile

end
