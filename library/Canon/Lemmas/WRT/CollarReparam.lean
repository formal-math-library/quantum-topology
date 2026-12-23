/-
Increasing smooth reparametrisations of the real line used to move links along a collar.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reparametrisations of a collar coordinate

A collar of a surface in a 3-manifold has a real coordinate across the surface.  Links are moved
along the collar by smooth maps of the line with positive derivative.  This file collects the
one-variable facts:

* `WRT.IsReparam ψ`: `ψ` is smooth with positive derivative; such maps are strictly increasing,
  closed under composition, and closed under convex combination.
* `WRT.interp ψ₀ ψ₁ u`: the convex combination of `ψ₀` and `ψ₁` with weight
  `Real.smoothTransition u`, equal to `ψ₀` for `u ≤ 0` and to `ψ₁` for `u ≥ 1`; it is jointly
  smooth in `(u, t)` and has positive derivative in `t` for every `u`.
* `WRT.pushDown`, `WRT.pushUp`: reparametrisations which are the identity outside `[-6, 6]` and
  send `0` below `-1`, respectively above `1`.
* `WRT.lowerCollar`, `WRT.upperCollar`: reparametrisations of the line onto `(-1, 0)` and onto
  `(0, 1)`.
-/

open Real

noncomputable section

namespace WRT

/-! ### The bump function -/

/-- The bump `t ↦ exp (-1 / (1 - t²))` on `(-1, 1)`, extended by zero. -/
def collarBump (t : ℝ) : ℝ := expNegInvGlue (1 - t ^ 2)

/-- The derivative of `expNegInvGlue` at a positive point `x` is `exp (-1/x) / x²`. -/
theorem hasDerivAt_expNegInvGlue_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
    have h2 : HasDerivAt (fun y : ℝ => -y⁻¹) ((x ^ 2)⁻¹) x := by
      have h3 := (hasDerivAt_inv hx.ne').neg
      have h4 : (-fun y : ℝ => y⁻¹) = fun y : ℝ => -y⁻¹ := rfl
      rw [h4] at h3
      simpa using h3
    exact (Real.hasDerivAt_exp _).comp x h2
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  simp [expNegInvGlue, not_le.mpr hy]

/-- The derivative of `expNegInvGlue` vanishes at every point `x ≤ 0`. -/
theorem deriv_expNegInvGlue_of_nonpos {x : ℝ} (hx : x ≤ 0) : deriv expNegInvGlue x = 0 := by
  have hmin : IsLocalMin expNegInvGlue x := by
    refine Filter.Eventually.of_forall fun y => ?_
    rw [expNegInvGlue.zero_of_nonpos hx]
    exact expNegInvGlue.nonneg y
  exact hmin.deriv_eq_zero

/-- For `y > 0` the square `y²` is less than `exp y`. -/
theorem sq_lt_exp {y : ℝ} (hy : 0 < y) : y ^ 2 < Real.exp y := by
  have h1 : y / 4 + 1 < Real.exp (y / 4) := Real.add_one_lt_exp (by positivity)
  have h2 : Real.exp y = Real.exp (y / 4) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h3 : (y / 4 + 1) ^ 4 < Real.exp (y / 4) ^ 4 :=
    pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  have h4 : y ^ 2 ≤ (y / 4 + 1) ^ 4 := by
    have : y ≤ (y / 4 + 1) ^ 2 := by nlinarith [sq_nonneg (y / 4 - 1)]
    calc y ^ 2 ≤ ((y / 4 + 1) ^ 2) ^ 2 := pow_le_pow_left₀ hy.le this 2
      _ = (y / 4 + 1) ^ 4 := by ring
  rw [h2]
  exact lt_of_le_of_lt h4 h3

/-- The derivative of `expNegInvGlue` is nonnegative. -/
theorem deriv_expNegInvGlue_nonneg (x : ℝ) : 0 ≤ deriv expNegInvGlue x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [deriv_expNegInvGlue_of_nonpos hx]
  · rw [(hasDerivAt_expNegInvGlue_of_pos hx).deriv]
    positivity

/-- The derivative of `expNegInvGlue` is less than `1` everywhere. -/
theorem deriv_expNegInvGlue_lt_one (x : ℝ) : deriv expNegInvGlue x < 1 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [deriv_expNegInvGlue_of_nonpos hx]
    exact one_pos
  · rw [(hasDerivAt_expNegInvGlue_of_pos hx).deriv]
    have hy : 0 < x⁻¹ := inv_pos.mpr hx
    have h := sq_lt_exp hy
    rw [Real.exp_neg, ← inv_pow]
    rw [inv_mul_lt_iff₀ (Real.exp_pos _)]
    simpa using h

/-- The bump function is smooth. -/
theorem contDiff_collarBump {n : ℕ∞} : ContDiff ℝ n collarBump :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

/-- The bump function is nonnegative. -/
theorem collarBump_nonneg (t : ℝ) : 0 ≤ collarBump t := expNegInvGlue.nonneg _

/-- The bump function vanishes outside the open interval `(-1, 1)`. -/
theorem collarBump_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : collarBump t = 0 := by
  refine expNegInvGlue.zero_of_nonpos ?_
  have : 1 ≤ t ^ 2 := by
    have := sq_le_sq' (a := 1) (b := |t|) (by linarith [abs_nonneg t]) ht
    simpa [sq_abs] using this
  linarith

/-- The value of the bump function at `0` is `exp (-1)`. -/
theorem collarBump_zero : collarBump 0 = Real.exp (-1) := by
  unfold collarBump
  have h : (1 : ℝ) - 0 ^ 2 = 1 := by norm_num
  rw [h, expNegInvGlue]
  simp

/-- The derivative of the bump function, by the chain rule. -/
theorem hasDerivAt_collarBump (t : ℝ) :
    HasDerivAt collarBump (deriv expNegInvGlue (1 - t ^ 2) * (-(2 * t))) t := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * t)) t := by
    have := ((hasDerivAt_id t).pow 2).const_sub 1
    simpa using this
  have h2 : HasDerivAt expNegInvGlue (deriv expNegInvGlue (1 - t ^ 2)) (1 - t ^ 2) :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable (by norm_num)).differentiableAt.hasDerivAt
  exact h2.comp t h1

/-- The derivative of the bump function is less than `2` in absolute value. -/
theorem abs_deriv_collarBump_lt (t : ℝ) : |deriv collarBump t| < 2 := by
  rw [(hasDerivAt_collarBump t).deriv, abs_mul, abs_neg, abs_mul, abs_two]
  rcases le_or_gt 1 |t| with ht | ht
  · have : (1 : ℝ) - t ^ 2 ≤ 0 := by
      have := sq_le_sq' (a := 1) (b := |t|) (by linarith [abs_nonneg t]) ht
      have h2 : (1 : ℝ) ≤ t ^ 2 := by simpa [sq_abs] using this
      linarith
    rw [deriv_expNegInvGlue_of_nonpos this]
    simp
  · have h1 := deriv_expNegInvGlue_lt_one (1 - t ^ 2)
    have h0 := deriv_expNegInvGlue_nonneg (1 - t ^ 2)
    rw [abs_of_nonneg h0]
    have h3 : 0 ≤ |t| := abs_nonneg t
    nlinarith

/-! ### Reparametrisations -/

/-- A reparametrisation of the line: a smooth map with positive derivative. -/
def IsReparam (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ ∀ t, 0 < deriv ψ t

/-- A reparametrisation is strictly increasing. -/
theorem IsReparam.strictMono {ψ : ℝ → ℝ} (h : IsReparam ψ) : StrictMono ψ :=
  strictMono_of_deriv_pos h.2

/-- A reparametrisation is differentiable. -/
theorem IsReparam.differentiable {ψ : ℝ → ℝ} (h : IsReparam ψ) : Differentiable ℝ ψ :=
  h.1.differentiable (by simp)

/-- The identity is a reparametrisation. -/
theorem isReparam_id : IsReparam (id : ℝ → ℝ) :=
  ⟨contDiff_id, fun t => by simp⟩

/-- The composition of two reparametrisations is a reparametrisation. -/
theorem IsReparam.comp {ψ φ : ℝ → ℝ} (h : IsReparam ψ) (h' : IsReparam φ) :
    IsReparam (ψ ∘ φ) := by
  refine ⟨h.1.comp h'.1, fun t => ?_⟩
  rw [deriv_comp t (h.differentiable _) (h'.differentiable t)]
  exact mul_pos (h.2 _) (h'.2 t)

/-! ### Convex interpolation -/

/-- The convex combination of two maps of the line with weight `Real.smoothTransition u`: it is
`ψ₀` for `u ≤ 0` and `ψ₁` for `u ≥ 1`. -/
def interp (ψ₀ ψ₁ : ℝ → ℝ) (u t : ℝ) : ℝ :=
  (1 - Real.smoothTransition u) * ψ₀ t + Real.smoothTransition u * ψ₁ t

/-- For a parameter `u ≤ 0` the interpolation is the first map. -/
theorem interp_of_nonpos (ψ₀ ψ₁ : ℝ → ℝ) {u : ℝ} (hu : u ≤ 0) (t : ℝ) :
    interp ψ₀ ψ₁ u t = ψ₀ t := by
  simp [interp, Real.smoothTransition.zero_of_nonpos hu]

/-- For a parameter `u ≥ 1` the interpolation is the second map. -/
theorem interp_of_one_le (ψ₀ ψ₁ : ℝ → ℝ) {u : ℝ} (hu : 1 ≤ u) (t : ℝ) :
    interp ψ₀ ψ₁ u t = ψ₁ t := by
  simp [interp, Real.smoothTransition.one_of_one_le hu]

/-- At the parameter `0` the interpolation is the first map. -/
@[simp]
theorem interp_zero (ψ₀ ψ₁ : ℝ → ℝ) : interp ψ₀ ψ₁ 0 = ψ₀ :=
  funext fun t => interp_of_nonpos ψ₀ ψ₁ le_rfl t

/-- At the parameter `1` the interpolation is the second map. -/
@[simp]
theorem interp_one (ψ₀ ψ₁ : ℝ → ℝ) : interp ψ₀ ψ₁ 1 = ψ₁ :=
  funext fun t => interp_of_one_le ψ₀ ψ₁ le_rfl t

/-- Where the two maps have the same value, every interpolation has this value. -/
theorem interp_eq_of_eq {ψ₀ ψ₁ : ℝ → ℝ} {t c : ℝ} (h₀ : ψ₀ t = c) (h₁ : ψ₁ t = c) (u : ℝ) :
    interp ψ₀ ψ₁ u t = c := by
  simp only [interp, h₀, h₁]
  ring

/-- The interpolation of two smooth maps is smooth in the parameter and the point jointly. -/
theorem contDiff_interp {ψ₀ ψ₁ : ℝ → ℝ} (h₀ : ContDiff ℝ (⊤ : ℕ∞) ψ₀)
    (h₁ : ContDiff ℝ (⊤ : ℕ∞) ψ₁) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => interp ψ₀ ψ₁ p.1 p.2) := by
  unfold interp
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.smoothTransition p.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact ((contDiff_const.sub hs).mul (h₀.comp contDiff_snd)).add (hs.mul (h₁.comp contDiff_snd))

/-- The derivative of an interpolation is the interpolation of the derivatives. -/
theorem hasDerivAt_interp {ψ₀ ψ₁ : ℝ → ℝ} (h₀ : Differentiable ℝ ψ₀) (h₁ : Differentiable ℝ ψ₁)
    (u t : ℝ) :
    HasDerivAt (interp ψ₀ ψ₁ u)
      ((1 - Real.smoothTransition u) * deriv ψ₀ t + Real.smoothTransition u * deriv ψ₁ t) t :=
  ((h₀ t).hasDerivAt.const_mul _).add ((h₁ t).hasDerivAt.const_mul _)

/-- A convex combination of reparametrisations is a reparametrisation. -/
theorem IsReparam.interp {ψ₀ ψ₁ : ℝ → ℝ} (h₀ : IsReparam ψ₀) (h₁ : IsReparam ψ₁) (u : ℝ) :
    IsReparam (interp ψ₀ ψ₁ u) := by
  refine ⟨?_, fun t => ?_⟩
  · unfold WRT.interp
    exact (contDiff_const.mul h₀.1).add (contDiff_const.mul h₁.1)
  · rw [(hasDerivAt_interp h₀.differentiable h₁.differentiable u t).deriv]
    have hs0 := Real.smoothTransition.nonneg u
    have hs1 := Real.smoothTransition.le_one u
    have hd0 := h₀.2 t
    have hd1 := h₁.2 t
    rcases eq_or_lt_of_le hs0 with h | h
    · rw [← h]
      simpa using hd0
    · have : 0 ≤ (1 - Real.smoothTransition u) * deriv ψ₀ t :=
        mul_nonneg (by linarith) hd0.le
      have : 0 < Real.smoothTransition u * deriv ψ₁ t := mul_pos h hd1
      linarith

/-- Convexity: an upper bound for both maps, interpolated, bounds the interpolated map. -/
theorem interp_le {ψ₀ ψ₁ : ℝ → ℝ} {t a₀ a₁ : ℝ} (h₀ : ψ₀ t ≤ a₀) (h₁ : ψ₁ t ≤ a₁) (u : ℝ) :
    interp ψ₀ ψ₁ u t ≤ (1 - Real.smoothTransition u) * a₀ + Real.smoothTransition u * a₁ := by
  unfold interp
  have hs0 := Real.smoothTransition.nonneg u
  have hs1 := Real.smoothTransition.le_one u
  have := mul_le_mul_of_nonneg_left h₀ (by linarith : 0 ≤ 1 - Real.smoothTransition u)
  have := mul_le_mul_of_nonneg_left h₁ hs0
  linarith

/-- Convexity, strict form: strict upper bounds for both maps give a strict bound. -/
theorem interp_lt {ψ₀ ψ₁ : ℝ → ℝ} {t a₀ a₁ : ℝ} (h₀ : ψ₀ t < a₀) (h₁ : ψ₁ t < a₁) (u : ℝ) :
    interp ψ₀ ψ₁ u t < (1 - Real.smoothTransition u) * a₀ + Real.smoothTransition u * a₁ := by
  unfold interp
  have hs0 := Real.smoothTransition.nonneg u
  have hs1 := Real.smoothTransition.le_one u
  rcases eq_or_lt_of_le hs0 with h | h
  · rw [← h]
    simpa using h₀
  · have := mul_le_mul_of_nonneg_left h₀.le (by linarith : 0 ≤ 1 - Real.smoothTransition u)
    have := mul_lt_mul_of_pos_left h₁ h
    linarith

/-- Convexity, strict form: strict lower bounds for both maps give a strict bound. -/
theorem lt_interp {ψ₀ ψ₁ : ℝ → ℝ} {t a₀ a₁ : ℝ} (h₀ : a₀ < ψ₀ t) (h₁ : a₁ < ψ₁ t) (u : ℝ) :
    (1 - Real.smoothTransition u) * a₀ + Real.smoothTransition u * a₁ < interp ψ₀ ψ₁ u t := by
  unfold interp
  have hs0 := Real.smoothTransition.nonneg u
  have hs1 := Real.smoothTransition.le_one u
  rcases eq_or_lt_of_le hs0 with h | h
  · rw [← h]
    simpa using h₀
  · have := mul_le_mul_of_nonneg_left h₀.le (by linarith : 0 ≤ 1 - Real.smoothTransition u)
    have := mul_lt_mul_of_pos_left h₁ h
    linarith

/-- Convexity with a common upper bound. -/
theorem interp_le_of_le {ψ₀ ψ₁ : ℝ → ℝ} {t c : ℝ} (h₀ : ψ₀ t ≤ c) (h₁ : ψ₁ t ≤ c) (u : ℝ) :
    interp ψ₀ ψ₁ u t ≤ c :=
  (interp_le h₀ h₁ u).trans_eq (by ring)

/-- Convexity with a common strict upper bound. -/
theorem interp_lt_of_lt {ψ₀ ψ₁ : ℝ → ℝ} {t c : ℝ} (h₀ : ψ₀ t < c) (h₁ : ψ₁ t < c) (u : ℝ) :
    interp ψ₀ ψ₁ u t < c :=
  (interp_lt h₀ h₁ u).trans_eq (by ring)

/-- Convexity with a common strict lower bound. -/
theorem lt_interp_of_lt {ψ₀ ψ₁ : ℝ → ℝ} {t c : ℝ} (h₀ : c < ψ₀ t) (h₁ : c < ψ₁ t) (u : ℝ) :
    c < interp ψ₀ ψ₁ u t :=
  (lt_interp h₀ h₁ u).trans_eq' (by ring)

/-! ### Pushing down and up -/

/-- A reparametrisation which is the identity outside `[-6, 6]` and moves `0` below `-1`. -/
def pushDown (t : ℝ) : ℝ := t - 3 * collarBump (t / 6)

/-- A reparametrisation which is the identity outside `[-6, 6]` and moves `0` above `1`. -/
def pushUp (t : ℝ) : ℝ := t + 3 * collarBump (t / 6)

/-- The derivative of the bump function rescaled to the interval `(-6, 6)`. -/
theorem hasDerivAt_collarBump_div (t : ℝ) :
    HasDerivAt (fun y : ℝ => collarBump (y / 6)) (deriv collarBump (t / 6) * (1 / 6)) t := by
  have h1 : HasDerivAt (fun y : ℝ => y / 6) (1 / 6) t := by
    simpa using (hasDerivAt_id t).div_const 6
  have h2 : HasDerivAt collarBump (deriv collarBump (t / 6)) (t / 6) :=
    ((contDiff_collarBump (n := 1)).differentiable (by norm_num)).differentiableAt.hasDerivAt
  exact HasDerivAt.comp (h₂ := collarBump) (h := fun y : ℝ => y / 6) t h2 h1

/-- The map `pushDown` is a reparametrisation, as the bump has derivative less than `2`. -/
theorem isReparam_pushDown : IsReparam pushDown := by
  refine ⟨?_, fun t => ?_⟩
  · unfold pushDown
    exact contDiff_id.sub (contDiff_const.mul (contDiff_collarBump.comp (contDiff_id.div_const 6)))
  · have h : HasDerivAt pushDown (1 - 3 * (deriv collarBump (t / 6) * (1 / 6))) t :=
      (hasDerivAt_id t).sub ((hasDerivAt_collarBump_div t).const_mul 3)
    rw [h.deriv]
    have := (abs_lt.mp (abs_deriv_collarBump_lt (t / 6))).2
    linarith

/-- The map `pushUp` is a reparametrisation. -/
theorem isReparam_pushUp : IsReparam pushUp := by
  refine ⟨?_, fun t => ?_⟩
  · unfold pushUp
    exact contDiff_id.add (contDiff_const.mul (contDiff_collarBump.comp (contDiff_id.div_const 6)))
  · have h : HasDerivAt pushUp (1 + 3 * (deriv collarBump (t / 6) * (1 / 6))) t :=
      (hasDerivAt_id t).add ((hasDerivAt_collarBump_div t).const_mul 3)
    rw [h.deriv]
    have := (abs_lt.mp (abs_deriv_collarBump_lt (t / 6))).1
    linarith

/-- The rescaled bump function vanishes outside `(-6, 6)`. -/
theorem collarBump_div_of_six_le_abs {t : ℝ} (ht : 6 ≤ |t|) : collarBump (t / 6) = 0 := by
  apply collarBump_of_one_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- The map `pushDown` is the identity outside `(-6, 6)`. -/
theorem pushDown_of_six_le_abs {t : ℝ} (ht : 6 ≤ |t|) : pushDown t = t := by
  simp [pushDown, collarBump_div_of_six_le_abs ht]

/-- The map `pushUp` is the identity outside `(-6, 6)`. -/
theorem pushUp_of_six_le_abs {t : ℝ} (ht : 6 ≤ |t|) : pushUp t = t := by
  simp [pushUp, collarBump_div_of_six_le_abs ht]

/-- The map `pushDown` moves no point up. -/
theorem pushDown_le_self (t : ℝ) : pushDown t ≤ t := by
  unfold pushDown
  have := collarBump_nonneg (t / 6)
  linarith

/-- The map `pushUp` moves no point down. -/
theorem self_le_pushUp (t : ℝ) : t ≤ pushUp t := by
  unfold pushUp
  have := collarBump_nonneg (t / 6)
  linarith

/-- Three times the value of the bump function at `0` is at least `1`. -/
theorem three_mul_collarBump_zero : 1 ≤ 3 * collarBump 0 := by
  rw [collarBump_zero, Real.exp_neg]
  have h := Real.exp_one_lt_d9
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith

/-- The map `pushDown` sends `0` to a point at or below `-1`. -/
theorem pushDown_zero_le : pushDown 0 ≤ -1 := by
  have h := three_mul_collarBump_zero
  simp only [pushDown, zero_div, zero_sub]
  linarith

/-- The map `pushUp` sends `0` to a point at or above `1`. -/
theorem one_le_pushUp_zero : 1 ≤ pushUp 0 := by
  have h := three_mul_collarBump_zero
  simp only [pushUp, zero_div, zero_add]
  linarith

/-- Points at negative height are pushed below `-1`. -/
theorem pushDown_lt_neg_one {t : ℝ} (ht : t < 0) : pushDown t < -1 :=
  lt_of_lt_of_le (isReparam_pushDown.strictMono ht) pushDown_zero_le

/-- Points at positive height are pushed above `1`. -/
theorem one_lt_pushUp {t : ℝ} (ht : 0 < t) : 1 < pushUp t :=
  lt_of_le_of_lt one_le_pushUp_zero (isReparam_pushUp.strictMono ht)

/-! ### The two halves of the collar -/

/-- A reparametrisation of the line onto the interval `(-1, 0)`. -/
def lowerCollar (t : ℝ) : ℝ := -1 / (1 + Real.exp t)

/-- A reparametrisation of the line onto the interval `(0, 1)`. -/
def upperCollar (t : ℝ) : ℝ := 1 / (1 + Real.exp (-t))

/-- The lower collar coordinate is negative. -/
theorem lowerCollar_neg (t : ℝ) : lowerCollar t < 0 := by
  unfold lowerCollar
  have h2 : 0 < 1 + Real.exp t := by positivity
  exact div_neg_of_neg_of_pos (by norm_num) h2

/-- The lower collar coordinate is greater than `-1`. -/
theorem neg_one_lt_lowerCollar (t : ℝ) : -1 < lowerCollar t := by
  unfold lowerCollar
  have h2 : 0 < Real.exp t := Real.exp_pos t
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- The upper collar coordinate is positive. -/
theorem upperCollar_pos (t : ℝ) : 0 < upperCollar t := by
  unfold upperCollar
  positivity

/-- The upper collar coordinate is less than `1`. -/
theorem upperCollar_lt_one (t : ℝ) : upperCollar t < 1 := by
  unfold upperCollar
  have h2 : 0 < Real.exp (-t) := Real.exp_pos _
  rw [div_lt_one (by positivity)]
  linarith

/-- Every height strictly between `-1` and `0` is a value of the lower collar coordinate. -/
theorem exists_lowerCollar_eq {t : ℝ} (h1 : -1 < t) (h2 : t < 0) : ∃ s, lowerCollar s = t := by
  have h3 : 0 < -1 / t - 1 := by
    rw [sub_pos, lt_div_iff_of_neg h2]
    linarith
  refine ⟨Real.log (-1 / t - 1), ?_⟩
  unfold lowerCollar
  rw [Real.exp_log h3]
  have h4 : (1 : ℝ) + (-1 / t - 1) = -1 / t := by ring
  rw [h4, div_div_eq_mul_div, div_neg, neg_mul, one_mul, neg_div, div_one, neg_neg]

/-- At positive parameters the lower collar coordinate is above `-1/2`. -/
theorem neg_half_lt_lowerCollar {t : ℝ} (ht : 0 < t) : -1 / 2 < lowerCollar t := by
  unfold lowerCollar
  have h1 : 1 < Real.exp t := Real.one_lt_exp_iff.2 ht
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- At negative parameters the lower collar coordinate is below `-1/2`. -/
theorem lowerCollar_lt_neg_half {t : ℝ} (ht : t < 0) : lowerCollar t < -1 / 2 := by
  unfold lowerCollar
  have h1 : Real.exp t < 1 := Real.exp_lt_one_iff.2 ht
  have h2 : 0 < Real.exp t := Real.exp_pos t
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- The lower collar coordinate is a reparametrisation. -/
theorem isReparam_lowerCollar : IsReparam lowerCollar := by
  refine ⟨?_, fun t => ?_⟩
  · unfold lowerCollar
    refine contDiff_const.div (contDiff_const.add Real.contDiff_exp) fun t => ?_
    positivity
  · have h1 : HasDerivAt (fun y : ℝ => 1 + Real.exp y) (Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_add 1
    have h2 : (1 + Real.exp t) ≠ 0 := by positivity
    have h3 := (hasDerivAt_const t (-1 : ℝ)).div h1 h2
    have h4 : lowerCollar = (fun _ : ℝ => (-1 : ℝ)) / fun y : ℝ => 1 + Real.exp y := rfl
    rw [h4, h3.deriv]
    have : 0 < Real.exp t := Real.exp_pos t
    have h5 : (0 * (1 + Real.exp t) - -1 * Real.exp t) = Real.exp t := by ring
    rw [h5]
    positivity

/-- The upper collar coordinate is a reparametrisation. -/
theorem isReparam_upperCollar : IsReparam upperCollar := by
  refine ⟨?_, fun t => ?_⟩
  · unfold upperCollar
    refine contDiff_const.div (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg))
      fun t => ?_
    positivity
  · have h0 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-t) * -1) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h1 : HasDerivAt (fun y : ℝ => 1 + Real.exp (-y)) (Real.exp (-t) * -1) t := by
      simpa using h0.const_add 1
    have h2 : (1 + Real.exp (-t)) ≠ 0 := by positivity
    have h3 := (hasDerivAt_const t (1 : ℝ)).div h1 h2
    have h4 : upperCollar = (fun _ : ℝ => (1 : ℝ)) / fun y : ℝ => 1 + Real.exp (-y) := rfl
    rw [h4, h3.deriv]
    have : 0 < Real.exp (-t) := Real.exp_pos _
    have h5 : (0 * (1 + Real.exp (-t)) - 1 * (Real.exp (-t) * -1)) = Real.exp (-t) := by ring
    rw [h5]
    positivity

end WRT
