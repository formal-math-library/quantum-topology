/-
The pinch of a half disc of the upper half-plane onto the disc.
-/
import Canon.Lemmas.SkeinCount.DiscTurn
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.DiscClass

/-!
# Pinching a half disc

`halfPinch r` is `1` outside the half disc of radius `r` about the origin of the upper
half-plane, has one zero there, at `i r / 3`, and carries the diameter once round the unit circle.
-/

open Set Metric AlgebraicTopology JHolomorphic

noncomputable section

namespace SkeinsOnBranes

/-- The height of the pinch. -/
def pinchHeight (r : ℝ) (w : ℂ) : ℝ := min (r / 3) (max 0 (r - ‖w‖))

/-- The pinch of the half disc of radius `r`. -/
def halfPinch (r : ℝ) (w : ℂ) : ℂ :=
  (w - pinchHeight r w * Complex.I) / (w + pinchHeight r w * Complex.I)

variable {r : ℝ}

theorem pinchHeight_nonneg (hr : 0 < r) (w : ℂ) : 0 ≤ pinchHeight r w :=
  le_min (by positivity) (le_max_left _ _)

theorem pinchHeight_of_le (hr : 0 < r) {w : ℂ} (h : r ≤ ‖w‖) : pinchHeight r w = 0 := by
  rw [pinchHeight, max_eq_left (by linarith), min_eq_right (by positivity)]

theorem pinchHeight_of_small {w : ℂ} (h : ‖w‖ ≤ 2 * r / 3) : pinchHeight r w = r / 3 :=
  min_eq_left ((by linarith : r / 3 ≤ r - ‖w‖).trans (le_max_right _ _))

theorem add_height_ne_zero (hr : 0 < r) {w : ℂ} (hw : 0 ≤ w.im) :
    w + pinchHeight r w * Complex.I ≠ 0 := fun h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  have hs := pinchHeight_nonneg hr w
  have hw0 : w = 0 := Complex.ext h1 (by simp; linarith)
  rw [hw0, pinchHeight_of_small (by simpa using by positivity)] at h2
  simp at h2
  linarith

theorem continuousOn_halfPinch (hr : 0 < r) : ContinuousOn (halfPinch r) {w | 0 ≤ w.im} := by
  have hc : Continuous (pinchHeight r) :=
    continuous_const.min (continuous_const.max (continuous_const.sub continuous_norm))
  exact ((continuous_id.sub ((Complex.continuous_ofReal.comp hc).mul continuous_const)).continuousOn).div
    ((continuous_id.add ((Complex.continuous_ofReal.comp hc).mul continuous_const)).continuousOn)
    fun w hw => add_height_ne_zero hr hw

theorem halfPinch_of_le (hr : 0 < r) {w : ℂ} (h : r ≤ ‖w‖) : halfPinch r w = 1 := by
  have hw : w ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at h
    linarith
  simp [halfPinch, pinchHeight_of_le hr h, hw]

/-- The one zero of the pinch. -/
theorem eq_of_halfPinch_eq_zero (hr : 0 < r) {w : ℂ} (hw : 0 ≤ w.im) (h : halfPinch r w = 0) :
    w = (r / 3 : ℝ) * Complex.I := by
  rw [halfPinch, div_eq_zero_iff, or_iff_left (add_height_ne_zero hr hw), sub_eq_zero] at h
  have hn : ‖w‖ = pinchHeight r w := by
    have := congrArg norm h
    rwa [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (pinchHeight_nonneg hr w)] at this
  have hle : ‖w‖ ≤ r / 3 := hn ▸ min_le_left _ _
  rwa [pinchHeight_of_small (by linarith)] at h

/-- The angle of the pinch on the real line. -/
def pinchAngle (r x : ℝ) : ℝ :=
  Real.pi - 2 * Complex.arg ⟨pinchHeight r x, -x⟩

theorem re_pos_or_im_ne_zero (hr : 0 < r) (x : ℝ) :
    (⟨pinchHeight r x, -x⟩ : ℂ) ∈ Complex.slitPlane := by
  rcases eq_or_ne x 0 with rfl | hx
  · left
    show 0 < pinchHeight r ((0 : ℝ) : ℂ)
    rw [pinchHeight_of_small (by simp; positivity)]
    positivity
  · exact Or.inr (neg_ne_zero.2 hx)

theorem continuous_pinchAngle (hr : 0 < r) : Continuous (pinchAngle r) := by
  have hc : Continuous fun x : ℝ => pinchHeight r x :=
    continuous_const.min (continuous_const.max
      (continuous_const.sub (continuous_norm.comp Complex.continuous_ofReal)))
  have hq : Continuous fun x : ℝ => (⟨pinchHeight r x, -x⟩ : ℂ) := by
    have : (fun x : ℝ => (⟨pinchHeight r x, -x⟩ : ℂ)) = fun x : ℝ =>
        (pinchHeight r x : ℂ) + ((-x : ℝ) : ℂ) * Complex.I :=
      funext fun x => Complex.mk_eq_add_mul_I _ _
    rw [this]
    fun_prop
  exact continuous_const.sub (continuous_const.mul (continuous_iff_continuousAt.2 fun x =>
    (Complex.continuousAt_arg (re_pos_or_im_ne_zero hr x)).comp (f := fun x : ℝ =>
      (⟨pinchHeight r x, -x⟩ : ℂ)) hq.continuousAt))

theorem halfPinch_ofReal (hr : 0 < r) (x : ℝ) :
    halfPinch r x = Complex.exp (pinchAngle r x * Complex.I) := by
  set q : ℂ := ⟨pinchHeight r x, -x⟩ with hq
  set α := q.arg with hα
  have h1 : (x : ℂ) + pinchHeight r x * Complex.I = Complex.I * q := by
    apply Complex.ext <;> simp [hq]
  have h2 : (x : ℂ) - pinchHeight r x * Complex.I = -(Complex.I * (starRingEnd ℂ) q) := by
    apply Complex.ext <;> simp [hq]
  have hn : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (norm_ne_zero_iff.2 (Complex.slitPlane_ne_zero (re_pos_or_im_ne_zero hr x)))
  have e1 : q = (‖q‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := (Complex.norm_mul_exp_arg_mul_I q).symm
  have e2 : (starRingEnd ℂ) q = (‖q‖ : ℂ) * Complex.exp (-((α : ℂ) * Complex.I)) := by
    conv_lhs => rw [e1]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg]
  rw [halfPinch, h1, h2, neg_div, mul_div_mul_left _ _ Complex.I_ne_zero, e2]
  conv_lhs => arg 1; arg 2; rw [e1]
  rw [mul_div_mul_left _ _ hn, ← Complex.exp_sub, pinchAngle]
  have he : ((Real.pi - 2 * α : ℝ) : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I + (-((α : ℂ) * Complex.I) - (α : ℂ) * Complex.I) := by
    push_cast
    ring
  show _ = Complex.exp ((Real.pi - 2 * α : ℝ) * Complex.I)
  rw [he, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

theorem pinchAngle_of_le (hr : 0 < r) {x : ℝ} (hx : r ≤ x) : pinchAngle r x = 2 * Real.pi := by
  have hs : pinchHeight r (x : ℂ) = 0 := pinchHeight_of_le hr (by simp; exact le_trans hx (le_abs_self x))
  have : Complex.arg ⟨(0 : ℝ), -x⟩ = -(Real.pi / 2) :=
    Complex.arg_eq_neg_pi_div_two_iff.2 ⟨rfl, neg_neg_of_pos (hr.trans_le hx)⟩
  rw [pinchAngle, hs, this]
  ring

theorem pinchAngle_of_le_neg (hr : 0 < r) {x : ℝ} (hx : x ≤ -r) : pinchAngle r x = 0 := by
  have hs : pinchHeight r (x : ℂ) = 0 := pinchHeight_of_le hr (by simp; linarith [neg_le_abs x])
  have : Complex.arg ⟨(0 : ℝ), -x⟩ = Real.pi / 2 :=
    Complex.arg_eq_pi_div_two_iff.2 ⟨rfl, by show 0 < -x; linarith⟩
  rw [pinchAngle, hs, this]
  ring

/-- Near its zero the pinch has the class of the identical disc. -/
theorem discClass_halfPinch (hr : 0 < r) :
    discClass ({0}ᶜ : Set ℂ) (fun z => halfPinch r ((r / 3 : ℝ) * Complex.I + (r / 6 : ℝ) * z)) =
      discClass ({0}ᶜ : Set ℂ) fun z => z := by
  have hne : ∀ (t : ℝ) (z : ℂ), t ∈ Icc (0 : ℝ) 1 → ‖z‖ ≤ 1 → 4 * Complex.I + t * z ≠ 0 := by
    intro t z ht hz h
    have := congrArg norm (eq_neg_of_add_eq_zero_left h)
    simp [norm_neg, abs_of_nonneg ht.1] at this
    nlinarith [norm_nonneg z, ht.2]
  have hval : ∀ z : ℂ, ‖z‖ ≤ 1 →
      halfPinch r ((r / 3 : ℝ) * Complex.I + (r / 6 : ℝ) * z) = z / (4 * Complex.I + z) := by
    intro z hz
    have hn : ‖((r / 3 : ℝ) : ℂ) * Complex.I + (r / 6 : ℝ) * z‖ ≤ 2 * r / 3 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      nlinarith
    have h1 : ((r / 3 : ℝ) : ℂ) * Complex.I + (r / 6 : ℝ) * z - ((r / 3 : ℝ) : ℂ) * Complex.I =
        ((r / 6 : ℝ) : ℂ) * z := by ring
    have h2 : ((r / 3 : ℝ) : ℂ) * Complex.I + (r / 6 : ℝ) * z + ((r / 3 : ℝ) : ℂ) * Complex.I =
        ((r / 6 : ℝ) : ℂ) * (4 * Complex.I + z) := by push_cast; ring
    rw [halfPinch, pinchHeight_of_small hn, h1, h2, mul_div_mul_left]
    exact_mod_cast (by positivity : r / 6 ≠ 0)
  have hs : ∀ (s : unitInterval), (1 - (s : ℝ)) ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
  refine (discClass_eq_of_homotopy (u := fun z => halfPinch r ((r / 3 : ℝ) * Complex.I +
    (r / 6 : ℝ) * z)) (H := fun s z => z / (4 * Complex.I + ((1 - (s : ℝ) : ℝ) : ℂ) * z))
    (v := fun z => (1 / (4 * Complex.I)) * z) ?_ ?_ ?_ ?_).trans ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
    exact hne _ _ (hs p.1) (mem_closedBall_zero_iff.1 hp.2)
  · intro s z hz h0
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    rcases div_eq_zero_iff.1 (mem_singleton_iff.1 h0) with h | h
    · simp [h] at hz1
    · exact hne _ _ (hs s) hz1.le h
  · intro z hz
    refine Eq.trans ?_ (hval z (mem_closedBall_zero_iff.1 hz)).symm
    simp
  · intro z _
    simp [div_eq_mul_inv, mul_comm]
  refine discClass_eq_of_homotopy
    (H := fun s z => Complex.exp ((1 - (s : ℝ) : ℝ) * Complex.log (1 / (4 * Complex.I))) * z)
    (by fun_prop) ?_ ?_ ?_
  · intro s z hz h0
    rcases mul_eq_zero.1 (mem_singleton_iff.1 h0) with h | h
    · exact Complex.exp_ne_zero _ h
    · simp [h] at hz
  · intro z _
    have h4 : (1 : ℂ) / (4 * Complex.I) ≠ 0 :=
      div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    show Complex.exp (((1 - 0 : ℝ) : ℂ) * Complex.log (1 / (4 * Complex.I))) * z = _
    rw [sub_zero, Complex.ofReal_one, one_mul, Complex.exp_log h4]
  · intro z _
    simp

end SkeinsOnBranes
