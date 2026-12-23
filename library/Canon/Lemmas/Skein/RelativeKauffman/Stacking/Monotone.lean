/-
Smooth increasing functions of one real variable with prescribed affine pieces.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Smooth increasing functions with prescribed affine pieces

Smooth functions on the real line with everywhere positive derivative which agree with given
increasing affine functions on given half-lines.

## Main results

* `Skein.exists_smooth_corner`: two increasing affine functions that meet at a point are joined
  by a smooth function with positive derivative which agrees with them outside any neighbourhood
  of the point.
* `Skein.exists_smooth_interp`: an increasing affine function on `(-∞, a]` and another on
  `[b, ∞)`, the first lower at `a` than the second at `b`, are joined by a smooth function with
  positive derivative.
* `Skein.exists_smooth_extend`: a smooth function with positive derivative which is affine from
  some point on can be changed beyond a later point so as to become another affine function.
-/

open scoped ContDiff

open Set

namespace Skein

/-- The derivative of a function that vanishes near a point vanishes at that point. -/
private theorem deriv_eq_zero_of_eventually {f : ℝ → ℝ} {w : ℝ} (h : ∀ᶠ v in nhds w, f v = 0) :
    deriv f w = 0 := by
  have h1 : f =ᶠ[nhds w] fun _ => (0 : ℝ) := h
  rw [h1.deriv_eq, deriv_const]

/-- A convex corner: two affine functions through the point `(w₀, y₀)`, of slopes `m₁ ≤ m₂`, are
joined by a smooth function with positive derivative, equal to the first up to `w₀` and to the
second from `w₀ + η` on. -/
private theorem exists_smooth_corner_le {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h : m₁ ≤ m₂) (w₀ y₀ : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ w, 0 < deriv f w) ∧
      (∀ w, w ≤ w₀ → f w = y₀ + m₁ * (w - w₀)) ∧
      ∀ w, w₀ + η ≤ w → f w = y₀ + m₂ * (w - w₀) := by
  set χ : ℝ → ℝ := fun w => Real.smoothTransition ((w - w₀) / η) with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const η)
  have hχm : Monotone χ := fun v w hvw =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hη.le)
  have hχ0 : ∀ w, w ≤ w₀ → χ w = 0 := fun w hw =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
  have hχ1 : ∀ w, w₀ + η ≤ w → χ w = 1 := fun w hw =>
    Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith))
  have hχd : Differentiable ℝ χ := hχs.differentiable (by simp)
  have hχ' : ∀ w, 0 ≤ deriv χ w := fun w => hχm.deriv_nonneg
  refine ⟨fun w => y₀ + m₁ * (w - w₀) + χ w * ((m₂ - m₁) * (w - w₀)), ?_, fun w => ?_,
    fun w hw => ?_, fun w hw => ?_⟩
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).add
      (hχs.mul (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  · have hd : HasDerivAt (fun w => y₀ + m₁ * (w - w₀) + χ w * ((m₂ - m₁) * (w - w₀)))
        (m₁ * 1 + (deriv χ w * ((m₂ - m₁) * (w - w₀)) + χ w * ((m₂ - m₁) * 1))) w :=
      ((((hasDerivAt_id w).sub_const w₀).const_mul m₁).const_add y₀).add
        ((hχd w).hasDerivAt.mul (((hasDerivAt_id w).sub_const w₀).const_mul (m₂ - m₁)))
    rw [hd.deriv]
    have hχn : 0 ≤ χ w := Real.smoothTransition.nonneg _
    have h3 : 0 ≤ deriv χ w * ((m₂ - m₁) * (w - w₀)) := by
      rcases le_or_gt w₀ w with hw | hw
      · exact mul_nonneg (hχ' w) (mul_nonneg (by linarith) (by linarith))
      · have : deriv χ w = 0 :=
          deriv_eq_zero_of_eventually ((eventually_lt_nhds hw).mono fun v hv => hχ0 v hv.le)
        rw [this, zero_mul]
    have h4 : 0 ≤ χ w * ((m₂ - m₁) * 1) := mul_nonneg hχn (by nlinarith)
    linarith
  · show y₀ + m₁ * (w - w₀) + χ w * ((m₂ - m₁) * (w - w₀)) = _
    rw [hχ0 w hw]
    ring
  · show y₀ + m₁ * (w - w₀) + χ w * ((m₂ - m₁) * (w - w₀)) = _
    rw [hχ1 w hw]
    ring

/-- **Smoothing a corner.**  Two increasing affine functions through the point `(w₀, y₀)`, of
slopes `m₁` and `m₂`, are joined by a smooth function with everywhere positive derivative which
equals the first up to `w₀ - η` and the second from `w₀ + η` on. -/
theorem exists_smooth_corner {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (w₀ y₀ : ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ w, 0 < deriv f w) ∧
      (∀ w, w ≤ w₀ - η → f w = y₀ + m₁ * (w - w₀)) ∧
      ∀ w, w₀ + η ≤ w → f w = y₀ + m₂ * (w - w₀) := by
  rcases le_total m₁ m₂ with h | h
  · obtain ⟨f, hf, hf', hl, hr⟩ := exists_smooth_corner_le h₁ h w₀ y₀ hη
    exact ⟨f, hf, hf', fun w hw => hl w (by linarith), hr⟩
  · -- the corner of the reflected functions is convex
    obtain ⟨g, hg, hg', hl, hr⟩ := exists_smooth_corner_le h₂ h (-w₀) (-y₀) hη
    refine ⟨fun w => -g (-w), (hg.comp contDiff_neg).neg, fun w => ?_, fun w hw => ?_,
      fun w hw => ?_⟩
    · have hd0 : HasDerivAt (fun w => g (-w)) (deriv g (-w) * -1) w :=
        (hg.differentiable (by simp) (-w)).hasDerivAt.comp w (hasDerivAt_neg w)
      have hd : HasDerivAt (fun w => -g (-w)) (-(deriv g (-w) * -1)) w := hd0.neg
      rw [hd.deriv, mul_neg_one, neg_neg]
      exact hg' _
    · show -g (-w) = _
      rw [hr (-w) (by linarith)]
      ring
    · show -g (-w) = _
      rw [hl (-w) (by linarith)]
      ring

/-- **Joining two affine functions.**  Let `w ↦ m₁ w + q₁` and `w ↦ m₂ w + q₂` be increasing
affine functions and `a < b` points such that the first function at `a` is less than the second
at `b`.  There is a smooth function with everywhere positive derivative which equals the first
function up to `a` and the second from `b` on. -/
theorem exists_smooth_interp {m₁ m₂ q₁ q₂ a b : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hab : a < b)
    (h : m₁ * a + q₁ < m₂ * b + q₂) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ w, 0 < deriv f w) ∧ (∀ w, w ≤ a → f w = m₁ * w + q₁) ∧
      ∀ w, b ≤ w → f w = m₂ * w + q₂ := by
  -- two corners, at `a + η` and at `b - η`, joined by a line
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ 4 * η < b - a ∧
      (m₁ + m₂) * η < m₂ * b + q₂ - (m₁ * a + q₁) := by
    have hg : 0 < m₂ * b + q₂ - (m₁ * a + q₁) := by linarith
    refine ⟨min ((b - a) / 5) ((m₂ * b + q₂ - (m₁ * a + q₁)) / (2 * (m₁ + m₂))),
      lt_min (by linarith) (div_pos hg (by linarith)), ?_, ?_⟩
    · have := min_le_left ((b - a) / 5) ((m₂ * b + q₂ - (m₁ * a + q₁)) / (2 * (m₁ + m₂)))
      linarith
    · have h3 := min_le_right ((b - a) / 5) ((m₂ * b + q₂ - (m₁ * a + q₁)) / (2 * (m₁ + m₂)))
      have h4 : (m₁ + m₂) * ((m₂ * b + q₂ - (m₁ * a + q₁)) / (2 * (m₁ + m₂))) =
          (m₂ * b + q₂ - (m₁ * a + q₁)) / 2 := by
        field_simp
      have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ m₁ + m₂)
      linarith
  set A : ℝ := m₁ * (a + η) + q₁ with hA
  set B : ℝ := m₂ * (b - η) + q₂ with hB
  have hlen : 0 < b - η - (a + η) := by linarith
  set μ : ℝ := (B - A) / (b - η - (a + η)) with hμ
  have hμ0 : 0 < μ := div_pos (by rw [hA, hB]; linarith) hlen
  have hμ1 : μ * (b - η - (a + η)) = B - A := div_mul_cancel₀ _ hlen.ne'
  obtain ⟨c₁, hc₁, hc₁', hc₁l, hc₁r⟩ := exists_smooth_corner h₁ hμ0 (a + η) A hη
  obtain ⟨c₂, hc₂, hc₂', hc₂l, hc₂r⟩ := exists_smooth_corner hμ0 h₂ (b - η) B hη
  -- the middle line passes through both corners
  have hmid : ∀ w, B + μ * (w - (b - η)) = A + μ * (w - (a + η)) := fun w => by
    linear_combination -hμ1
  refine ⟨fun w => c₁ w + c₂ w - (A + μ * (w - (a + η))),
    (hc₁.add hc₂).sub (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))),
    fun w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rcases lt_or_ge w (b - η - η) with hw | hw
    · -- here the second corner is the middle line
      have he : (fun w => c₁ w + c₂ w - (A + μ * (w - (a + η)))) =ᶠ[nhds w] c₁ := by
        filter_upwards [eventually_lt_nhds hw] with v hv
        rw [hc₂l v hv.le, hmid]
        ring
      rw [he.deriv_eq]
      exact hc₁' w
    · -- here the first corner is the middle line
      have hw' : a + η + η < w := by linarith
      have he : (fun w => c₁ w + c₂ w - (A + μ * (w - (a + η)))) =ᶠ[nhds w] c₂ := by
        filter_upwards [eventually_gt_nhds hw'] with v hv
        rw [hc₁r v hv.le]
        ring
      rw [he.deriv_eq]
      exact hc₂' w
  · show c₁ w + c₂ w - (A + μ * (w - (a + η))) = _
    rw [hc₁l w (by linarith), hc₂l w (by linarith), hmid, hA]
    ring
  · show c₁ w + c₂ w - (A + μ * (w - (a + η))) = _
    rw [hc₁r w (by linarith), hc₂r w (by linarith), hB]
    ring

/-- **Changing the affine end of a function.**  Let `f` be a smooth function with everywhere
positive derivative which equals the increasing affine function `w ↦ m w + q` from `c` on, and
let `c < a < b`.  For every increasing affine function `w ↦ m' w + q'` whose value at `b` exceeds
`m a + q` there is a smooth function with everywhere positive derivative which equals `f` up to
`a` and `w ↦ m' w + q'` from `b` on. -/
theorem exists_smooth_extend {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ w, 0 < deriv f w)
    {m q c : ℝ} (hm : 0 < m) (hfc : ∀ w, c ≤ w → f w = m * w + q) {m' q' a b : ℝ} (hm' : 0 < m')
    (hca : c < a) (hab : a < b) (h : m * a + q < m' * b + q') :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ w, 0 < deriv g w) ∧ (∀ w, w ≤ a → g w = f w) ∧
      ∀ w, b ≤ w → g w = m' * w + q' := by
  obtain ⟨e, he, he', hel, her⟩ := exists_smooth_interp hm hm' hab h
  refine ⟨fun w => f w + e w - (m * w + q),
    (hf.add he).sub ((contDiff_const.mul contDiff_id).add contDiff_const), fun w => ?_,
    fun w hw => ?_, fun w hw => ?_⟩
  · rcases lt_or_ge w a with hw | hw
    · have hev : (fun w => f w + e w - (m * w + q)) =ᶠ[nhds w] f := by
        filter_upwards [eventually_lt_nhds hw] with v hv
        rw [hel v hv.le]
        ring
      rw [hev.deriv_eq]
      exact hf' w
    · have hw' : c < w := by linarith
      have hev : (fun w => f w + e w - (m * w + q)) =ᶠ[nhds w] e := by
        filter_upwards [eventually_gt_nhds hw'] with v hv
        rw [hfc v hv.le]
        ring
      rw [hev.deriv_eq]
      exact he' w
  · show f w + e w - (m * w + q) = f w
    rw [hel w hw]
    ring
  · show f w + e w - (m * w + q) = _
    rw [hfc w (by linarith), her w hw]
    ring

end Skein
