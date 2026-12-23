/-
An arc in the plane which is wound about the unit circle and pulled across it.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.SlideWindow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# An arc wound about a circle

The band sum of the line `y = -3` and the unit circle along a vertical band is an arc which leaves
the line at the band, runs round the circle and returns.  Off the centre of the circle it can be
pulled straight to the graph of `slideGraph`, which passes the circle on the other side.

## Main definitions

* `Links5.Cerf.wrapArc`: the band sum.
* `Links5.Cerf.pullArc t`: the arcs on the way from the graph to the band sum.

## Main results

* `Links5.Cerf.injective_pullArc`, `deriv_pullArc_ne_zero`: the arcs are embedded.
* `Links5.Cerf.half_lt_norm_pullArc`: they miss the centre of the circle.
-/

open Set HandleCalculus HandleCalculus.Cerf
open scoped ContDiff Real

noncomputable section

namespace Links5.Cerf

/-- The cut-off of the arc: `1` for `|x| ≤ 5` and `0` for `6 ≤ |x|`. -/
def wrapCutoff (x : ℝ) : ℝ := Real.smoothTransition ((36 - x ^ 2) / 11)

/-- The abscissa of the arc on the line: `x / 12` for `|x| ≤ 6` and `x` for `7 ≤ |x|`. -/
def wrapLine (x : ℝ) : ℝ := x * (1 / 12 + 11 / 12 * Real.smoothTransition ((x ^ 2 - 36) / 13))

/-- The arc which comes along the line `y = -3` up to `x = -1/2`, runs round the unit circle and
leaves along the line from `x = 1/2` on. -/
def wrapArc (x : ℝ) : ℂ :=
  ⟨wrapCutoff x * Real.sin (π * x / 6) + (1 - wrapCutoff x) * wrapLine x,
    wrapCutoff x * Real.cos (π * x / 6) - 3 * (1 - wrapCutoff x)⟩

/-- The arcs on the way from the graph of `slideGraph` to the arc about the circle. -/
def pullArc (t x : ℝ) : ℂ := (1 - t) • (⟨x, slideGraph x⟩ : ℂ) + t • wrapArc x

/-! ### The profile functions -/

/-- The cut-off is smooth. -/
theorem contDiff_wrapCutoff : ContDiff ℝ ∞ wrapCutoff :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The abscissa on the line is smooth. -/
theorem contDiff_wrapLine : ContDiff ℝ ∞ wrapLine :=
  contDiff_id.mul (contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))))

/-- The graph is smooth. -/
theorem contDiff_slideGraph : ContDiff ℝ ∞ slideGraph :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))

/-- The square of a number of absolute value at most `a`. -/
theorem sq_le_of_abs_le {a x : ℝ} (hx : |x| ≤ a) : x ^ 2 ≤ a ^ 2 :=
  sq_le_sq.2 (hx.trans (le_abs_self a))

/-- The square of a number of absolute value at least `a`. -/
theorem le_sq_of_le_abs {a x : ℝ} (ha : 0 ≤ a) (hx : a ≤ |x|) : a ^ 2 ≤ x ^ 2 :=
  sq_le_sq.2 (by rwa [abs_of_nonneg ha])

theorem wrapCutoff_nonneg (x : ℝ) : 0 ≤ wrapCutoff x := Real.smoothTransition.nonneg _

theorem wrapCutoff_le_one (x : ℝ) : wrapCutoff x ≤ 1 := Real.smoothTransition.le_one _

theorem wrapCutoff_eq_one {x : ℝ} (hx : |x| ≤ 5) : wrapCutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith [sq_le_of_abs_le hx])

theorem wrapCutoff_eq_zero {x : ℝ} (hx : 6 ≤ |x|) : wrapCutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith [le_sq_of_le_abs (by norm_num) hx])

theorem wrapCutoff_pos {x : ℝ} (hx : |x| < 6) : 0 < wrapCutoff x :=
  Real.smoothTransition.pos_of_pos (by
    have : x ^ 2 < 6 ^ 2 := sq_lt_sq.2 (hx.trans_le (le_abs_self 6))
    linarith)

theorem slideGraph_of_le {x : ℝ} (hx : |x| ≤ 2) : slideGraph x = 3 := by
  rw [slideGraph, Real.smoothTransition.one_of_one_le (by linarith [sq_le_of_abs_le hx])]
  norm_num

theorem wrapLine_of_seven_le {x : ℝ} (hx : 7 ≤ |x|) : wrapLine x = x := by
  rw [wrapLine,
    Real.smoothTransition.one_of_one_le (by linarith [le_sq_of_le_abs (by norm_num) hx])]
  norm_num

theorem abs_wrapLine_le (x : ℝ) : |wrapLine x| ≤ |x| := by
  have h₀ := Real.smoothTransition.nonneg ((x ^ 2 - 36) / 13)
  have h₁ := Real.smoothTransition.le_one ((x ^ 2 - 36) / 13)
  rw [wrapLine, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg x) (abs_le.2 ⟨?_, ?_⟩) <;> linarith

/-- The cut-off falls on the positive half-line. -/
theorem antitoneOn_wrapCutoff : AntitoneOn wrapCutoff (Ici 0) := fun _ hx _ _ hxy =>
  Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left (pow_le_pow_left₀ hx hxy 2) _) (by norm_num))

/-- The graph falls on the positive half-line. -/
theorem antitoneOn_slideGraph : AntitoneOn slideGraph (Ici 0) := fun x hx y _ hxy => by
  have := Real.smoothTransition.monotone (div_le_div_of_nonneg_right
    (sub_le_sub_left (pow_le_pow_left₀ hx hxy 2) 9) (by norm_num : (0 : ℝ) ≤ 5))
  show -3 + 6 * _ ≤ -3 + 6 * _
  linarith

/-- The abscissa on the line grows on the positive half-line. -/
theorem strictMonoOn_wrapLine : StrictMonoOn wrapLine (Ici 0) := fun x hx y hy hxy => by
  have h := Real.smoothTransition.monotone (div_le_div_of_nonneg_right
    (sub_le_sub_right (pow_le_pow_left₀ hx hxy.le 2) 36) (by norm_num : (0 : ℝ) ≤ 13))
  have h₀ := Real.smoothTransition.nonneg ((x ^ 2 - 36) / 13)
  exact mul_lt_mul hxy (by linarith) (by linarith) hy

/-! ### The arcs -/

/-- The abscissa of the arc about the circle. -/
def wrapRe (x : ℝ) : ℝ :=
  wrapCutoff x * Real.sin (π * x / 6) + (1 - wrapCutoff x) * wrapLine x

/-- The height of the arc about the circle. -/
def wrapIm (x : ℝ) : ℝ := wrapCutoff x * (Real.cos (π * x / 6) + 3) - 3

theorem contDiff_wrapRe : ContDiff ℝ ∞ wrapRe :=
  (contDiff_wrapCutoff.mul (Real.contDiff_sin.comp (by fun_prop))).add
    ((contDiff_const.sub contDiff_wrapCutoff).mul contDiff_wrapLine)

theorem contDiff_wrapIm : ContDiff ℝ ∞ wrapIm :=
  (contDiff_wrapCutoff.mul ((Real.contDiff_cos.comp (by fun_prop)).add contDiff_const)).sub
    contDiff_const

/-- The coordinates of the arcs. -/
theorem pullArc_eq (t x : ℝ) : pullArc t x =
    ⟨(1 - t) * x + t * wrapRe x, (1 - t) * slideGraph x + t * wrapIm x⟩ := by
  refine Complex.ext ?_ ?_
  · simp [pullArc, wrapArc, wrapRe]
  · simp only [pullArc, wrapArc, wrapIm, Complex.add_im, Complex.smul_im, smul_eq_mul]
    ring

/-- The arcs are smooth in the time and the parameter together. -/
theorem contDiff_pullArc : ContDiff ℝ ∞ fun p : ℝ × ℝ => pullArc p.1 p.2 := by
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => wrapRe p.2 := contDiff_wrapRe.comp contDiff_snd
  have hi : ContDiff ℝ ∞ fun p : ℝ × ℝ => wrapIm p.2 := contDiff_wrapIm.comp contDiff_snd
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => slideGraph p.2 := contDiff_slideGraph.comp contDiff_snd
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((1 - p.1) * p.2 + p.1 * wrapRe p.2,
    (1 - p.1) * slideGraph p.2 + p.1 * wrapIm p.2) := by fun_prop
  exact (funext fun p => pullArc_eq p.1 p.2 : (fun p : ℝ × ℝ => pullArc p.1 p.2) = _) ▸
    Complex.equivRealProdCLM.symm.contDiff.comp h

/-- The first arc is the graph. -/
theorem pullArc_zero (x : ℝ) : pullArc 0 x = ⟨x, slideGraph x⟩ := by simp [pullArc]

/-- The last arc runs about the circle. -/
theorem pullArc_one (x : ℝ) : pullArc 1 x = wrapArc x := by simp [pullArc]

theorem wrapRe_of_six_le {x : ℝ} (hx : 6 ≤ |x|) : wrapRe x = wrapLine x := by
  rw [wrapRe, wrapCutoff_eq_zero hx]
  ring

theorem wrapIm_of_six_le {x : ℝ} (hx : 6 ≤ |x|) : wrapIm x = -3 := by
  rw [wrapIm, wrapCutoff_eq_zero hx]
  ring

/-- The ends of the arcs stay. -/
theorem pullArc_of_seven_le (t : ℝ) {x : ℝ} (hx : 7 ≤ |x|) : pullArc t x = ⟨x, -3⟩ := by
  have h6 : 6 ≤ |x| := le_trans (by norm_num) hx
  rw [pullArc_eq, wrapRe_of_six_le h6, wrapLine_of_seven_le hx, wrapIm_of_six_le h6,
    slideGraph_of_three_le (le_trans (by norm_num) hx)]
  refine Complex.ext ?_ ?_ <;> ring

/-- The arcs are symmetric. -/
theorem wrapRe_neg (x : ℝ) : wrapRe (-x) = -wrapRe x := by
  simp only [wrapRe, wrapCutoff, wrapLine, neg_sq, mul_neg, neg_div, Real.sin_neg]
  ring

theorem wrapIm_neg (x : ℝ) : wrapIm (-x) = wrapIm x := by
  simp only [wrapIm, wrapCutoff, neg_sq, mul_neg, neg_div, Real.cos_neg]

theorem slideGraph_neg (x : ℝ) : slideGraph (-x) = slideGraph x := by
  simp only [slideGraph, neg_sq]

/-- Right of the axis the arc about the circle is right of the axis. -/
theorem wrapRe_pos {x : ℝ} (hx : 0 < x) : 0 < wrapRe x := by
  have hl : 0 < wrapLine x := by
    have := strictMonoOn_wrapLine (mem_Ici.2 le_rfl) hx.le hx
    simpa [wrapLine] using this
  rcases lt_or_ge x 6 with h | h
  · have hs : 0 < Real.sin (π * x / 6) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      have := mul_lt_mul_of_pos_left h Real.pi_pos
      linarith)
    exact add_pos_of_pos_of_nonneg (mul_pos (wrapCutoff_pos (by rwa [abs_of_pos hx])) hs)
      (mul_nonneg (sub_nonneg.2 (wrapCutoff_le_one x)) hl.le)
  · rwa [wrapRe_of_six_le (by rwa [abs_of_pos hx])]

/-- Right of the axis the arc falls until it reaches the line. -/
theorem strictAntiOn_wrapIm : StrictAntiOn wrapIm (Icc 0 6) := fun x hx y hy hxy => by
  have hx6 : |x| < 6 := by rw [abs_of_nonneg hx.1]; exact hxy.trans_le hy.2
  have hc : Real.cos (π * y / 6) < Real.cos (π * x / 6) := by
    refine Real.strictAntiOn_cos ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_
    · have := hx.1; positivity
    · have := mul_le_mul_of_nonneg_left (hxy.le.trans hy.2) Real.pi_pos.le
      linarith
    · have := hy.1; positivity
    · have := mul_le_mul_of_nonneg_left hy.2 Real.pi_pos.le
      linarith
    · have := mul_lt_mul_of_pos_left hxy Real.pi_pos
      linarith
  have h := antitoneOn_wrapCutoff hx.1 hy.1 hxy.le
  have h₁ := mul_le_mul_of_nonneg_right h
    (show 0 ≤ Real.cos (π * y / 6) + 3 by linarith [Real.neg_one_le_cos (π * y / 6)])
  have h₂ := mul_lt_mul_of_pos_left (add_lt_add_left hc 3) (wrapCutoff_pos hx6)
  show _ - 3 < _ - 3
  linarith

/-- The arcs are symmetric. -/
theorem pullArc_neg (t x : ℝ) : pullArc t (-x) = ⟨-(pullArc t x).re, (pullArc t x).im⟩ := by
  rw [pullArc_eq, pullArc_eq, wrapRe_neg, wrapIm_neg, slideGraph_neg]
  refine Complex.ext ?_ ?_
  · show _ = -_
    ring
  · rfl

/-! ### Derivatives of the coordinates -/

/-- A function which falls on the positive half-line has no positive derivative there. -/
theorem deriv_nonpos_of_antitoneOn {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 0)) {x : ℝ} (hx : 0 < x) :
    deriv f x ≤ 0 := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
  exact hf.derivWithin_nonpos

theorem deriv_slideGraph_nonpos {x : ℝ} (hx : 0 < x) : deriv slideGraph x ≤ 0 :=
  deriv_nonpos_of_antitoneOn antitoneOn_slideGraph hx

/-- Right of the axis the arc about the circle falls until it reaches the line. -/
theorem deriv_wrapIm_neg {x : ℝ} (hx : 0 < x) (hx6 : x < 6) : deriv wrapIm x < 0 := by
  have hc : HasDerivAt (fun y => Real.cos (π * y / 6) + 3)
      (-Real.sin (π * x / 6) * (π * 1 / 6)) x :=
    (((hasDerivAt_id x).const_mul π).div_const 6).cos.add_const 3
  have h : HasDerivAt wrapIm _ x :=
    ((contDiff_wrapCutoff.differentiable (by simp) x).hasDerivAt.mul hc).sub_const 3
  have hs : 0 < Real.sin (π * x / 6) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
    have := mul_lt_mul_of_pos_left hx6 Real.pi_pos
    linarith)
  rw [h.deriv]
  have h₁ := mul_nonpos_of_nonpos_of_nonneg (deriv_nonpos_of_antitoneOn antitoneOn_wrapCutoff hx)
    (show 0 ≤ Real.cos (π * x / 6) + 3 by linarith [Real.neg_one_le_cos (π * x / 6)])
  have h₂ := mul_pos (wrapCutoff_pos (by rwa [abs_of_pos hx])) (mul_pos hs Real.pi_pos)
  linarith

/-- On the line the abscissa of the arc grows. -/
theorem deriv_wrapRe_pos {x : ℝ} (hx : 6 ≤ x) : 0 < deriv wrapRe x := by
  have hx0 : 0 < x := by linarith
  have h₁ : deriv wrapRe x = deriv wrapLine x := by
    have hu : UniqueDiffWithinAt ℝ (Ici (6 : ℝ)) x := uniqueDiffOn_Ici 6 x hx
    rw [← (contDiff_wrapRe.differentiable (by simp) x).derivWithin hu,
      ← (contDiff_wrapLine.differentiable (by simp) x).derivWithin hu]
    exact derivWithin_congr (fun y hy => wrapRe_of_six_le (hy.trans (le_abs_self y)))
      (wrapRe_of_six_le (hx.trans (le_abs_self x)))
  have h₂ : AntitoneOn (fun y => y / 12 - wrapLine y) (Ici 0) := fun a ha b hb hab => by
    have h := Real.smoothTransition.monotone (div_le_div_of_nonneg_right
      (sub_le_sub_right (pow_le_pow_left₀ ha hab 2) 36) (by norm_num : (0 : ℝ) ≤ 13))
    have h' := mul_le_mul hab h (Real.smoothTransition.nonneg _) hb
    show b / 12 - b * _ ≤ a / 12 - a * _
    linarith
  have h₃ := deriv_nonpos_of_antitoneOn h₂ hx0
  have h₄ : HasDerivAt (fun y => y / 12 - wrapLine y) _ x :=
    ((hasDerivAt_id x).div_const 12).sub
      (contDiff_wrapLine.differentiable (by simp) x).hasDerivAt
  rw [h₄.deriv] at h₃
  rw [h₁]
  linarith

/-- At the top of the circle the arc runs to the right. -/
theorem deriv_wrapRe_zero : deriv wrapRe 0 = π / 6 := by
  have h : wrapRe =ᶠ[nhds 0] fun x => Real.sin (π * x / 6) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 5)] with x hx
    have hx' : |x| ≤ 5 := by simpa using (Metric.mem_ball.1 hx).le
    rw [wrapRe, wrapCutoff_eq_one hx']
    ring
  have h' : HasDerivAt (fun x => Real.sin (π * x / 6)) _ 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul π).div_const 6).sin
  rw [h.deriv_eq, h'.deriv]
  simp

variable {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)

include ht

/-- The abscissa of an arc right of the axis. -/
theorem re_pullArc_pos {x : ℝ} (hx : 0 < x) : 0 < (pullArc t x).re := by
  rw [pullArc_eq]
  show 0 < (1 - t) * x + t * wrapRe x
  rcases ht.1.eq_or_lt with rfl | h
  · simpa using hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hx.le)
      (mul_pos h (wrapRe_pos hx))

/-- Right of the axis an arc does not meet itself. -/
theorem injOn_pullArc : InjOn (pullArc t) (Ioi 0) := by
  suffices h : ∀ x y : ℝ, 0 < x → x < y → pullArc t x ≠ pullArc t y by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with h' | h' | h'
    · exact absurd hxy (h x y hx h')
    · exact h'
    · exact absurd hxy.symm (h y x hy h')
  intro x y hx hxy he
  have hy := hx.trans hxy
  rw [pullArc_eq, pullArc_eq, Complex.mk.injEq] at he
  rcases ht.1.eq_or_lt with rfl | h
  · exact hxy.ne (by simpa using he.1)
  · rcases lt_or_ge x 6 with h6 | h6
    · refine ne_of_gt (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left
        (antitoneOn_slideGraph hx.le hy.le hxy.le) (sub_nonneg.2 ht.2))
        (mul_lt_mul_of_pos_left ?_ h)) he.2
      rcases le_or_gt y 6 with hy6 | hy6
      · exact strictAntiOn_wrapIm ⟨hx.le, h6.le⟩ ⟨hy.le, hy6⟩ hxy
      · rw [wrapIm_of_six_le (by rw [abs_of_pos hy]; exact hy6.le),
          ← wrapIm_of_six_le (x := 6) (le_abs_self 6)]
        exact strictAntiOn_wrapIm ⟨hx.le, h6.le⟩ ⟨by norm_num, le_rfl⟩ h6
    · refine ne_of_lt (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le
        (sub_nonneg.2 ht.2)) (mul_lt_mul_of_pos_left ?_ h)) he.1
      rw [wrapRe_of_six_le (by rwa [abs_of_pos hx]),
        wrapRe_of_six_le (by rw [abs_of_pos hy]; exact h6.trans hxy.le)]
      exact strictMonoOn_wrapLine hx.le hy.le hxy

/-- The arcs are embedded. -/
theorem injective_pullArc : Function.Injective (pullArc t) := by
  have h₀ : (pullArc t 0).re = 0 := by simp [pullArc_eq, wrapRe, wrapLine]
  have hneg {x : ℝ} (hx : x < 0) : (pullArc t x).re < 0 := by
    have := re_pullArc_pos ht (neg_pos.2 hx)
    rw [pullArc_neg] at this
    exact neg_pos.1 this
  intro x y hxy
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · refine neg_injective (injOn_pullArc ht (neg_pos.2 hx) (neg_pos.2 hy) ?_)
    rw [pullArc_neg, pullArc_neg, hxy]
  · exact absurd (hxy ▸ h₀) (hneg hx).ne
  · exact absurd (re_pullArc_pos ht hy) (hxy ▸ hneg hx).not_gt
  · exact absurd (hxy ▸ h₀) (hneg hy).ne
  · rfl
  · exact absurd (hxy ▸ h₀) (re_pullArc_pos ht hy).ne'
  · exact absurd (re_pullArc_pos ht hx) (hxy ▸ hneg hy).not_gt
  · exact absurd (hxy ▸ h₀) (re_pullArc_pos ht hx).ne'
  · exact injOn_pullArc ht hx hy hxy

/-- The arcs are immersed. -/
theorem deriv_pullArc_ne_zero (x : ℝ) : deriv (pullArc t) x ≠ 0 := by
  have hr (y : ℝ) :
      HasDerivAt (fun y => (pullArc t y).re) ((1 - t) * 1 + t * deriv wrapRe y) y := by
    simp only [pullArc_eq]
    exact ((hasDerivAt_id y).const_mul _).add
      ((contDiff_wrapRe.differentiable (by simp) y).hasDerivAt.const_mul t)
  have hi (y : ℝ) : HasDerivAt (fun y => (pullArc t y).im)
      ((1 - t) * deriv slideGraph y + t * deriv wrapIm y) y := by
    simp only [pullArc_eq]
    exact ((contDiff_slideGraph.differentiable (by simp) y).hasDerivAt.const_mul _).add
      ((contDiff_wrapIm.differentiable (by simp) y).hasDerivAt.const_mul t)
  -- The derivatives of the two coordinates do not vanish together right of the axis.
  have key {y : ℝ} (hy : 0 ≤ y) : (1 - t) * 1 + t * deriv wrapRe y ≠ 0 ∨
      (1 - t) * deriv slideGraph y + t * deriv wrapIm y ≠ 0 := by
    rcases ht.1.eq_or_lt with rfl | h
    · left; simp
    rcases hy.eq_or_lt with rfl | hy0
    · left
      rw [deriv_wrapRe_zero]
      have := Real.pi_pos
      have := ht.2
      positivity
    rcases lt_or_ge y 6 with h6 | h6
    · right
      have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) (deriv_slideGraph_nonpos hy0)
      have h₂ := mul_neg_of_pos_of_neg h (deriv_wrapIm_neg hy0 h6)
      linarith
    · left
      have h₁ := mul_pos h (deriv_wrapRe_pos h6)
      have h₂ := ht.2
      linarith
  intro h0
  have hd : HasDerivAt (pullArc t) 0 x := h0 ▸ ((contDiff_pullArc.comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun y : ℝ => (t, y))).differentiable
      (by simp) x).hasDerivAt
  have hre : HasDerivAt (fun y => (pullArc t y).re) 0 x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
  have him : HasDerivAt (fun y => (pullArc t y).im) 0 x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd
  rcases le_total 0 x with hx | hx
  · exact (key hx).elim (fun h => h ((hr x).unique hre)) fun h => h ((hi x).unique him)
  · have hn : HasDerivAt (fun y : ℝ => -y) (-1) (-x) := hasDerivAt_neg (-x)
    rw [← neg_neg x] at hre him
    have hre' : HasDerivAt (fun y => (pullArc t y).re) 0 (-x) := by
      simpa [pullArc_neg, Function.comp_def] using (hre.comp (-x) hn).fun_neg
    have him' : HasDerivAt (fun y => (pullArc t y).im) 0 (-x) := by
      simpa [pullArc_neg, Function.comp_def] using him.comp (-x) hn
    exact (key (neg_nonneg.2 hx)).elim (fun h => h ((hr _).unique hre')) fun h =>
      h ((hi _).unique him')

/-- The arcs miss the centre of the circle. -/
theorem half_lt_norm_pullArc (x : ℝ) : 1 / 2 < ‖pullArc t x‖ := by
  wlog hx : 0 ≤ x generalizing x
  · have h := this (-x) (by linarith)
    rwa [pullArc_neg, show ‖(⟨-(pullArc t x).re, (pullArc t x).im⟩ : ℂ)‖ = ‖pullArc t x‖ by
      rw [Complex.norm_def, Complex.norm_def, Complex.normSq_mk, Complex.normSq_apply,
        neg_mul_neg]] at h
  have h2 : 1 / 2 < √2 / 2 := by
    have : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  rcases le_or_gt x (3 / 2) with h | h
  · -- Here the arcs are above the circle.
    refine lt_of_lt_of_le ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm (pullArc t x)))
    have hc : Real.cos (π / 4) ≤ Real.cos (π * x / 6) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        (by linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le])
    have hi : wrapIm x = Real.cos (π * x / 6) := by
      rw [wrapIm, wrapCutoff_eq_one (by rw [abs_of_nonneg hx]; linarith)]
      ring
    rw [Real.cos_pi_div_four] at hc
    rw [pullArc_eq, hi, slideGraph_of_le (by rw [abs_of_nonneg hx]; linarith)]
    show _ < (1 - t) * 3 + t * Real.cos (π * x / 6)
    have h₁ := mul_le_mul_of_nonneg_left (h2.trans_le hc).le ht.1
    rcases ht.2.eq_or_lt with rfl | h₂
    · linarith
    · linarith
  rcases le_or_gt x (9 / 2) with h' | h'
  · -- Here they are to the right.
    refine lt_of_lt_of_le ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm (pullArc t x)))
    have hc : Real.cos (π / 4) ≤ Real.sin (π * x / 6) := by
      rw [← Real.cos_sub_pi_div_two, ← Real.cos_abs (_ - _)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
        (abs_le.2 ⟨?_, ?_⟩)
      · linarith [mul_le_mul_of_nonneg_left h.le Real.pi_pos.le]
      · linarith [mul_le_mul_of_nonneg_left h' Real.pi_pos.le]
    have hr : wrapRe x = Real.sin (π * x / 6) := by
      rw [wrapRe, wrapCutoff_eq_one (by rw [abs_of_nonneg hx]; linarith)]
      ring
    rw [Real.cos_pi_div_four] at hc
    rw [pullArc_eq, hr]
    show _ < (1 - t) * x + t * Real.sin (π * x / 6)
    have h₁ := mul_le_mul_of_nonneg_left (h2.trans_le hc).le ht.1
    have h₂ := mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 ht.2)
    rcases ht.2.eq_or_lt with rfl | h₃
    · linarith
    · linarith
  · -- Here they are below.
    refine lt_of_lt_of_le ?_ ((neg_le_abs _).trans (Complex.abs_im_le_norm (pullArc t x)))
    have hi : wrapIm x < -(1 / 2) := by
      rcases le_or_gt x 6 with h6 | h6
      · refine (strictAntiOn_wrapIm ⟨by norm_num, by norm_num⟩ ⟨hx, h6⟩ h').trans ?_
        rw [wrapIm, wrapCutoff_eq_one (by rw [abs_of_pos] <;> norm_num),
          show π * (9 / 2) / 6 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
        linarith
      · rw [wrapIm_of_six_le (h6.le.trans (le_abs_self x))]
        norm_num
    rw [pullArc_eq, slideGraph_of_three_le (by rw [abs_of_nonneg hx]; linarith)]
    show _ < -((1 - t) * -3 + t * wrapIm x)
    have h₁ := mul_le_mul_of_nonneg_left hi.le ht.1
    rcases ht.2.eq_or_lt with rfl | h₃
    · linarith
    · linarith

/-- The arcs stay in a strip. -/
theorem abs_im_pullArc_le (x : ℝ) : |(pullArc t x).im| ≤ 3 := by
  rw [pullArc_eq]
  have h₁ : |wrapIm x| ≤ 3 := by
    have h₀ := wrapCutoff_nonneg x
    have h₁ := wrapCutoff_le_one x
    have h₂ := Real.neg_one_le_cos (π * x / 6)
    have h₃ := Real.cos_le_one (π * x / 6)
    rw [wrapIm, abs_le]
    constructor <;> nlinarith
  have h₂ := abs_slideGraph_le x
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.2 ht.2)]
  linarith [mul_le_mul_of_nonneg_left h₁ ht.1,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.2 ht.2)]

/-- The arcs stay in a square. -/
theorem abs_re_pullArc_le (x : ℝ) : |(pullArc t x).re| ≤ max 7 |x| := by
  have h₁ : |wrapRe x| ≤ max 7 |x| := by
    have h₀ := wrapCutoff_nonneg x
    have h₁ := sub_nonneg.2 (wrapCutoff_le_one x)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h₀, abs_of_nonneg h₁]
    have h₂ := mul_le_mul_of_nonneg_left ((Real.abs_sin_le_one (π * x / 6)).trans
      ((by norm_num : (1 : ℝ) ≤ 7).trans (le_max_left 7 |x|))) h₀
    have h₃ := mul_le_mul_of_nonneg_left ((abs_wrapLine_le x).trans (le_max_right 7 |x|)) h₁
    linarith
  rw [pullArc_eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.2 ht.2)]
  linarith [mul_le_mul_of_nonneg_left h₁ ht.1,
    mul_le_mul_of_nonneg_left (le_max_right 7 |x|) (sub_nonneg.2 ht.2)]

end Links5.Cerf
