/-
The side of the axis and the local sign of a planar map that preserves the real axis.
-/
import Canon.Lemmas.Topology.PlanarSign

/-!
# The local sign of a planar map that preserves the real axis

Let `g` be an injective continuous map of an open set of the plane that maps the points of the
real axis, and only them, to the real axis, increasingly.  Near a real point `x` the upper half
of a small disc around `x` is connected and is mapped off the axis, so it goes to one side of
the axis; by invariance of domain the lower half goes to the other side.

* `MarkedSurface.isOrientationPreservingAt_of_axis`: if the upper half goes to the upper side,
  `g` preserves orientation at `x`: on a small punctured disc no segment from `g y - g x` to
  `y - x` passes through the origin.
* `MarkedSurface.localSign_eq_one_iff_of_axis`: the local sign of `g` at `x` is `1` exactly when
  `g` maps the upper side of the axis to the upper side near `x`; otherwise the composite of `g`
  with the complex conjugation does, and the two do not both preserve orientation.
-/

open scoped ComplexConjugate
open Metric Set

namespace MarkedSurface

/-- An injective continuous map of an open set of the plane that maps the real axis to itself,
increasingly, and the upper half of a small disc around the real point `x` to the upper side of
the axis preserves orientation at `x`. -/
theorem isOrientationPreservingAt_of_axis {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : ContinuousOn g U) (hinj : InjOn g U) {x : ℂ} (hx : x ∈ U) (hx0 : x.im = 0)
    (haxis : ∀ z ∈ U, (g z).im = 0 ↔ z.im = 0)
    (hmono : ∀ z ∈ U, ∀ w ∈ U, z.im = 0 → w.im = 0 → z.re < w.re → (g z).re < (g w).re)
    {r : ℝ} (hr : 0 < r) (hup : ∀ z ∈ ball x r, z ∈ U → 0 < z.im → 0 < (g z).im) :
    IsOrientationPreservingAt g x := by
  obtain ⟨ε₀, hε₀, hε₀U⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨ε, hε, hεε₀, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ r :=
    ⟨min ε₀ r, lt_min hε₀ hr, min_le_left _ _, min_le_right _ _⟩
  have hεU : ball x ε ⊆ U := (ball_subset_ball hεε₀).trans hε₀U
  have hgx : (g x).im = 0 := (haxis x hx).2 hx0
  -- by invariance of domain the lower half of the disc goes to the lower side
  have hlow : ∀ z ∈ ball x ε, z.im < 0 → (g z).im < 0 := by
    have hopen : IsOpen (g '' ball x ε) :=
      Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball (hg.mono hεU) (hinj.mono hεU)
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 hopen (g x) ⟨x, mem_ball_self hε, rfl⟩
    have hmem : g x - ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ ball (g x) δ := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_of_nonneg (half_pos hδ).le]
      exact half_lt_self hδ
    obtain ⟨y, hy, hgy⟩ := hδsub hmem
    have hgyim : (g y).im < 0 := by
      rw [hgy, Complex.sub_im, hgx, Complex.mul_I_im, Complex.ofReal_re]
      linarith
    have hyim : y.im < 0 := by
      rcases lt_trichotomy y.im 0 with h | h | h
      · exact h
      · exact absurd ((haxis y (hεU hy)).2 h) hgyim.ne
      · exact absurd (hup y (ball_subset_ball hεr hy) (hεU hy) h) (not_lt.2 hgyim.le)
    intro z hz hzim
    have hS : IsPreconnected (ball x ε ∩ {w : ℂ | w.im < 0}) :=
      ((convex_ball x ε).inter (convex_halfSpace_im_lt 0)).isPreconnected
    have hcont : ContinuousOn (fun w => (g w).im) (ball x ε ∩ {w : ℂ | w.im < 0}) :=
      Complex.continuous_im.comp_continuousOn ((hg.mono hεU).mono inter_subset_left)
    by_contra hcon
    obtain ⟨c, hc, hc0⟩ :=
      hS.intermediate_value ⟨hy, hyim⟩ ⟨hz, hzim⟩ hcont ⟨hgyim.le, not_lt.1 hcon⟩
    exact (ne_of_lt hc.2) ((haxis c (hεU hc.1)).1 hc0)
  refine isOrientationPreservingAt_of_segment hε (hg.mono hεU) fun t ht y hy h0 => ?_
  obtain ⟨hyball, hyx⟩ := hy
  have hyU := hεU hyball
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_im, Complex.smul_im, Complex.sub_im, Complex.zero_im, smul_eq_mul,
    hgx, hx0, sub_zero] at him
  simp only [Complex.add_re, Complex.smul_re, Complex.sub_re, Complex.zero_re, smul_eq_mul]
    at hre
  rcases lt_trichotomy y.im 0 with h | h | h
  · have h1 : (1 - t) * (g y).im + t * y.im < 0 :=
      convex_Iio (0 : ℝ) (hlow y hyball h) h (sub_nonneg.2 ht.2) ht.1 (by ring)
    exact h1.ne him
  · have hne : y.re ≠ x.re := fun e => hyx (Complex.ext e (h.trans hx0.symm))
    rcases lt_or_gt_of_ne hne with h' | h'
    · have h1 : (1 - t) * ((g y).re - (g x).re) + t * (y.re - x.re) < 0 :=
        convex_Iio (0 : ℝ) (sub_neg.2 (hmono y hyU x hx h hx0 h')) (sub_neg.2 h')
          (sub_nonneg.2 ht.2) ht.1 (by ring)
      exact h1.ne hre
    · have h1 : 0 < (1 - t) * ((g y).re - (g x).re) + t * (y.re - x.re) :=
        convex_Ioi (0 : ℝ) (sub_pos.2 (hmono x hx y hyU hx0 h h')) (sub_pos.2 h')
          (sub_nonneg.2 ht.2) ht.1 (by ring)
      exact h1.ne' hre
  · have h1 : 0 < (1 - t) * (g y).im + t * y.im :=
      convex_Ioi (0 : ℝ) (hup y (ball_subset_ball hεr hyball) hyU h) h (sub_nonneg.2 ht.2) ht.1
        (by ring)
    exact h1.ne' him

/-- An injective continuous map of an open set of the plane that maps the real axis to itself,
increasingly, has local sign `1` at a real point exactly when it maps the upper side of the axis
to the upper side near that point. -/
theorem localSign_eq_one_iff_of_axis {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : ContinuousOn g U) (hinj : InjOn g U) {x : ℂ} (hx : x ∈ U) (hx0 : x.im = 0)
    (haxis : ∀ z ∈ U, (g z).im = 0 ↔ z.im = 0)
    (hmono : ∀ z ∈ U, ∀ w ∈ U, z.im = 0 → w.im = 0 → z.re < w.re → (g z).re < (g w).re) :
    Complex.localSign g x = 1 ↔
      ∃ r > 0, ∀ z ∈ Metric.ball x r, z ∈ U → 0 < z.im → 0 < (g z).im := by
  have hsign : Complex.localSign g x = 1 ↔ IsOrientationPreservingAt g x := by
    unfold Complex.localSign
    split_ifs with h
    · simp [h]
    · simp only [h, iff_false]
      norm_num
  rw [hsign]
  constructor
  · intro hop
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
    have hS : IsPreconnected (ball x ε ∩ {w : ℂ | 0 < w.im}) :=
      ((convex_ball x ε).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hcont : ContinuousOn (fun w => (g w).im) (ball x ε ∩ {w : ℂ | 0 < w.im}) :=
      Complex.continuous_im.comp_continuousOn ((hg.mono hεU).mono inter_subset_left)
    by_contra hno
    -- some point of the upper half of the disc goes to the lower side, hence all of them
    obtain ⟨a, ha, hga⟩ : ∃ a ∈ ball x ε ∩ {w : ℂ | 0 < w.im}, (g a).im < 0 := by
      by_contra hne
      push Not at hne
      refine hno ⟨ε, hε, fun z hz hzU hzim => ?_⟩
      exact lt_of_le_of_ne (hne z ⟨hz, hzim⟩) fun h => hzim.ne' ((haxis z hzU).1 h.symm)
    have hall : ∀ z ∈ ball x ε ∩ {w : ℂ | 0 < w.im}, (g z).im < 0 := by
      intro z hz
      by_contra hcon
      obtain ⟨c, hc, hc0⟩ := hS.intermediate_value ha hz hcont ⟨hga.le, not_lt.1 hcon⟩
      exact (ne_of_gt hc.2) ((haxis c (hεU hc.1)).1 hc0)
    -- so the composite with the conjugation preserves orientation as well
    have hconj : IsOrientationPreservingAt (fun z => conj (g z)) x :=
      isOrientationPreservingAt_of_axis hU (Complex.continuous_conj.comp_continuousOn hg)
        (fun z hz w hw h => hinj hz hw ((starRingEnd ℂ).injective h)) hx hx0
        (fun z hz => by simpa using haxis z hz)
        (fun z hz w hw hz0 hw0 h => by simpa using hmono z hz w hw hz0 hw0 h)
        hε (fun z hz hzU hzim => by simpa using hall z ⟨hz, hzim⟩)
    exact Complex.not_isOrientationPreservingAt_conj hop hconj
  · rintro ⟨r, hr, hup⟩
    exact isOrientationPreservingAt_of_axis hU hg hinj hx hx0 haxis hmono hr hup

end MarkedSurface
