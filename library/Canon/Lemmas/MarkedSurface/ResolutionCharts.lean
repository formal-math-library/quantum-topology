/-
Charts for curve diagrams: the smoothings of a crossing are locally straight, so that replacing
a crossing of a set by a smoothing preserves compactness and the local shape of the set; the
inverse function theorem gives the charts of the image of an immersed loop or arc in the plane;
and two crossing diameters of the closed disc with their resolutions.
-/
import Canon.MarkedSurface.CurveDiagram
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Lemmas.MarkedSurface.RoundCircle
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Complex.ReImTopology
import Canon.Lemmas.MarkedSurface.PlanarLocal

/-!
# Resolving a crossing

In a chart `e` of a space `S` with values in the plane, let a subset `K` be the cross (the union
of the two axes) and let a second subset `K₁` be a smoothing of the cross: the two axes outside
the open square `|re z| + |im z| < 1` together with two opposite sides of that square; outside
the chart the two subsets agree.  This file shows, in terms of charts alone:

* `MarkedSurface.abs_add_eq_max_iff`: in the coordinates `re z - im z` and `re z + im z` a
  smoothing is the union of the graphs of `± max 1 |·|`;
* `MarkedSurface.exists_straightening_smoothing`: hence near each of its points a smoothing is
  carried to the real line by a homeomorphism of the plane, a shear;
* `MarkedSurface.isCompact_of_resolution`: `K₁` is compact if `K` is;
* `MarkedSurface.exists_line_chart_of_resolution`: at its points in the chart, `K₁` is a line in
  some chart;
* `MarkedSurface.mem_and_exists_chart_of_resolution`: at its other points, and at the points
  which the chart sends outside the closed square, `K₁` has the charts of `K`;
* `MarkedSurface.IsResolution.isCurveDiagram_left`,
  `MarkedSurface.IsResolution.isCurveDiagram_right`: on a Hausdorff space the two resolutions of
  a curve diagram at a crossing are curve diagrams.

# Immersed loops and arcs

The second half of the file produces charts from parametrisations.

* `MarkedSurface.planarAt_cross_range_of_periodic`,
  `MarkedSurface.planarAt_line_range_of_periodic`: the image of a closed `C¹` curve is a cross
  near a transverse double point and a line near a simple point with nonzero velocity;
* `MarkedSurface.isCurveDiagram_range_of_periodic`: the image of an immersed loop in the plane
  whose only multiple points are transverse double points is a curve diagram;
* `MarkedSurface.planarAt_star_image_Icc_left`, `MarkedSurface.planarAt_star_image_Icc_right`,
  `MarkedSurface.planarAt_star_image_Icc_both`: the image of a `C¹` arc is a ray near an end
  point, and two rays near an end point to which the arc returns at its other end;
* `MarkedSurface.isCurveDiagram_image_Icc`: the image of an immersed arc in the plane that ends
  at marked points and whose only multiple points are transverse double points is a curve
  diagram;
* `MarkedSurface.eightCurve`: the figure-eight curve `t ↦ sin 2πt + i sin 4πt`, an immersed
  loop with one transverse double point;
* `MarkedSurface.nodalCubic`: the nodal cubic `t ↦ (t² - 1) + i t (t² - 1)`, an immersed arc
  with one transverse double point.

# Two crossing diameters of the disc

The closed unit disc with marked points on the unit circle, among them `1`, `i`, `-1`, `-i`.

* `MarkedSurface.isCurveDiagram_disc_cross`: the two diameters on the axes form a curve diagram,
  two arcs between marked points of the boundary that cross at the centre;
* `MarkedSurface.isResolution_disc_cross`: the two resolutions of this diagram at the centre, in
  the chart `x ↦ 2 x` of the open unit disc;
* `MarkedSurface.two_mul_mem_smoothing_one_iff`,
  `MarkedSurface.two_mul_mem_smoothing_neg_one_iff`: each resolution consists of two broken
  lines that join neighbouring marked points;
* `MarkedSurface.planarAt_disc_smoothing_line`: inside the open disc each resolution is a line
  in a chart;
* `MarkedSurface.injOn_brokenLine`, `MarkedSurface.isConnected_disc_brokenLine_diff`: each of
  the broken lines is parametrised by a linear function, and stays connected without the marked
  points;
* `MarkedSurface.IsCurveDiagram.inter_of_isOpen`: a compact part of a curve diagram in an open
  set is a curve diagram.

# Closed curves between two graphs

For a function `m ≥ 0` on the line, the region between the graphs of `-m` and `m` over an
interval `[a, b]` and the closed curve that bounds it are the images of a rectangle and of its
boundary under the rescaling `(x, y) ↦ (x, m x * y)` of the vertical lines.

* `MarkedSurface.exists_homeomorph_image_closedBall_eq_rect`: a homeomorphism of the plane
  carries the closed unit disc onto a rectangle and the unit circle onto its boundary;
* `MarkedSurface.fibreScale`, `MarkedSurface.fibreScaleHomeomorph`: the rescaling of the
  vertical lines, a homeomorphism of the plane if `m` is continuous and positive;
* `MarkedSurface.graphRegion`, `MarkedSurface.graphCurve`: the region and the closed curve, with
  `MarkedSurface.image_fibreScale_rect` and `MarkedSurface.image_fibreScale_frontier_rect`;
* `MarkedSurface.isConnected_graphCurve`, `MarkedSurface.isCompact_graphCurve`: the closed
  curve is connected and compact;
* `MarkedSurface.abs_half_add_add_abs_half_sub` and the lemmas after it: the coordinates
  `(x + y) / 2` and `(y - x) / 2`, in which the two diagonals of the plane are the two axes.
-/

open Topology Complex

namespace MarkedSurface

/-! ### Smoothings in sheared coordinates -/

/-- For real numbers `x`, `y` whose product is nonnegative, `|x + y| = |x| + |y|`. -/
theorem abs_add_of_mul_nonneg {x y : ℝ} (h : 0 ≤ x * y) : |x + y| = |x| + |y| := by
  rcases mul_nonneg_iff.1 h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (add_nonpos hx hy)]
    ring

/-- The smoothing of the cross through the quadrants where `x y ≥ 0`, in the coordinates
`a = x - y` and `b = x + y`: it is the set where `|b| = max 1 |a|`. -/
theorem abs_add_eq_max_iff {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    ((1 ≤ |x| + |y| ∧ (x = 0 ∨ y = 0)) ∨ (|x| + |y| = 1 ∧ 0 ≤ ε * (x * y))) ↔
      |x + y| = max 1 |x - y| := by
  constructor
  · rintro (⟨h1, rfl | rfl⟩ | ⟨h1, h2⟩)
    · simp only [abs_zero, zero_add, zero_sub, abs_neg] at h1 ⊢
      exact (max_eq_right h1).symm
    · simp only [abs_zero, add_zero, sub_zero] at h1 ⊢
      exact (max_eq_right h1).symm
    · have hxy : 0 ≤ x * y := (mul_nonneg_iff_of_pos_left hε).1 h2
      have h4 : |x - y| ≤ 1 := by
        rw [← h1]
        exact abs_sub x y
      rw [abs_add_of_mul_nonneg hxy, h1, max_eq_left h4]
  · intro h
    have h5 : |x - y| ≤ |x + y| := by
      rw [h]
      exact le_max_right _ _
    have hxy : 0 ≤ x * y := by
      have := sq_le_sq.2 h5
      nlinarith
    have h3 : |x + y| = |x| + |y| := abs_add_of_mul_nonneg hxy
    rcases le_or_gt |x - y| 1 with h4 | h4
    · right
      rw [max_eq_left h4] at h
      exact ⟨h3 ▸ h, mul_nonneg hε.le hxy⟩
    · left
      rw [max_eq_right h4.le] at h
      have hxy0 : x * y = 0 := by
        have := (sq_eq_sq_iff_abs_eq_abs (x + y) (x - y)).2 h
        nlinarith
      refine ⟨?_, mul_eq_zero.1 hxy0⟩
      rw [← h3, h]
      exact h4.le

/-- The smoothing of the cross through the quadrants where `x y ≤ 0`, in the coordinates
`a = x - y` and `b = x + y`: it is the set where `|a| = max 1 |b|`. -/
theorem abs_sub_eq_max_iff {ε : ℝ} (hε : ε < 0) (x y : ℝ) :
    ((1 ≤ |x| + |y| ∧ (x = 0 ∨ y = 0)) ∨ (|x| + |y| = 1 ∧ 0 ≤ ε * (x * y))) ↔
      |x - y| = max 1 |x + y| := by
  have h := abs_add_eq_max_iff (neg_pos.2 hε) x (-y)
  simpa [abs_neg, sub_eq_add_neg] using h

/-- The shear `(a, b) ↦ (a, b - σ max 1 |a|)` of the plane in the coordinates `a = re z - im z`
and `b = re z + im z`, as a homeomorphism of `ℂ`: it sends `z` to the point with real part
`re z - im z` and imaginary part `re z + im z - σ max 1 |re z - im z|`. -/
noncomputable def diagonalShear (σ : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := ((z.re - z.im : ℝ) : ℂ) + ((z.re + z.im - σ * max 1 |z.re - z.im| : ℝ) : ℂ) * I
  invFun w := (((w.re + (w.im + σ * max 1 |w.re|)) / 2 : ℝ) : ℂ) +
    ((((w.im + σ * max 1 |w.re|) - w.re) / 2 : ℝ) : ℂ) * I
  left_inv z := by
    apply Complex.ext
    · simp
    · simp
  right_inv w := by
    have h : (w.re + (w.im + σ * max 1 |w.re|)) / 2 - (w.im + σ * max 1 |w.re| - w.re) / 2 =
        w.re := by ring
    apply Complex.ext
    · simp
      ring
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      rw [h]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The real part of a sheared point. -/
theorem diagonalShear_re (σ : ℝ) (z : ℂ) : (diagonalShear σ z).re = z.re - z.im := by
  simp [diagonalShear]

/-- The imaginary part of a sheared point. -/
theorem diagonalShear_im (σ : ℝ) (z : ℂ) :
    (diagonalShear σ z).im = z.re + z.im - σ * max 1 |z.re - z.im| := by
  simp [diagonalShear]

/-- A set that, after a homeomorphism `ψ` of the plane, is given by the equation
`|re + im| = max 1 |re - im|` is carried to the real line near each of its points by a
homeomorphism of the plane. -/
theorem exists_straightening_of_abs_eq_max {P : Set ℂ} (ψ : ℂ ≃ₜ ℂ)
    (hP : ∀ z, z ∈ P ↔ |(ψ z).re + (ψ z).im| = max 1 |(ψ z).re - (ψ z).im|) {w : ℂ}
    (hw : w ∈ P) :
    ∃ V : Set ℂ, IsOpen V ∧ w ∈ V ∧ ∃ φ : ℂ ≃ₜ ℂ, φ w = 0 ∧ ∀ z ∈ V, (z ∈ P ↔ (φ z).im = 0) := by
  have hw' := (hP w).1 hw
  have hb : (ψ w).re + (ψ w).im ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hw'
    have : (1 : ℝ) ≤ max 1 |(ψ w).re - (ψ w).im| := le_max_left _ _
    linarith
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · refine ⟨ψ ⁻¹' {u | u.re + u.im < 0}, (isOpen_lt (by fun_prop) continuous_const).preimage
      ψ.continuous, hneg, ψ.trans ((diagonalShear (-1)).trans
        (Homeomorph.addRight (-(diagonalShear (-1) (ψ w))))),
      by simp, fun z hz => ?_⟩
    have hz' : (ψ z).re + (ψ z).im < 0 := hz
    have h1 : (diagonalShear (-1) (ψ w)).im = 0 := by
      rw [diagonalShear_im, ← hw', abs_of_neg hneg]
      ring
    simp only [Homeomorph.trans_apply, Homeomorph.coe_addRight, add_im, neg_im, h1, neg_zero,
      add_zero, diagonalShear_im]
    rw [hP z, abs_of_neg hz']
    constructor
    · intro h
      rw [← h]
      ring
    · intro h
      linarith
  · refine ⟨ψ ⁻¹' {u | 0 < u.re + u.im}, (isOpen_lt continuous_const (by fun_prop)).preimage
      ψ.continuous, hpos, ψ.trans ((diagonalShear 1).trans
        (Homeomorph.addRight (-(diagonalShear 1 (ψ w))))),
      by simp, fun z hz => ?_⟩
    have hz' : 0 < (ψ z).re + (ψ z).im := hz
    have h1 : (diagonalShear 1 (ψ w)).im = 0 := by
      rw [diagonalShear_im, ← hw', abs_of_pos hpos]
      ring
    simp only [Homeomorph.trans_apply, Homeomorph.coe_addRight, add_im, neg_im, h1, neg_zero,
      add_zero, diagonalShear_im]
    rw [hP z, abs_of_pos hz']
    constructor
    · intro h
      rw [← h]
      ring
    · intro h
      linarith

/-- A smoothing of the cross is locally a straight line: near each of its points `w` it is
carried to the real line by a homeomorphism of the plane that sends `w` to `0`. -/
theorem exists_straightening_smoothing {ε : ℝ} (hε : ε ≠ 0) {w : ℂ}
    (hw : w ∈ {z : ℂ | (1 ≤ |z.re| + |z.im| ∧ (z.re = 0 ∨ z.im = 0)) ∨
      (|z.re| + |z.im| = 1 ∧ 0 ≤ ε * (z.re * z.im))}) :
    ∃ V : Set ℂ, IsOpen V ∧ w ∈ V ∧ ∃ φ : ℂ ≃ₜ ℂ, φ w = 0 ∧
      ∀ z ∈ V, (z ∈ {z : ℂ | (1 ≤ |z.re| + |z.im| ∧ (z.re = 0 ∨ z.im = 0)) ∨
        (|z.re| + |z.im| = 1 ∧ 0 ≤ ε * (z.re * z.im))} ↔ (φ z).im = 0) := by
  rcases lt_or_gt_of_ne hε with hneg | hpos
  · refine exists_straightening_of_abs_eq_max Complex.conjCLE.toHomeomorph (fun z => ?_) hw
    have h := abs_sub_eq_max_iff hneg z.re z.im
    simpa [sub_eq_add_neg] using h
  · exact exists_straightening_of_abs_eq_max (Homeomorph.refl ℂ)
      (fun z => abs_add_eq_max_iff hpos z.re z.im) hw

/-- A smoothing of the cross is a closed subset of the plane. -/
theorem isClosed_smoothing (ε : ℝ) :
    IsClosed {z : ℂ | (1 ≤ |z.re| + |z.im| ∧ (z.re = 0 ∨ z.im = 0)) ∨
      (|z.re| + |z.im| = 1 ∧ 0 ≤ ε * (z.re * z.im))} := by
  have h1 : IsClosed {z : ℂ | 1 ≤ |z.re| + |z.im|} := isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {z : ℂ | z.re = 0} := isClosed_eq continuous_re continuous_const
  have h3 : IsClosed {z : ℂ | z.im = 0} := isClosed_eq continuous_im continuous_const
  have h4 : IsClosed {z : ℂ | |z.re| + |z.im| = 1} := isClosed_eq (by fun_prop) continuous_const
  have h5 : IsClosed {z : ℂ | 0 ≤ ε * (z.re * z.im)} := isClosed_le continuous_const (by fun_prop)
  exact (h1.inter (h2.union h3)).union (h4.inter h5)

/-- The closed square `|re z| + |im z| ≤ 1` is compact. -/
theorem isCompact_square : IsCompact {z : ℂ | |z.re| + |z.im| ≤ 1} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans hz

/-! ### Replacing a crossing by a smoothing -/

section resolution

variable {S : Type*} [TopologicalSpace S]

/-- If in a chart `e` whose target contains the closed square `|re z| + |im z| ≤ 1` the set `K`
is the cross and the set `K₁` is a smoothing of the cross, and `K₁` agrees with `K` outside the
chart, then a point outside the inverse image of the closed square lies on `K₁` exactly if it
lies on `K`. -/
theorem mem_resolution_iff_of_notMem {K K₁ : Set S} {ε : ℝ} (e : OpenPartialHomeomorph S ℂ)
    (hK : e '' (K ∩ e.source) = {z : ℂ | z.re = 0 ∨ z.im = 0} ∩ e.target)
    (hK₁ : e '' (K₁ ∩ e.source) = {z : ℂ | (1 ≤ |z.re| + |z.im| ∧ (z.re = 0 ∨ z.im = 0)) ∨
      (|z.re| + |z.im| = 1 ∧ 0 ≤ ε * (z.re * z.im))} ∩ e.target)
    (hout : K₁ \ e.source = K \ e.source) {x : S}
    (hx : x ∉ e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1}) : x ∈ K₁ ↔ x ∈ K := by
  by_cases hxs : x ∈ e.source
  · have hgt : 1 < |(e x).re| + |(e x).im| := by
      by_contra hle
      exact hx ⟨e x, not_lt.1 hle, e.left_inv hxs⟩
    rw [(image_inter_source_eq_iff e).1 hK x hxs, (image_inter_source_eq_iff e).1 hK₁ x hxs]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h hgt.ne'
    · exact fun h => Or.inl ⟨hgt.le, h⟩
  · constructor
    · intro h
      have : x ∈ K \ e.source := hout ▸ ⟨h, hxs⟩
      exact this.1
    · intro h
      have : x ∈ K₁ \ e.source := hout.symm ▸ ⟨h, hxs⟩
      exact this.1

/-- Replacing a crossing by a smoothing preserves compactness: if in a chart `e` whose target
contains the closed square `|re z| + |im z| ≤ 1` the compact set `K` is the cross and the set
`K₁` is a smoothing of the cross, and `K₁` agrees with `K` outside the chart, then `K₁` is
compact. -/
theorem isCompact_of_resolution {K K₁ : Set S} {ε : ℝ} (e : OpenPartialHomeomorph S ℂ)
    (hD : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ e.target)
    (hK : e '' (K ∩ e.source) = {z : ℂ | z.re = 0 ∨ z.im = 0} ∩ e.target)
    (hK₁ : e '' (K₁ ∩ e.source) = {z : ℂ | (1 ≤ |z.re| + |z.im| ∧ (z.re = 0 ∨ z.im = 0)) ∨
      (|z.re| + |z.im| = 1 ∧ 0 ≤ ε * (z.re * z.im))} ∩ e.target)
    (hout : K₁ \ e.source = K \ e.source) (hc : IsCompact K) : IsCompact K₁ := by
  have hK' := (image_inter_source_eq_iff e).1 hK
  have hK₁' := (image_inter_source_eq_iff e).1 hK₁
  have hO : IsOpen (e.symm '' {z : ℂ | |z.re| + |z.im| < 1}) :=
    e.isOpen_image_symm_of_subset_target (isOpen_lt (by fun_prop) continuous_const)
      fun z hz => hD (show |z.re| + |z.im| ≤ 1 from le_of_lt hz)
  have hQ : IsCompact (e.symm '' ({z : ℂ | (1 ≤ |z.re| + |z.im| ∧ (z.re = 0 ∨ z.im = 0)) ∨
      (|z.re| + |z.im| = 1 ∧ 0 ≤ ε * (z.re * z.im))} ∩ {z : ℂ | |z.re| + |z.im| ≤ 1})) :=
    (isCompact_square.inter_left (isClosed_smoothing ε)).image_of_continuousOn
      (e.continuousOn_symm.mono (Set.inter_subset_right.trans hD))
  have heq : K₁ = (K \ e.symm '' {z : ℂ | |z.re| + |z.im| < 1}) ∪
      e.symm '' ({z : ℂ | (1 ≤ |z.re| + |z.im| ∧ (z.re = 0 ∨ z.im = 0)) ∨
        (|z.re| + |z.im| = 1 ∧ 0 ≤ ε * (z.re * z.im))} ∩ {z : ℂ | |z.re| + |z.im| ≤ 1}) := by
    ext x
    constructor
    · intro hx
      by_cases hxs : x ∈ e.source
      · have hz := (hK₁' x hxs).1 hx
        by_cases hle : |(e x).re| + |(e x).im| ≤ 1
        · exact Or.inr ⟨e x, ⟨hz, hle⟩, e.left_inv hxs⟩
        · left
          refine ⟨(hK' x hxs).2 ?_, ?_⟩
          · rcases hz with ⟨-, h⟩ | ⟨h, -⟩
            · exact h
            · exact absurd (le_of_eq h) hle
          · rintro ⟨z, hz1, rfl⟩
            have hz2 : |z.re| + |z.im| ≤ 1 := le_of_lt hz1
            rw [e.right_inv (hD hz2)] at hle
            exact hle hz2
      · left
        have h1 : x ∈ K \ e.source := hout ▸ ⟨hx, hxs⟩
        refine ⟨h1.1, ?_⟩
        rintro ⟨z, hz1, rfl⟩
        have hz2 : |z.re| + |z.im| ≤ 1 := le_of_lt hz1
        exact hxs (e.map_target (hD hz2))
    · rintro (⟨hxK, hxO⟩ | ⟨z, ⟨hz, hzD⟩, rfl⟩)
      · by_cases hxs : x ∈ e.source
        · have hge : 1 ≤ |(e x).re| + |(e x).im| := by
            by_contra hlt
            exact hxO ⟨e x, not_le.1 hlt, e.left_inv hxs⟩
          exact (hK₁' x hxs).2 (Or.inl ⟨hge, (hK' x hxs).1 hxK⟩)
        · have h1 : x ∈ K₁ \ e.source := hout.symm ▸ ⟨hxK, hxs⟩
          exact h1.1
      · have hzt := hD hzD
        refine (hK₁' _ (e.map_target hzt)).2 ?_
        rw [e.right_inv hzt]
        exact hz
  rw [heq]
  exact (hc.diff hO).union hQ

/-- After replacing a crossing by a smoothing the set is locally a line: if in a chart `e` the
set `K₁` is a smoothing of the cross, then at each of its points in the source of `e` the set
`K₁` is the real line in some chart. -/
theorem exists_line_chart_of_resolution {K₁ : Set S} {ε : ℝ} (hε : ε ≠ 0)
    (e : OpenPartialHomeomorph S ℂ)
    (hK₁ : e '' (K₁ ∩ e.source) = {z : ℂ | (1 ≤ |z.re| + |z.im| ∧ (z.re = 0 ∨ z.im = 0)) ∨
      (|z.re| + |z.im| = 1 ∧ 0 ≤ ε * (z.re * z.im))} ∩ e.target)
    {x : S} (hx : x ∈ K₁) (hxs : x ∈ e.source) :
    ∃ e' : OpenPartialHomeomorph S ℂ, x ∈ e'.source ∧ e' x = 0 ∧
      e' '' (K₁ ∩ e'.source) = {z : ℂ | z.im = 0} ∩ e'.target := by
  have hK₁' := (image_inter_source_eq_iff e).1 hK₁
  obtain ⟨V, hV, hxV, φ, hφ, hVφ⟩ := exists_straightening_smoothing hε ((hK₁' x hxs).1 hx)
  obtain ⟨e', h1, h2, h3⟩ := exists_chart_of_forall e hxs hV hxV φ (K := K₁)
    (A := {z : ℂ | z.im = 0}) fun y hy hyV => (hK₁' y hy).trans (hVφ (e y) hyV)
  exact ⟨e', h1, h2.trans hφ, h3⟩

/-- After replacing a crossing by a smoothing the set keeps its charts away from the crossing.
Let `S` be Hausdorff, let in a chart `e` whose target contains the closed square
`|re z| + |im z| ≤ 1` the set `K` be the cross and `K₁` a smoothing of the cross, let `K₁` agree
with `K` outside the chart, and let the marked points in the chart lie outside the closed
square.  Then a point `x` of `K₁` that is outside the chart or marked lies on `K`, and every
chart at `x` that carries `K` onto a set `A` restricts to a chart at `x` that carries `K₁` onto
`A`. -/
theorem mem_and_exists_chart_of_resolution {T : Type*} [TopologicalSpace T] [T2Space S]
    {M K K₁ : Set S} {ε : ℝ} (e : OpenPartialHomeomorph S ℂ)
    (hD : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ e.target)
    (hM : ∀ x ∈ e.source ∩ M, 1 < |(e x).re| + |(e x).im|)
    (hK : e '' (K ∩ e.source) = {z : ℂ | z.re = 0 ∨ z.im = 0} ∩ e.target)
    (hK₁ : e '' (K₁ ∩ e.source) = {z : ℂ | (1 ≤ |z.re| + |z.im| ∧ (z.re = 0 ∨ z.im = 0)) ∨
      (|z.re| + |z.im| = 1 ∧ 0 ≤ ε * (z.re * z.im))} ∩ e.target)
    (hout : K₁ \ e.source = K \ e.source) {x : S} (hx : x ∈ K₁) (hxM : x ∉ e.source ∨ x ∈ M) :
    x ∈ K ∧ ∀ (e' : OpenPartialHomeomorph S T) (A : Set T), x ∈ e'.source →
      e' '' (K ∩ e'.source) = A ∩ e'.target →
      ∃ e'' : OpenPartialHomeomorph S T, x ∈ e''.source ∧ e'' x = e' x ∧
        e'' '' (K₁ ∩ e''.source) = A ∩ e''.target := by
  have hclosed : IsClosed (e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1}) :=
    (isCompact_square.image_of_continuousOn (e.continuousOn_symm.mono hD)).isClosed
  have hxD : x ∉ e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} := by
    rintro ⟨z, hz, rfl⟩
    have hzs : e.symm z ∈ e.source := e.map_target (hD hz)
    rcases hxM with h | h
    · exact h hzs
    · have := hM _ ⟨hzs, h⟩
      rw [e.right_inv (hD hz)] at this
      exact absurd hz (not_le.2 this)
  refine ⟨(mem_resolution_iff_of_notMem e hK hK₁ hout hxD).1 hx, fun e' A hxe' hA => ?_⟩
  refine ⟨e'.restrOpen _ hclosed.isOpen_compl, ⟨hxe', hxD⟩, rfl, ?_⟩
  rw [image_inter_source_eq_iff]
  rintro y ⟨hy, hyD⟩
  exact (mem_resolution_iff_of_notMem e hK hK₁ hout hyD).trans
    ((image_inter_source_eq_iff e').1 hA y hy)

end resolution

/-! ### Resolutions of curve diagrams -/

section diagram

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M K K₁ K₂ : Set S} {p : S}

/-- On a Hausdorff space, the first resolution of a curve diagram at one of its crossings is a
curve diagram. -/
theorem IsResolution.isCurveDiagram_left (h : IsResolution M K p K₁ K₂)
    (hK : IsCurveDiagram M K) : IsCurveDiagram M K₁ := by
  obtain ⟨e, -, -, hD, hM, hKe, hK₁e, -, hout, -⟩ := h
  refine ⟨isCompact_of_resolution e hD hKe hK₁e hout hK.isCompact, fun x hx hxM => ?_,
    fun x hx hxM => ?_, hK.finite_marked.subset fun x hx => ⟨(mem_and_exists_chart_of_resolution
      (T := ℂ) e hD hM hKe hK₁e hout hx.1 (Or.inr hx.2)).1, hx.2⟩⟩
  · by_cases hxs : x ∈ e.source
    · exact Or.inl (exists_line_chart_of_resolution one_ne_zero e hK₁e hx hxs)
    · obtain ⟨hxK, htr⟩ := mem_and_exists_chart_of_resolution (T := ℂ) e hD hM hKe hK₁e hout hx
        (Or.inl hxs)
      rcases hK.unmarked x hxK hxM with ⟨e', h1, h2, h3⟩ | ⟨e', h1, h2, h3⟩
      · obtain ⟨e'', g1, g2, g3⟩ := htr e' _ h1 h3
        exact Or.inl ⟨e'', g1, g2.trans h2, g3⟩
      · obtain ⟨e'', g1, g2, g3⟩ := htr e' _ h1 h3
        exact Or.inr ⟨e'', g1, g2.trans h2, g3⟩
  · obtain ⟨hxK, htr⟩ := mem_and_exists_chart_of_resolution (T := ℂ) e hD hM hKe hK₁e hout hx
      (Or.inr hxM)
    obtain ⟨-, htr'⟩ := mem_and_exists_chart_of_resolution (T := halfPlane) e hD hM hKe hK₁e
      hout hx (Or.inr hxM)
    obtain ⟨dirs, hne, hnorm, ⟨e', h1, h2, h3⟩ | ⟨hpos, e', h1, h2, h3⟩⟩ := hK.marked x hxK hxM
    · obtain ⟨e'', g1, g2, g3⟩ := htr e' _ h1 h3
      exact ⟨dirs, hne, hnorm, Or.inl ⟨e'', g1, g2.trans h2, g3⟩⟩
    · obtain ⟨e'', g1, g2, g3⟩ := htr' e' _ h1 h3
      exact ⟨dirs, hne, hnorm, Or.inr ⟨hpos, e'', g1, by rw [g2]; exact h2, g3⟩⟩

/-- On a Hausdorff space, the second resolution of a curve diagram at one of its crossings is a
curve diagram. -/
theorem IsResolution.isCurveDiagram_right (h : IsResolution M K p K₁ K₂)
    (hK : IsCurveDiagram M K) : IsCurveDiagram M K₂ := by
  obtain ⟨e, -, -, hD, hM, hKe, -, hK₂e, -, hout⟩ := h
  refine ⟨isCompact_of_resolution e hD hKe hK₂e hout hK.isCompact, fun x hx hxM => ?_,
    fun x hx hxM => ?_, hK.finite_marked.subset fun x hx => ⟨(mem_and_exists_chart_of_resolution
      (T := ℂ) e hD hM hKe hK₂e hout hx.1 (Or.inr hx.2)).1, hx.2⟩⟩
  · by_cases hxs : x ∈ e.source
    · exact Or.inl (exists_line_chart_of_resolution (neg_ne_zero.2 one_ne_zero) e hK₂e hx hxs)
    · obtain ⟨hxK, htr⟩ := mem_and_exists_chart_of_resolution (T := ℂ) e hD hM hKe hK₂e hout hx
        (Or.inl hxs)
      rcases hK.unmarked x hxK hxM with ⟨e', h1, h2, h3⟩ | ⟨e', h1, h2, h3⟩
      · obtain ⟨e'', g1, g2, g3⟩ := htr e' _ h1 h3
        exact Or.inl ⟨e'', g1, g2.trans h2, g3⟩
      · obtain ⟨e'', g1, g2, g3⟩ := htr e' _ h1 h3
        exact Or.inr ⟨e'', g1, g2.trans h2, g3⟩
  · obtain ⟨hxK, htr⟩ := mem_and_exists_chart_of_resolution (T := ℂ) e hD hM hKe hK₂e hout hx
      (Or.inr hxM)
    obtain ⟨-, htr'⟩ := mem_and_exists_chart_of_resolution (T := halfPlane) e hD hM hKe hK₂e
      hout hx (Or.inr hxM)
    obtain ⟨dirs, hne, hnorm, ⟨e', h1, h2, h3⟩ | ⟨hpos, e', h1, h2, h3⟩⟩ := hK.marked x hxK hxM
    · obtain ⟨e'', g1, g2, g3⟩ := htr e' _ h1 h3
      exact ⟨dirs, hne, hnorm, Or.inl ⟨e'', g1, g2.trans h2, g3⟩⟩
    · obtain ⟨e'', g1, g2, g3⟩ := htr' e' _ h1 h3
      exact ⟨dirs, hne, hnorm, Or.inr ⟨hpos, e'', g1, by rw [g2]; exact h2, g3⟩⟩

end diagram

/-! ### Immersed loops and arcs -/

section immersion

open Filter Set

/-- A curve with nonzero velocity at the parameter `0` extends to a parametrisation of the plane
near `0`. -/
private theorem exists_parametrisation_of_ne_zero {α : ℝ → ℂ} {a : ℂ} (p : ℂ)
    (hα : HasStrictDerivAt α a 0) (ha : a ≠ 0) :
    ∃ e₀ : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ e₀.source ∧
      ∀ z : ℂ, e₀ z = α z.re + (p + z.im • (I * a)) - p := by
  have hβ : HasStrictDerivAt (fun t : ℝ => p + t • (I * a)) (I * a) 0 := by
    have h := ((hasStrictDerivAt_id (0 : ℝ)).smul_const (I * a)).const_add p
    rw [one_smul] at h
    exact h
  have hab : (a * (starRingEnd ℂ) (I * a)).im ≠ 0 := by
    have h : (a * (starRingEnd ℂ) (I * a)).im = -Complex.normSq a := by
      rw [Complex.normSq_apply]
      simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_re,
        Complex.I_im]
      ring
    rw [h, neg_ne_zero]
    exact (Complex.normSq_pos.2 ha).ne'
  exact exists_parametrisation_of_transverse p hα hβ hab

/-- If a parametrisation `e₀` of the plane near `p` carries the points of `A` near `0` into `K`,
and every point of `K` near `p` comes from a point of `A` as near to `0` as we wish, then near `p`
the set `K` looks like `A`. -/
private theorem planarAt_of_localParametrisation {K A : Set ℂ} {p : ℂ}
    (e₀ : OpenPartialHomeomorph ℂ ℂ) (h0 : (0 : ℂ) ∈ e₀.source) (hp : e₀ 0 = p)
    (hA : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ A → e₀ z ∈ K)
    (hK : ∀ V ∈ 𝓝 (0 : ℂ), ∀ᶠ x in 𝓝 p, x ∈ K → ∃ z ∈ A ∩ V, e₀ z = x) :
    PlanarAt K p A := by
  subst hp
  have ht : e₀ 0 ∈ e₀.target := e₀.map_source h0
  have hsymm : Tendsto e₀.symm (𝓝 (e₀ 0)) (𝓝 0) := by
    have h : Tendsto e₀.symm (𝓝 (e₀ 0)) (𝓝 (e₀.symm (e₀ 0))) := e₀.continuousAt_symm ht
    rwa [e₀.left_inv h0] at h
  have h1 : ∀ᶠ x in 𝓝 (e₀ 0), e₀.symm x ∈ A → x ∈ K := by
    filter_upwards [hsymm.eventually hA, e₀.open_target.mem_nhds ht] with x hx hxt hxA
    have h2 := hx hxA
    rwa [e₀.right_inv hxt] at h2
  have h2 : ∀ᶠ x in 𝓝 (e₀ 0), x ∈ K → e₀.symm x ∈ A := by
    filter_upwards [hK _ (e₀.open_source.mem_nhds h0)] with x hx hxK
    obtain ⟨z, ⟨hzA, hzs⟩, rfl⟩ := hx hxK
    rwa [e₀.left_inv hzs]
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1 (h1.and h2)
  refine ⟨e₀.symm.restrOpen W hWo, ⟨ht, hpW⟩, e₀.left_inv h0, ?_⟩
  rw [image_inter_source_eq_iff]
  rintro x ⟨-, hxW⟩
  exact ⟨(hW x hxW).2, (hW x hxW).1⟩

/-- Two transverse strands that end at `p` make a star with two rays: let `α`, `β` be curves in
the plane through `p` at the parameter `0`, with independent velocities there, which at small
nonnegative parameters stay in `K`.  If every point of `K` near `p` lies on one of the two
curves, at a nonnegative parameter as small as we wish, then near `p` the set `K` looks like the
union of the rays from `0` through `1` and through `i`. -/
theorem planarAt_star_of_transverse {K : Set ℂ} {α β : ℝ → ℂ} {a b p : ℂ}
    (hα : HasStrictDerivAt α a 0) (hβ : HasStrictDerivAt β b 0) (hα0 : α 0 = p) (hβ0 : β 0 = p)
    (hab : (a * (starRingEnd ℂ) b).im ≠ 0)
    (hαK : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → α t ∈ K) (hβK : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → β t ∈ K)
    (hK : ∀ δ > 0, ∀ᶠ x in 𝓝 p, x ∈ K → ∃ t : ℝ, 0 ≤ t ∧ t < δ ∧ (α t = x ∨ β t = x)) :
    PlanarAt K p (star {1, I}) := by
  obtain ⟨e₀, h0, he₀⟩ := exists_parametrisation_of_transverse p hα hβ hab
  refine planarAt_of_localParametrisation e₀ h0 (by simp [he₀, hα0, hβ0]) ?_ ?_
  · have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), 0 ≤ z.re → α z.re ∈ K :=
      (Complex.continuous_re.tendsto 0).eventually hαK
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), 0 ≤ z.im → β z.im ∈ K :=
      (Complex.continuous_im.tendsto 0).eventually hβK
    filter_upwards [h1, h2] with z hz1 hz2 hz
    obtain ⟨u, hu, t, ht, rfl⟩ := hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · have hre : ((t : ℂ) * 1).re = t := by simp
      have him : ((t : ℂ) * 1).im = 0 := by simp
      rw [hre] at hz1
      rw [he₀, hre, him, hβ0, add_sub_cancel_right]
      exact hz1 ht
    · have hre : ((t : ℂ) * I).re = 0 := by simp
      have him : ((t : ℂ) * I).im = t := by simp
      rw [him] at hz2
      rw [he₀, hre, him, hα0, add_sub_cancel_left]
      exact hz2 ht
  · intro V hV
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
    filter_upwards [hK δ hδ] with x hx hxK
    obtain ⟨t, ht0, ht, h | h⟩ := hx hxK
    · refine ⟨(t : ℂ) * 1, ⟨⟨1, by simp, t, ht0, rfl⟩, hδV ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
        exact ht
      · rw [he₀, mul_one, Complex.ofReal_re, Complex.ofReal_im, hβ0, add_sub_cancel_right]
        exact h
    · refine ⟨(t : ℂ) * I, ⟨⟨I, by simp, t, ht0, rfl⟩, hδV ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg ht0]
        exact ht
      · rw [he₀]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
          Complex.I_im, mul_one, sub_self, Complex.mul_im, add_zero]
        rw [hα0, add_sub_cancel_left]
        exact h

/-- A strand that ends at `p` with nonzero velocity makes a star with one ray: let `α` be a
curve in the plane through `p` at the parameter `0`, with nonzero velocity there, which at small
nonnegative parameters stays in `K`.  If every point of `K` near `p` lies on the curve, at a
nonnegative parameter as small as we wish, then near `p` the set `K` looks like the ray from
`0` through `1`. -/
theorem planarAt_star_of_hasStrictDerivAt {K : Set ℂ} {α : ℝ → ℂ} {a p : ℂ}
    (hα : HasStrictDerivAt α a 0) (hα0 : α 0 = p) (ha : a ≠ 0)
    (hαK : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → α t ∈ K)
    (hK : ∀ δ > 0, ∀ᶠ x in 𝓝 p, x ∈ K → ∃ t : ℝ, 0 ≤ t ∧ t < δ ∧ α t = x) :
    PlanarAt K p (star {1}) := by
  obtain ⟨e₀, h0, he₀⟩ := exists_parametrisation_of_ne_zero p hα ha
  refine planarAt_of_localParametrisation e₀ h0 (by simp [he₀, hα0]) ?_ ?_
  · have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), 0 ≤ z.re → α z.re ∈ K :=
      (Complex.continuous_re.tendsto 0).eventually hαK
    filter_upwards [h1] with z hz1 hz
    obtain ⟨u, hu, t, ht, rfl⟩ := hz
    rw [Finset.mem_singleton] at hu
    subst hu
    have hre : ((t : ℂ) * 1).re = t := by simp
    have him : ((t : ℂ) * 1).im = 0 := by simp
    rw [hre] at hz1
    rw [he₀, hre, him, zero_smul, add_zero, add_sub_cancel_right]
    exact hz1 ht
  · intro V hV
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
    filter_upwards [hK δ hδ] with x hx hxK
    obtain ⟨t, ht0, ht, h⟩ := hx hxK
    refine ⟨(t : ℂ) * 1, ⟨⟨1, by simp, t, ht0, rfl⟩, hδV ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact ht
    · rw [he₀, mul_one, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero,
        add_sub_cancel_right]
      exact h

/-- A closed curve returns to a point only near its parameters: let `γ` be a continuous curve
of period `1` and let every parameter of the point `p` differ by an integer from a member of the
finite set `T`.  Then every point of the curve near `p` has a parameter within `δ` of a member
of `T`. -/
theorem eventually_exists_near_of_periodic {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hper : Function.Periodic γ 1) {p : ℂ} (T : Finset ℝ)
    (hT : ∀ s, γ s = p → ∃ τ ∈ T, ∃ n : ℤ, s - τ = n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 p, x ∈ Set.range γ → ∃ τ ∈ T, ∃ t : ℝ, |t| < δ ∧ γ (τ + t) = x := by
  have hclosed : IsClosed {s : ℝ | ∀ τ ∈ T, ∀ n : ℤ, δ ≤ |s - τ - n|} := by
    have h : {s : ℝ | ∀ τ ∈ T, ∀ n : ℤ, δ ≤ |s - τ - n|} =
        ⋂ τ ∈ T, ⋂ n : ℤ, {s : ℝ | δ ≤ |s - τ - n|} := by
      ext s
      simp only [mem_ofPred_eq, mem_iInter]
    rw [h]
    exact isClosed_biInter fun τ _ => isClosed_iInter fun n =>
      isClosed_le continuous_const (by fun_prop)
  have hcomp : IsCompact (γ '' (Icc 0 1 ∩ {s : ℝ | ∀ τ ∈ T, ∀ n : ℤ, δ ≤ |s - τ - n|})) :=
    (isCompact_Icc.inter_right hclosed).image hγ
  have hp : p ∉ γ '' (Icc 0 1 ∩ {s : ℝ | ∀ τ ∈ T, ∀ n : ℤ, δ ≤ |s - τ - n|}) := by
    rintro ⟨s, ⟨_, hs⟩, hsp⟩
    obtain ⟨τ, hτ, n, hn⟩ := hT s hsp
    have := hs τ hτ n
    rw [hn, sub_self, abs_zero] at this
    exact absurd hδ (not_lt.2 this)
  filter_upwards [hcomp.isClosed.isOpen_compl.mem_nhds hp] with x hx hxγ
  obtain ⟨s, hs, rfl⟩ : x ∈ γ '' Icc 0 (0 + 1) := by
    rw [Function.Periodic.image_Icc hper one_pos 0]
    exact hxγ
  rw [zero_add] at hs
  by_contra hcon
  refine hx ⟨s, ⟨hs, fun τ hτ n => ?_⟩, rfl⟩
  by_contra hlt
  refine hcon ⟨τ, hτ, s - τ - n, not_le.1 hlt, ?_⟩
  have h := hper.sub_int_mul_eq (x := s) n
  rw [mul_one] at h
  rw [← h]
  congr 1
  ring

/-- A reparametrisation by a translation: a `C¹` curve `γ` has at the parameter `0` of
`t ↦ γ (τ + t)` the strict derivative `deriv γ τ`. -/
theorem hasStrictDerivAt_comp_const_add {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (τ : ℝ) :
    HasStrictDerivAt (fun t : ℝ => γ (τ + t)) (deriv γ τ) 0 := by
  have h1 : HasStrictDerivAt γ (deriv γ τ) (τ + 0) := by
    rw [add_zero]
    exact hγ.hasStrictDerivAt one_ne_zero
  have h2 : HasStrictDerivAt (fun t : ℝ => τ + t) 1 0 := (hasStrictDerivAt_id 0).const_add τ
  have h3 := h1.scomp 0 h2
  rw [one_smul] at h3
  exact h3

/-- A double point of a closed curve is a crossing of its image: let `γ` be a `C¹` curve in the
plane of period `1` which passes through the same point at the parameters `t₀` and `t₁`, which
do not differ by an integer, with independent velocities, and at no other parameter up to
integers.  Then near that point the image of `γ` looks like the cross. -/
theorem planarAt_cross_range_of_periodic {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ 1) {t₀ t₁ : ℝ} (h1 : γ t₁ = γ t₀)
    (htrans : (deriv γ t₀ * (starRingEnd ℂ) (deriv γ t₁)).im ≠ 0)
    (h : ∀ s, γ s = γ t₀ → (∃ n : ℤ, s - t₀ = n) ∨ ∃ n : ℤ, s - t₁ = n) :
    PlanarAt (Set.range γ) (γ t₀) cross := by
  refine planarAt_cross_of_transverse (hasStrictDerivAt_comp_const_add hγ t₀)
    (hasStrictDerivAt_comp_const_add hγ t₁) (by rw [add_zero]) (by rw [add_zero, h1])
    htrans (Eventually.of_forall fun t => mem_range_self _)
    (Eventually.of_forall fun t => mem_range_self _) fun δ hδ => ?_
  have hT : ∀ s, γ s = γ t₀ → ∃ τ ∈ ({t₀, t₁} : Finset ℝ), ∃ n : ℤ, s - τ = n := by
    intro s hs
    rcases h s hs with h | h
    · exact ⟨t₀, by simp, h⟩
    · exact ⟨t₁, by simp, h⟩
  filter_upwards [eventually_exists_near_of_periodic hγ.continuous hper _ hT hδ] with x hx hxK
  obtain ⟨τ, hτ, t, ht, hxt⟩ := hx hxK
  rw [Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl
  · exact ⟨t, ht, Or.inl hxt⟩
  · exact ⟨t, ht, Or.inr hxt⟩

/-- A simple point of a closed curve is a regular point of its image: let `γ` be a `C¹` curve in
the plane of period `1` which has nonzero velocity at the parameter `t₀` and passes through
`γ t₀` at no other parameter up to integers.  Then near that point the image of `γ` looks like
the real axis. -/
theorem planarAt_line_range_of_periodic {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ 1) {t₀ : ℝ} (himm : deriv γ t₀ ≠ 0)
    (h : ∀ s, γ s = γ t₀ → ∃ n : ℤ, s - t₀ = n) :
    PlanarAt (Set.range γ) (γ t₀) {z | z.im = 0} := by
  refine planarAt_line_of_hasStrictDerivAt (hasStrictDerivAt_comp_const_add hγ t₀)
    (by rw [add_zero]) himm (Eventually.of_forall fun t => mem_range_self _) fun δ hδ => ?_
  have hT : ∀ s, γ s = γ t₀ → ∃ τ ∈ ({t₀} : Finset ℝ), ∃ n : ℤ, s - τ = n :=
    fun s hs => ⟨t₀, by simp, h s hs⟩
  filter_upwards [eventually_exists_near_of_periodic hγ.continuous hper _ hT hδ] with x hx hxK
  obtain ⟨τ, hτ, t, ht, hxt⟩ := hx hxK
  rw [Finset.mem_singleton] at hτ
  subst hτ
  exact ⟨t, ht, hxt⟩

/-- The image of an immersed loop in the plane which avoids the marked points and whose only
multiple points are transverse double points is a curve diagram: `γ` is a `C¹` map of period `1`
with nowhere vanishing derivative, two parameters with the same image that do not differ by an
integer have independent velocities, and of three parameters with the same image two differ by
an integer. -/
theorem isCurveDiagram_range_of_periodic {γ : ℝ → ℂ} {M : Set ℂ} (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ 1) (hM : ∀ t, γ t ∉ M) (himm : ∀ t, deriv γ t ≠ 0)
    (htrans : ∀ s t, γ s = γ t → (∀ n : ℤ, s - t ≠ n) →
      (deriv γ s * (starRingEnd ℂ) (deriv γ t)).im ≠ 0)
    (hdouble : ∀ r s t, γ r = γ s → γ s = γ t →
      (∃ n : ℤ, r - s = n) ∨ (∃ n : ℤ, s - t = n) ∨ ∃ n : ℤ, r - t = n) :
    IsCurveDiagram M (Set.range γ) := by
  refine ⟨?_, ?_, ?_, Set.finite_empty.subset ?_⟩
  rotate_left 2
  · rintro _ ⟨t, rfl⟩ ht
    exact absurd ht (hM t)
  · rintro _ ⟨⟨t, rfl⟩, ht⟩
    exact absurd ht (hM t)
  · rw [← Function.Periodic.image_Icc hper one_pos 0]
    exact isCompact_Icc.image hγ.continuous
  · rintro _ ⟨t₀, rfl⟩ -
    by_cases h : ∃ t₁, γ t₁ = γ t₀ ∧ ∀ n : ℤ, t₀ - t₁ ≠ n
    · obtain ⟨t₁, h1, hn⟩ := h
      refine Or.inr (planarAt_cross_range_of_periodic hγ hper h1 (htrans t₀ t₁ h1.symm hn)
        fun s hs => ?_)
      rcases hdouble s t₀ t₁ hs h1.symm with h | ⟨n, h⟩ | h
      · exact Or.inl h
      · exact absurd h (hn n)
      · exact Or.inr h
    · refine Or.inl (planarAt_line_range_of_periodic hγ hper (himm t₀) fun s hs => ?_)
      by_contra hcon
      refine h ⟨s, hs, fun n hn => hcon ⟨-n, ?_⟩⟩
      rw [Int.cast_neg, ← hn]
      ring

/-- An arc returns to a point only near its parameters: let `γ` be a continuous curve and let
the finite set `T` contain every parameter in `[a, b]` of the point `p`.  Then every point of
`γ '' [a, b]` near `p` has a parameter in `[a, b]` within `δ` of a member of `T`. -/
theorem eventually_exists_near_of_Icc {γ : ℝ → ℂ} (hγ : Continuous γ) {a b : ℝ} {p : ℂ}
    (T : Finset ℝ) (hT : ∀ s ∈ Icc a b, γ s = p → s ∈ T) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 p, x ∈ γ '' Icc a b →
      ∃ τ ∈ T, ∃ t : ℝ, |t| < δ ∧ τ + t ∈ Icc a b ∧ γ (τ + t) = x := by
  have hclosed : IsClosed {s : ℝ | ∀ τ ∈ T, δ ≤ |s - τ|} := by
    have h : {s : ℝ | ∀ τ ∈ T, δ ≤ |s - τ|} = ⋂ τ ∈ T, {s : ℝ | δ ≤ |s - τ|} := by
      ext s
      simp only [mem_ofPred_eq, mem_iInter]
    rw [h]
    exact isClosed_biInter fun τ _ => isClosed_le continuous_const (by fun_prop)
  have hcomp : IsCompact (γ '' (Icc a b ∩ {s : ℝ | ∀ τ ∈ T, δ ≤ |s - τ|})) :=
    (isCompact_Icc.inter_right hclosed).image hγ
  have hp : p ∉ γ '' (Icc a b ∩ {s : ℝ | ∀ τ ∈ T, δ ≤ |s - τ|}) := by
    rintro ⟨s, ⟨hs, hs'⟩, hsp⟩
    have := hs' s (hT s hs hsp)
    rw [sub_self, abs_zero] at this
    exact absurd hδ (not_lt.2 this)
  filter_upwards [hcomp.isClosed.isOpen_compl.mem_nhds hp] with x hx hxγ
  obtain ⟨s, hs, rfl⟩ := hxγ
  by_contra hcon
  refine hx ⟨s, ⟨hs, fun τ hτ => ?_⟩, rfl⟩
  by_contra hlt
  exact hcon ⟨τ, hτ, s - τ, not_le.1 hlt, by rwa [add_sub_cancel], by rw [add_sub_cancel]⟩

/-- A reparametrisation by a reflection: a `C¹` curve `γ` has at the parameter `0` of
`t ↦ γ (τ - t)` the strict derivative `-deriv γ τ`. -/
theorem hasStrictDerivAt_comp_const_sub {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (τ : ℝ) :
    HasStrictDerivAt (fun t : ℝ => γ (τ - t)) (-deriv γ τ) 0 := by
  have h1 : HasStrictDerivAt γ (deriv γ τ) (τ - 0) := by
    rw [sub_zero]
    exact hγ.hasStrictDerivAt one_ne_zero
  have h2 : HasStrictDerivAt (fun t : ℝ => τ - t) (-1) 0 := (hasStrictDerivAt_id 0).const_sub τ
  have h3 := h1.scomp 0 h2
  rw [neg_smul, one_smul] at h3
  exact h3

/-- Near a parameter in the interior of `[a, b]` a curve stays in the image of `[a, b]`. -/
theorem eventually_add_mem_image_Icc (γ : ℝ → ℂ) {a b τ : ℝ} (hτ : τ ∈ Ioo a b) :
    ∀ᶠ t in 𝓝 (0 : ℝ), γ (τ + t) ∈ γ '' Icc a b := by
  have h1 : Tendsto (fun t : ℝ => τ + t) (𝓝 0) (𝓝 τ) := by
    have h : Continuous fun t : ℝ => τ + t := by fun_prop
    simpa using h.tendsto 0
  filter_upwards [h1.eventually (Icc_mem_nhds hτ.1 hτ.2)] with t ht
  exact mem_image_of_mem γ ht

/-- A double point in the interior of an arc is a crossing of its image: let the `C¹` curve `γ`
pass through the same point at the parameters `t₀ ≠ t₁` in the open interval `(a, b)`, with
independent velocities, and at no other parameter in `[a, b]`.  Then near that point the image
of `[a, b]` looks like the cross. -/
theorem planarAt_cross_image_Icc {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) {a b t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (ht₁ : t₁ ∈ Ioo a b) (h1 : γ t₁ = γ t₀)
    (htrans : (deriv γ t₀ * (starRingEnd ℂ) (deriv γ t₁)).im ≠ 0)
    (h : ∀ s ∈ Icc a b, γ s = γ t₀ → s = t₀ ∨ s = t₁) :
    PlanarAt (γ '' Icc a b) (γ t₀) cross := by
  refine planarAt_cross_of_transverse (hasStrictDerivAt_comp_const_add hγ t₀)
    (hasStrictDerivAt_comp_const_add hγ t₁) (by rw [add_zero]) (by rw [add_zero, h1])
    htrans (eventually_add_mem_image_Icc γ ht₀) (eventually_add_mem_image_Icc γ ht₁)
    fun δ hδ => ?_
  have hT : ∀ s ∈ Icc a b, γ s = γ t₀ → s ∈ ({t₀, t₁} : Finset ℝ) := by
    intro s hs hsp
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact h s hs hsp
  filter_upwards [eventually_exists_near_of_Icc hγ.continuous _ hT hδ] with x hx hxK
  obtain ⟨τ, hτ, t, ht, -, hxt⟩ := hx hxK
  rw [Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl
  · exact ⟨t, ht, Or.inl hxt⟩
  · exact ⟨t, ht, Or.inr hxt⟩

/-- A simple point in the interior of an arc is a regular point of its image: let the `C¹`
curve `γ` have nonzero velocity at the parameter `t₀` in the open interval `(a, b)` and pass
through `γ t₀` at no other parameter in `[a, b]`.  Then near that point the image of `[a, b]`
looks like the real axis. -/
theorem planarAt_line_image_Icc {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (himm : deriv γ t₀ ≠ 0) (h : ∀ s ∈ Icc a b, γ s = γ t₀ → s = t₀) :
    PlanarAt (γ '' Icc a b) (γ t₀) {z | z.im = 0} := by
  refine planarAt_line_of_hasStrictDerivAt (hasStrictDerivAt_comp_const_add hγ t₀)
    (by rw [add_zero]) himm (eventually_add_mem_image_Icc γ ht₀) fun δ hδ => ?_
  have hT : ∀ s ∈ Icc a b, γ s = γ t₀ → s ∈ ({t₀} : Finset ℝ) := fun s hs hsp =>
    Finset.mem_singleton.2 (h s hs hsp)
  filter_upwards [eventually_exists_near_of_Icc hγ.continuous _ hT hδ] with x hx hxK
  obtain ⟨τ, hτ, t, ht, -, hxt⟩ := hx hxK
  rw [Finset.mem_singleton] at hτ
  subst hτ
  exact ⟨t, ht, hxt⟩

/-- The initial point of an arc is the end of one strand of its image: let the `C¹` curve `γ`
have nonzero velocity at `a` and pass through `γ a` at no other parameter in `[a, b]`.  Then
near that point the image of `[a, b]` looks like a ray. -/
theorem planarAt_star_image_Icc_left {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) {a b : ℝ} (hab : a < b)
    (himm : deriv γ a ≠ 0) (h : ∀ s ∈ Icc a b, γ s = γ a → s = a) :
    PlanarAt (γ '' Icc a b) (γ a) (star {1}) := by
  refine planarAt_star_of_hasStrictDerivAt (hasStrictDerivAt_comp_const_add hγ a)
    (by rw [add_zero]) himm ?_ fun δ hδ => ?_
  · filter_upwards [Iio_mem_nhds (sub_pos.2 hab)] with t ht ht0
    exact mem_image_of_mem γ ⟨by linarith, by linarith [mem_Iio.1 ht]⟩
  · have hT : ∀ s ∈ Icc a b, γ s = γ a → s ∈ ({a} : Finset ℝ) := fun s hs hsp =>
      Finset.mem_singleton.2 (h s hs hsp)
    filter_upwards [eventually_exists_near_of_Icc hγ.continuous _ hT hδ] with x hx hxK
    obtain ⟨τ, hτ, t, ht, hmem, hxt⟩ := hx hxK
    rw [Finset.mem_singleton] at hτ
    subst hτ
    exact ⟨t, by linarith [hmem.1], (abs_lt.1 ht).2, hxt⟩

/-- The final point of an arc is the end of one strand of its image: let the `C¹` curve `γ`
have nonzero velocity at `b` and pass through `γ b` at no other parameter in `[a, b]`.  Then
near that point the image of `[a, b]` looks like a ray. -/
theorem planarAt_star_image_Icc_right {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) {a b : ℝ} (hab : a < b)
    (himm : deriv γ b ≠ 0) (h : ∀ s ∈ Icc a b, γ s = γ b → s = b) :
    PlanarAt (γ '' Icc a b) (γ b) (star {1}) := by
  refine planarAt_star_of_hasStrictDerivAt (hasStrictDerivAt_comp_const_sub hγ b)
    (by rw [sub_zero]) (neg_ne_zero.2 himm) ?_ fun δ hδ => ?_
  · filter_upwards [Iio_mem_nhds (sub_pos.2 hab)] with t ht ht0
    exact mem_image_of_mem γ ⟨by linarith [mem_Iio.1 ht], by linarith⟩
  · have hT : ∀ s ∈ Icc a b, γ s = γ b → s ∈ ({b} : Finset ℝ) := fun s hs hsp =>
      Finset.mem_singleton.2 (h s hs hsp)
    filter_upwards [eventually_exists_near_of_Icc hγ.continuous _ hT hδ] with x hx hxK
    obtain ⟨τ, hτ, t, ht, hmem, hxt⟩ := hx hxK
    rw [Finset.mem_singleton] at hτ
    subst hτ
    refine ⟨-t, by linarith [hmem.2], by linarith [(abs_lt.1 ht).1], ?_⟩
    rw [sub_neg_eq_add]
    exact hxt

/-- An arc whose two end points coincide, with independent velocities, ends there with two
strands: let the `C¹` curve `γ` pass through `γ a` at the parameters `a` and `b` and at no
other parameter in `[a, b]`.  Then near that point the image of `[a, b]` looks like two rays. -/
theorem planarAt_star_image_Icc_both {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) {a b : ℝ} (hab : a < b)
    (h1 : γ b = γ a) (htrans : (deriv γ a * (starRingEnd ℂ) (deriv γ b)).im ≠ 0)
    (h : ∀ s ∈ Icc a b, γ s = γ a → s = a ∨ s = b) :
    PlanarAt (γ '' Icc a b) (γ a) (star {1, I}) := by
  have htrans' : (deriv γ a * (starRingEnd ℂ) (-deriv γ b)).im ≠ 0 := by
    rw [map_neg, mul_neg, Complex.neg_im, neg_ne_zero]
    exact htrans
  refine planarAt_star_of_transverse (hasStrictDerivAt_comp_const_add hγ a)
    (hasStrictDerivAt_comp_const_sub hγ b) (by rw [add_zero]) (by rw [sub_zero, h1]) htrans'
    ?_ ?_ fun δ hδ => ?_
  · filter_upwards [Iio_mem_nhds (sub_pos.2 hab)] with t ht ht0
    exact mem_image_of_mem γ ⟨by linarith, by linarith [mem_Iio.1 ht]⟩
  · filter_upwards [Iio_mem_nhds (sub_pos.2 hab)] with t ht ht0
    exact mem_image_of_mem γ ⟨by linarith [mem_Iio.1 ht], by linarith⟩
  · have hT : ∀ s ∈ Icc a b, γ s = γ a → s ∈ ({a, b} : Finset ℝ) := by
      intro s hs hsp
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact h s hs hsp
    filter_upwards [eventually_exists_near_of_Icc hγ.continuous _ hT hδ] with x hx hxK
    obtain ⟨τ, hτ, t, ht, hmem, hxt⟩ := hx hxK
    rw [Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases hτ with rfl | rfl
    · exact ⟨t, by linarith [hmem.1], (abs_lt.1 ht).2, Or.inl hxt⟩
    · refine ⟨-t, by linarith [hmem.2], by linarith [(abs_lt.1 ht).1], Or.inr ?_⟩
      rw [sub_neg_eq_add]
      exact hxt

/-- The image of an immersed arc in the plane which ends at marked points, avoids the marked
points otherwise, and whose only multiple points are transverse double points is a curve
diagram: `γ` is a `C¹` map with nonvanishing derivative on `[a, b]`, two different parameters
in `[a, b]` with the same image have independent velocities, and no three have the same
image. -/
theorem isCurveDiagram_image_Icc {γ : ℝ → ℂ} {M : Set ℂ} {a b : ℝ} (hab : a < b)
    (hγ : ContDiff ℝ 1 γ) (ha : γ a ∈ M) (hb : γ b ∈ M) (hM : ∀ t ∈ Ioo a b, γ t ∉ M)
    (himm : ∀ t ∈ Icc a b, deriv γ t ≠ 0)
    (htrans : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, γ s = γ t → s ≠ t →
      (deriv γ s * (starRingEnd ℂ) (deriv γ t)).im ≠ 0)
    (hdouble : ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, γ r = γ s → γ s = γ t →
      r = s ∨ s = t ∨ r = t) :
    IsCurveDiagram M (γ '' Icc a b) := by
  have hends : ∀ s ∈ Icc a b, γ s ∈ M → s = a ∨ s = b := by
    intro s hs hsM
    by_contra hcon
    rw [not_or] at hcon
    exact hM s ⟨lt_of_le_of_ne hs.1 (Ne.symm hcon.1), lt_of_le_of_ne hs.2 hcon.2⟩ hsM
  have hint : ∀ s ∈ Icc a b, γ s ∉ M → s ∈ Ioo a b := by
    intro s hs hsM
    refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
    · rintro rfl
      exact hsM ha
    · rintro rfl
      exact hsM hb
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  refine ⟨isCompact_Icc.image hγ.continuous, ?_, ?_, (Set.toFinite {γ a, γ b}).subset ?_⟩
  rotate_left 2
  · rintro _ ⟨⟨s, hs, rfl⟩, hsM⟩
    rcases hends s hs hsM with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro _ ⟨t₀, ht₀, rfl⟩ hpM
    have ht₀' := hint t₀ ht₀ hpM
    by_cases hex : ∃ t₁ ∈ Icc a b, t₁ ≠ t₀ ∧ γ t₁ = γ t₀
    · obtain ⟨t₁, ht₁, hne, h1⟩ := hex
      refine Or.inr (planarAt_cross_image_Icc hγ ht₀' (hint t₁ ht₁ (h1 ▸ hpM)) h1
        (htrans t₀ ht₀ t₁ ht₁ h1.symm (Ne.symm hne)) fun s hs hsp => ?_)
      rcases hdouble s hs t₀ ht₀ t₁ ht₁ hsp h1.symm with h | h | h
      · exact Or.inl h
      · exact absurd h.symm hne
      · exact Or.inr h
    · refine Or.inl (planarAt_line_image_Icc hγ ht₀' (himm t₀ ht₀) fun s hs hsp => ?_)
      by_contra hne
      exact hex ⟨s, hs, hne, hsp⟩
  · rintro _ ⟨t₀, ht₀, rfl⟩ hpM
    have key : γ t₀ = γ a ∨ γ t₀ = γ b := (hends t₀ ht₀ hpM).imp (congrArg γ) (congrArg γ)
    by_cases hba : γ b = γ a
    · have hp : γ t₀ = γ a := key.elim id fun h => h.trans hba
      rw [hp]
      exact ⟨{1, I}, by simp, by simp, Or.inl (planarAt_star_image_Icc_both hγ hab hba
        (htrans a haI b hbI hba.symm hab.ne) fun s hs hsp => hends s hs (hsp ▸ ha))⟩
    · rcases key with hp | hp
      · rw [hp]
        refine ⟨{1}, by simp, by simp, Or.inl (planarAt_star_image_Icc_left hγ hab
          (himm a haI) fun s hs hsp => ?_)⟩
        rcases hends s hs (hsp ▸ ha) with h | h
        · exact h
        · exact absurd (h ▸ hsp) hba
      · rw [hp]
        refine ⟨{1}, by simp, by simp, Or.inl (planarAt_star_image_Icc_right hγ hab
          (himm b hbI) fun s hs hsp => ?_)⟩
        rcases hends s hs (hsp ▸ hb) with h | h
        · exact absurd (h ▸ hsp).symm hba
        · exact h

end immersion

/-! ### The figure-eight curve -/

section eightCurve

open scoped Real

/-- The figure-eight curve `t ↦ sin 2πt + i sin 4πt`, a closed curve of period `1` in the plane
which passes twice through the origin and once through each of its other points. -/
noncomputable def eightCurve (t : ℝ) : ℂ :=
  (Real.sin (2 * π * t) : ℂ) + (Real.sin (2 * (2 * π * t)) : ℂ) * I

/-- The figure-eight curve has period `1`. -/
theorem eightCurve_periodic : Function.Periodic eightCurve 1 := by
  intro t
  have h1 : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
  have h2 : 2 * (2 * π * t + 2 * π) = 2 * (2 * π * t) + (2 : ℕ) * (2 * π) := by
    push_cast
    ring
  rw [eightCurve, eightCurve, h1, h2, Real.sin_add_two_pi, Real.sin_add_nat_mul_two_pi]

/-- The velocity of the figure-eight curve. -/
theorem hasDerivAt_eightCurve (t : ℝ) :
    HasDerivAt eightCurve (((Real.cos (2 * π * t) * (2 * π) : ℝ) : ℂ) +
      ((Real.cos (2 * (2 * π * t)) * (2 * (2 * π)) : ℝ) : ℂ) * I) t := by
  have h0 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact h0.sin.ofReal_comp.add ((h0.const_mul 2).sin.ofReal_comp.mul_const I)

/-- The figure-eight curve is continuously differentiable. -/
theorem contDiff_eightCurve : ContDiff ℝ 1 eightCurve := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_eightCurve t).differentiableAt, ?_⟩
  have h : deriv eightCurve = fun t : ℝ => ((Real.cos (2 * π * t) * (2 * π) : ℝ) : ℂ) +
      ((Real.cos (2 * (2 * π * t)) * (2 * (2 * π)) : ℝ) : ℂ) * I :=
    funext fun t => (hasDerivAt_eightCurve t).deriv
  rw [h]
  fun_prop

/-- Two parameters at which `sin 2πt` and `cos 2πt` take the same values differ by an
integer. -/
theorem exists_int_sub_eq_of_sin_eq_of_cos_eq {s t : ℝ}
    (h1 : Real.sin (2 * π * s) = Real.sin (2 * π * t))
    (h2 : Real.cos (2 * π * s) = Real.cos (2 * π * t)) : ∃ n : ℤ, s - t = n := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h2 h1)
  refine ⟨k, ?_⟩
  have hpi : (2 * π) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpi
  linear_combination hk

/-- The double points of the figure-eight curve: two parameters with the same image differ by
an integer, or `sin 2πt` vanishes at both and `cos 2πt` takes opposite values at them. -/
theorem eightCurve_eq_imp {s t : ℝ} (h : eightCurve s = eightCurve t) :
    (∃ n : ℤ, s - t = n) ∨ (Real.sin (2 * π * s) = 0 ∧ Real.sin (2 * π * t) = 0 ∧
      Real.cos (2 * π * s) = -Real.cos (2 * π * t)) := by
  rw [eightCurve, eightCurve, ← Complex.mk_eq_add_mul_I, ← Complex.mk_eq_add_mul_I] at h
  obtain ⟨hre, him⟩ := Complex.mk.inj h
  rw [Real.sin_two_mul, Real.sin_two_mul] at him
  have h1 := Real.sin_sq_add_cos_sq (2 * π * s)
  have h2 := Real.sin_sq_add_cos_sq (2 * π * t)
  by_cases hc : Real.cos (2 * π * s) = Real.cos (2 * π * t)
  · exact Or.inl (exists_int_sub_eq_of_sin_eq_of_cos_eq hre hc)
  · have hc' : Real.cos (2 * π * s) = -Real.cos (2 * π * t) := by
      have h3 : (Real.cos (2 * π * s) - Real.cos (2 * π * t)) *
          (Real.cos (2 * π * s) + Real.cos (2 * π * t)) = 0 := by
        rw [hre] at h1
        linear_combination h1 - h2
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd (sub_eq_zero.1 h4) hc
      · linarith
    have hc0 : Real.cos (2 * π * s) ≠ 0 := by
      intro h0
      apply hc
      rw [h0] at hc' ⊢
      linarith
    have ha : Real.sin (2 * π * s) = 0 := by
      have h3 : Real.sin (2 * π * s) * Real.cos (2 * π * s) = 0 := by
        rw [← hre] at him
        have h4 : Real.cos (2 * π * t) = -Real.cos (2 * π * s) := by linarith
        rw [h4] at him
        linarith
      exact (mul_eq_zero.1 h3).resolve_right hc0
    exact Or.inr ⟨ha, hre ▸ ha, hc'⟩

/-- The velocity of the figure-eight curve does not vanish. -/
theorem deriv_eightCurve_ne_zero (t : ℝ) : deriv eightCurve t ≠ 0 := by
  rw [(hasDerivAt_eightCurve t).deriv]
  intro h
  rw [← Complex.mk_eq_add_mul_I] at h
  obtain ⟨hre, him⟩ := Complex.mk.inj h
  have hpi : (2 * π) ≠ 0 := by positivity
  have h1 : Real.cos (2 * π * t) = 0 := (mul_eq_zero.1 hre).resolve_right hpi
  have h2 : Real.cos (2 * (2 * π * t)) = 0 :=
    (mul_eq_zero.1 him).resolve_right (mul_ne_zero two_ne_zero hpi)
  rw [Real.cos_two_mul, h1] at h2
  norm_num at h2

/-- At a double point of the figure-eight curve the two velocities are independent. -/
theorem eightCurve_transverse {s t : ℝ} (h : eightCurve s = eightCurve t)
    (hn : ∀ n : ℤ, s - t ≠ n) :
    (deriv eightCurve s * (starRingEnd ℂ) (deriv eightCurve t)).im ≠ 0 := by
  rcases eightCurve_eq_imp h with ⟨n, h1⟩ | ⟨hs, ht, hc⟩
  · exact absurd h1 (hn n)
  · have h1 := Real.sin_sq_add_cos_sq (2 * π * s)
    have h2 := Real.sin_sq_add_cos_sq (2 * π * t)
    rw [hs, zero_pow two_ne_zero, zero_add] at h1
    rw [ht, zero_pow two_ne_zero, zero_add] at h2
    have hct : Real.cos (2 * π * t) ≠ 0 := by
      intro h0
      rw [h0] at h2
      norm_num at h2
    rw [(hasDerivAt_eightCurve s).deriv, (hasDerivAt_eightCurve t).deriv,
      ← Complex.mk_eq_add_mul_I, ← Complex.mk_eq_add_mul_I]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    rw [Real.cos_two_mul, Real.cos_two_mul, h1, h2, hc]
    have key : -Real.cos (2 * π * t) * (2 * π) * -((2 * 1 - 1) * (2 * (2 * π))) +
        (2 * 1 - 1) * (2 * (2 * π)) * (Real.cos (2 * π * t) * (2 * π)) =
        16 * π ^ 2 * Real.cos (2 * π * t) := by ring
    rw [key]
    exact mul_ne_zero (by positivity) hct

/-- The figure-eight curve has no triple point: of three parameters with the same image two
differ by an integer. -/
theorem eightCurve_no_triple {r s t : ℝ} (h1 : eightCurve r = eightCurve s)
    (h2 : eightCurve s = eightCurve t) :
    (∃ n : ℤ, r - s = n) ∨ (∃ n : ℤ, s - t = n) ∨ ∃ n : ℤ, r - t = n := by
  rcases eightCurve_eq_imp h1 with h | ⟨hr, hs, hc⟩
  · exact Or.inl h
  · rcases eightCurve_eq_imp h2 with h | ⟨-, ht, hc'⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (exists_int_sub_eq_of_sin_eq_of_cos_eq (hr.trans ht.symm)
        (by rw [hc, hc', neg_neg])))

/-- The figure-eight curve passes through the origin at the parameter `0`. -/
theorem eightCurve_zero : eightCurve 0 = 0 := by
  simp [eightCurve]

/-- The figure-eight curve passes through the origin at the parameter `1 / 2`. -/
theorem eightCurve_half : eightCurve (1 / 2) = 0 := by
  rw [eightCurve, show 2 * π * (1 / 2) = π by ring, Real.sin_pi, Real.sin_two_pi]
  simp

/-- A parameter at which `sin 2πt` vanishes is sent to the origin by the figure-eight curve. -/
theorem eightCurve_eq_zero {s : ℝ} (h : Real.sin (2 * π * s) = 0) : eightCurve s = 0 := by
  rw [eightCurve, Real.sin_two_mul, h]
  simp

end eightCurve

/-! ### The nodal cubic -/

section nodalCubic

/-- The nodal cubic `t ↦ (t² - 1) + i t (t² - 1)`, a curve in the plane which passes through
the origin at the parameters `-1` and `1` and once through each of its other points. -/
noncomputable def nodalCubic (t : ℝ) : ℂ :=
  ((t ^ 2 - 1 : ℝ) : ℂ) + ((t * (t ^ 2 - 1) : ℝ) : ℂ) * I

/-- The velocity of the nodal cubic. -/
theorem hasDerivAt_nodalCubic (t : ℝ) :
    HasDerivAt nodalCubic (((2 * t : ℝ) : ℂ) + ((3 * t ^ 2 - 1 : ℝ) : ℂ) * I) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * t) t :=
    ((hasDerivAt_pow 2 t).sub_const 1).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ => t * (t ^ 2 - 1)) (3 * t ^ 2 - 1) t :=
    ((hasDerivAt_id' t).mul h1).congr_deriv (by ring)
  exact h1.ofReal_comp.add (h2.ofReal_comp.mul_const I)

/-- The nodal cubic is continuously differentiable. -/
theorem contDiff_nodalCubic : ContDiff ℝ 1 nodalCubic := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_nodalCubic t).differentiableAt, ?_⟩
  have h : deriv nodalCubic = fun t : ℝ => ((2 * t : ℝ) : ℂ) + ((3 * t ^ 2 - 1 : ℝ) : ℂ) * I :=
    funext fun t => (hasDerivAt_nodalCubic t).deriv
  rw [h]
  fun_prop

/-- The velocity of the nodal cubic does not vanish. -/
theorem deriv_nodalCubic_ne_zero (t : ℝ) : deriv nodalCubic t ≠ 0 := by
  rw [(hasDerivAt_nodalCubic t).deriv, ← Complex.mk_eq_add_mul_I]
  intro h
  obtain ⟨hre, him⟩ := Complex.mk.inj h
  have ht : t = 0 := by linarith
  rw [ht] at him
  norm_num at him

/-- The double points of the nodal cubic: two parameters with the same image are equal, or they
are `1` and `-1`. -/
theorem nodalCubic_eq_imp {s t : ℝ} (h : nodalCubic s = nodalCubic t) :
    s = t ∨ (s ^ 2 = 1 ∧ t = -s) := by
  rw [nodalCubic, nodalCubic, ← Complex.mk_eq_add_mul_I, ← Complex.mk_eq_add_mul_I] at h
  obtain ⟨hre, him⟩ := Complex.mk.inj h
  have h1 : (s - t) * (s + t) = 0 := by linear_combination hre
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact Or.inl (sub_eq_zero.1 h2)
  · have ht : t = -s := by linarith
    rw [ht] at him
    have h3 : s * (s ^ 2 - 1) = 0 := by linear_combination him / 2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · left
      rw [ht, h4, neg_zero]
    · exact Or.inr ⟨by linarith, ht⟩

/-- At the double point of the nodal cubic the two velocities are independent. -/
theorem nodalCubic_transverse {s t : ℝ} (h : nodalCubic s = nodalCubic t) (hne : s ≠ t) :
    (deriv nodalCubic s * (starRingEnd ℂ) (deriv nodalCubic t)).im ≠ 0 := by
  rcases nodalCubic_eq_imp h with h1 | ⟨hs, ht⟩
  · exact absurd h1 hne
  · rw [(hasDerivAt_nodalCubic s).deriv, (hasDerivAt_nodalCubic t).deriv,
      ← Complex.mk_eq_add_mul_I, ← Complex.mk_eq_add_mul_I]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    rw [ht]
    have key : 2 * s * -(3 * (-s) ^ 2 - 1) + (3 * s ^ 2 - 1) * (2 * -s) =
        -(4 * s * (3 * s ^ 2 - 1)) := by ring
    rw [key, hs]
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    norm_num
    exact hs0

/-- The nodal cubic has no triple point. -/
theorem nodalCubic_no_triple {r s t : ℝ} (h1 : nodalCubic r = nodalCubic s)
    (h2 : nodalCubic s = nodalCubic t) : r = s ∨ s = t ∨ r = t := by
  rcases nodalCubic_eq_imp h1 with h | ⟨-, hs⟩
  · exact Or.inl h
  · rcases nodalCubic_eq_imp h2 with h | ⟨-, ht⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by rw [ht, hs, neg_neg]))

/-- The nodal cubic passes through the origin at the parameter `1`. -/
theorem nodalCubic_one : nodalCubic 1 = 0 := by
  simp [nodalCubic]

/-- The nodal cubic passes through the origin at the parameter `-1`. -/
theorem nodalCubic_neg_one : nodalCubic (-1) = 0 := by
  simp [nodalCubic]

/-- Between the parameters `-2` and `2` the nodal cubic does not return to its end points. -/
theorem nodalCubic_notMem {t : ℝ} (ht : t ∈ Set.Ioo (-2 : ℝ) 2) :
    nodalCubic t ∉ ({nodalCubic (-2), nodalCubic 2} : Set ℂ) := by
  rintro (h | h)
  · rcases nodalCubic_eq_imp h with h1 | ⟨h1, h2⟩
    · exact absurd h1 (ne_of_gt ht.1)
    · have : t = 2 := by linarith
      exact absurd this (ne_of_lt ht.2)
  · rcases nodalCubic_eq_imp h with h1 | ⟨h1, h2⟩
    · exact absurd h1 (ne_of_lt ht.2)
    · have : t = -2 := by linarith
      exact absurd this (ne_of_gt ht.1)

end nodalCubic

/-! ### The two diameters of the closed unit disc on the axes -/

section crossedDiameters

open Metric

/-- A planar chart for `K` at `p` is one for every set that agrees with `K` on an open
neighbourhood of `p`. -/
private theorem planarAt_of_inter_eq {S : Type*} [TopologicalSpace S] {K K' U : Set S} {p : S}
    {A : Set ℂ} (hK : PlanarAt K p A) (hU : IsOpen U) (hp : p ∈ U) (h : K ∩ U = K' ∩ U) :
    PlanarAt K' p A := by
  obtain ⟨e, hpe, hp0, hKe⟩ := hK
  rw [image_inter_source_eq_iff] at hKe
  refine ⟨e.restrOpen U hU, ⟨hpe, hp⟩, hp0, ?_⟩
  rw [image_inter_source_eq_iff]
  rintro x ⟨hx, hxU⟩
  have h1 : x ∈ K' ↔ x ∈ K := by
    have h2 : x ∈ K ∩ U ↔ x ∈ K' ∩ U := by rw [h]
    exact ⟨fun hx' => (h2.2 ⟨hx', hxU⟩).1, fun hx' => (h2.1 ⟨hx', hxU⟩).1⟩
  exact h1.trans (hKe x hx)

/-- A half-planar chart for `K` at `p` is one for every set that agrees with `K` on an open
neighbourhood of `p`. -/
theorem HalfPlanarAt.of_inter_eq {S : Type*} [TopologicalSpace S] {K K' U : Set S} {p : S}
    {A : Set ℂ} (hK : HalfPlanarAt K p A) (hU : IsOpen U) (hp : p ∈ U) (h : K ∩ U = K' ∩ U) :
    HalfPlanarAt K' p A := by
  obtain ⟨e, hpe, hp0, hKe⟩ := hK
  rw [image_inter_source_eq_iff] at hKe
  refine ⟨e.restrOpen U hU, ⟨hpe, hp⟩, hp0, ?_⟩
  rw [image_inter_source_eq_iff]
  rintro x ⟨hx, hxU⟩
  have h1 : x ∈ K' ↔ x ∈ K := by
    have h2 : x ∈ K ∩ U ↔ x ∈ K' ∩ U := by rw [h]
    exact ⟨fun hx' => (h2.2 ⟨hx', hxU⟩).1, fun hx' => (h2.1 ⟨hx', hxU⟩).1⟩
  exact h1.trans (hKe x hx)

/-- The part of a curve diagram in an open set is a curve diagram, if it is compact: a union of
components of the diagram. -/
theorem IsCurveDiagram.inter_of_isOpen {S : Type*} [TopologicalSpace S] {M K U : Set S}
    (hK : IsCurveDiagram M K) (hU : IsOpen U) (hc : IsCompact (K ∩ U)) :
    IsCurveDiagram M (K ∩ U) := by
  have heq : K ∩ U = K ∩ U ∩ U := by rw [Set.inter_assoc, Set.inter_self]
  refine ⟨hc, fun p hp hpM => ?_, fun p hp hpM => ?_,
    hK.finite_marked.subset fun p hp => ⟨hp.1.1, hp.2⟩⟩
  · exact (hK.unmarked p hp.1 hpM).imp (fun h => planarAt_of_inter_eq h hU hp.2 heq)
      fun h => planarAt_of_inter_eq h hU hp.2 heq
  · obtain ⟨dirs, hne, hnorm, hch⟩ := hK.marked p hp.1 hpM
    exact ⟨dirs, hne, hnorm, hch.imp (fun h => planarAt_of_inter_eq h hU hp.2 heq)
      fun h => ⟨h.1, h.2.of_inter_eq hU hp.2 heq⟩⟩

/-- The points of norm `1` on the two axes are `1`, `-1`, `i` and `-i`. -/
theorem mem_of_mem_cross_of_norm_eq_one {z : ℂ} (hz : z ∈ cross) (hn : ‖z‖ = 1) :
    z ∈ ({1, -1, I, -I} : Set ℂ) := by
  have h2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm z
    rw [hn, Complex.normSq_apply] at h
    nlinarith
  rcases hz with h | h
  · rw [h] at h2
    rcases (by simpa using h2 : z.im = 1 ∨ z.im = -1) with h1 | h1
    · exact Or.inr (Or.inr (Or.inl (Complex.ext (by simp [h]) (by simp [h1]))))
    · exact Or.inr (Or.inr (Or.inr (Complex.ext (by simp [h]) (by simp [h1]))))
  · rw [h] at h2
    rcases (by simpa using h2 : z.re = 1 ∨ z.re = -1) with h1 | h1
    · exact Or.inl (Complex.ext (by simp [h1]) (by simp [h]))
    · exact Or.inr (Or.inl (Complex.ext (by simp [h1]) (by simp [h])))

/-- Two points of the axes, the first on the unit circle: the second is a real multiple of the
first, or the two are orthogonal. -/
theorem exists_eq_mul_or_re_mul_conj_eq_zero {x y : ℂ} (hx : x ∈ cross) (hn : ‖x‖ = 1)
    (hy : y ∈ cross) : (∃ s : ℝ, y = s * x) ∨ (x * starRingEnd ℂ y).re = 0 := by
  have h4 := mem_of_mem_cross_of_norm_eq_one hx hn
  rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h4
  rcases h4 with rfl | rfl | rfl | rfl
  · rcases hy with h | h
    · exact Or.inr (by simp [h])
    · exact Or.inl ⟨y.re, Complex.ext (by simp) (by simp [h])⟩
  · rcases hy with h | h
    · exact Or.inr (by simp [h])
    · exact Or.inl ⟨-y.re, Complex.ext (by simp) (by simp [h])⟩
  · rcases hy with h | h
    · exact Or.inl ⟨y.im, Complex.ext (by simp [h]) (by simp)⟩
    · exact Or.inr (by simp [h])
  · rcases hy with h | h
    · exact Or.inl ⟨-y.im, Complex.ext (by simp [h]) (by simp)⟩
    · exact Or.inr (by simp [h])

/-- If `x * conj y` is purely imaginary, then `x - y` and `x + y` have the same norm. -/
theorem norm_sub_eq_norm_add_of_re_mul_conj_eq_zero {x y : ℂ}
    (h : (x * starRingEnd ℂ y).re = 0) : ‖x - y‖ = ‖x + y‖ := by
  have h1 : ‖x - y‖ ^ 2 = ‖x + y‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_add, h]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

variable {M : Set (closedBall (0 : ℂ) 1)}

/-- The two diameters of the closed unit disc on the axes form a curve diagram, if all marked
points lie on the unit circle and the four end points of the diameters are marked: two arcs
between marked points of the boundary that cross at the centre. -/
theorem isCurveDiagram_disc_cross (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h4 : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) ∈ cross → ‖(x : ℂ)‖ = 1 → x ∈ M) :
    IsCurveDiagram M {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ cross} := by
  have hcpt : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨?_, fun x hx hxM => ?_, fun x hx hxM => ?_,
    ((Set.toFinite ({1, -1, I, -I} : Set ℂ)).preimage Subtype.val_injective.injOn).subset
      fun x hx => mem_of_mem_cross_of_norm_eq_one hx.1 (hM x hx.2)⟩
  · have hcl : IsClosed {x : closedBall (0 : ℂ) 1 | (x : ℂ).re = 0 ∨ (x : ℂ).im = 0} :=
      (isClosed_eq (Complex.continuous_re.comp continuous_subtype_val) continuous_const).union
        (isClosed_eq (Complex.continuous_im.comp continuous_subtype_val) continuous_const)
    exact hcl.isCompact
  · have hx' : (x : ℂ).re = 0 ∨ (x : ℂ).im = 0 := hx
    have hxn : ‖(x : ℂ)‖ < 1 :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) fun h => hxM (h4 x hx h)
    by_cases hre : (x : ℂ).re = 0
    · by_cases him : (x : ℂ).im = 0
      · right
        have hx0 : (x : ℂ) = 0 := Complex.ext hre him
        obtain ⟨e, h1, h2, h3⟩ := exists_chart_subtype (V := ball 0 1) isOpen_ball
          ball_subset_closedBall (mem_ball_zero_iff.2 hxn) (Homeomorph.refl ℂ)
          (K := {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ cross}) (A := cross) (fun y _ => Iff.rfl)
        exact ⟨e, h1, h2.trans hx0, h3⟩
      · left
        obtain ⟨e, h1, h2, h3⟩ := exists_chart_subtype (V := ball 0 1 ∩ {z : ℂ | z.im ≠ 0})
          (isOpen_ball.inter (isOpen_ne_fun Complex.continuous_im continuous_const))
          (Set.inter_subset_left.trans ball_subset_closedBall) ⟨mem_ball_zero_iff.2 hxn, him⟩
          ((Homeomorph.addRight (-(x : ℂ))).trans (Homeomorph.mulLeft₀ I I_ne_zero))
          (K := {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ cross}) (A := {z : ℂ | z.im = 0})
          (fun y hy => by
            have hy' : (y : ℂ).im ≠ 0 := hy.2
            change ((y : ℂ).re = 0 ∨ (y : ℂ).im = 0) ↔ (I * ((y : ℂ) + -(x : ℂ))).im = 0
            simp [hre, hy'])
        refine ⟨e, h1, h2.trans ?_, h3⟩
        change I * ((x : ℂ) + -(x : ℂ)) = 0
        simp
    · have him : (x : ℂ).im = 0 := hx'.resolve_left hre
      left
      obtain ⟨e, h1, h2, h3⟩ := exists_chart_subtype (V := ball 0 1 ∩ {z : ℂ | z.re ≠ 0})
        (isOpen_ball.inter (isOpen_ne_fun Complex.continuous_re continuous_const))
        (Set.inter_subset_left.trans ball_subset_closedBall) ⟨mem_ball_zero_iff.2 hxn, hre⟩
        (Homeomorph.addRight (-(x : ℂ)))
        (K := {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ cross}) (A := {z : ℂ | z.im = 0})
        (fun y hy => by
          have hy' : (y : ℂ).re ≠ 0 := hy.2
          change ((y : ℂ).re = 0 ∨ (y : ℂ).im = 0) ↔ ((y : ℂ) + -(x : ℂ)).im = 0
          simp [him, hy'])
      refine ⟨e, h1, h2.trans ?_, h3⟩
      change (x : ℂ) + -(x : ℂ) = 0
      simp
  · have hxn : ‖(x : ℂ)‖ = 1 := hM x hxM
    refine ⟨{I}, Finset.singleton_nonempty _, by simp, Or.inr ⟨by simp, ?_⟩⟩
    refine exists_halfPlane_chart_disk hxn (V := ball 0 1) isOpen_ball (by simp)
      fun y hy hyV => ?_
    have h1 := I_mul_sub_div_add_mem_ray_iff hxn (mem_closedBall_zero_iff.1 y.2) hy
    change (y : ℂ) ∈ cross ↔ ∃ u ∈ ({I} : Finset ℂ), ∃ t : ℝ, 0 ≤ t ∧ _ = t * u
    simp only [Finset.mem_singleton, exists_eq_left]
    rw [h1]
    constructor
    · intro hyc
      rcases exists_eq_mul_or_re_mul_conj_eq_zero hx hxn hyc with h | h
      · exact h
      · exfalso
        have hne : (x : ℂ) + y ≠ 0 := fun h0 => hy (by linear_combination h0)
        have hone : ‖I * ((x : ℂ) - y) / ((x : ℂ) + y)‖ = 1 := by
          rw [norm_div, norm_mul, Complex.norm_I, one_mul,
            norm_sub_eq_norm_add_of_re_mul_conj_eq_zero h, div_self (norm_ne_zero_iff.2 hne)]
        rw [mem_ball_zero_iff, hone] at hyV
        exact lt_irrefl _ hyV
    · rintro ⟨s, hs⟩
      have hx' : (x : ℂ).re = 0 ∨ (x : ℂ).im = 0 := hx
      change (y : ℂ).re = 0 ∨ (y : ℂ).im = 0
      rw [hs]
      rcases hx' with h | h
      · left
        simp [h]
      · right
        simp [h]

/-- The two resolutions of the two diameters of the closed unit disc on the axes at the centre,
in the chart `x ↦ 2 x` of the open unit disc: the sets of the points `x` for which `2 x` lies on
a smoothing of the cross. -/
theorem isResolution_disc_cross (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1) {p : closedBall (0 : ℂ) 1}
    (hp : (p : ℂ) = 0) :
    IsResolution M {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ cross} p
      {x : closedBall (0 : ℂ) 1 | 2 * (x : ℂ) ∈ smoothing 1}
      {x : closedBall (0 : ℂ) 1 | 2 * (x : ℂ) ∈ smoothing (-1)} := by
  set e : OpenPartialHomeomorph (closedBall (0 : ℂ) 1) ℂ :=
    (subtypeChart (closedBall (0 : ℂ) 1) isOpen_ball ball_subset_closedBall p).transHomeomorph
      (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero) with he
  have hsrc : ∀ x : closedBall (0 : ℂ) 1, x ∈ e.source ↔ ‖(x : ℂ)‖ < 1 := fun x => by
    change (x : ℂ) ∈ ball (0 : ℂ) 1 ↔ _
    rw [mem_ball_zero_iff]
  have hval : ∀ x : closedBall (0 : ℂ) 1, e x = 2 * (x : ℂ) := fun x => rfl
  have htgt : ∀ z : ℂ, z ∈ e.target ↔ ‖z‖ < 2 := fun z => by
    change (2 : ℂ)⁻¹ * z ∈ ball (0 : ℂ) 1 ↔ _
    rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_two]
    constructor <;> intro h <;> linarith
  have hcross : ∀ x : closedBall (0 : ℂ) 1, 2 * (x : ℂ) ∈ cross ↔ (x : ℂ) ∈ cross := fun x => by
    change (2 * (x : ℂ)).re = 0 ∨ (2 * (x : ℂ)).im = 0 ↔ (x : ℂ).re = 0 ∨ (x : ℂ).im = 0
    simp
  have key : ∀ (ε : ℝ) (x : closedBall (0 : ℂ) 1), x ∉ e.source →
      (2 * (x : ℂ) ∈ smoothing ε ↔ (x : ℂ) ∈ cross) := by
    intro ε x hxs
    have hn : ‖(x : ℂ)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.1 x.2) (not_lt.1 fun h => hxs ((hsrc x).2 h))
    have h2 : 2 ≤ |(2 * (x : ℂ)).re| + |(2 * (x : ℂ)).im| := by
      have h3 := Complex.norm_le_abs_re_add_abs_im (2 * (x : ℂ))
      rw [norm_mul, hn, Complex.norm_two] at h3
      linarith
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact (hcross x).1 h
      · linarith
    · intro h
      exact Or.inl ⟨by linarith, (hcross x).2 h⟩
  refine ⟨e, (hsrc p).2 (by rw [hp, norm_zero]; exact one_pos), by rw [hval, hp, mul_zero],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [htgt]
    exact lt_of_le_of_lt ((Complex.norm_le_abs_re_add_abs_im z).trans hz) one_lt_two
  · rintro x ⟨hx, hxM⟩
    exact absurd (hM x hxM) ((hsrc x).1 hx).ne
  · rw [image_inter_source_eq_iff]
    intro x _
    exact (hcross x).symm
  · rw [image_inter_source_eq_iff]
    exact fun x _ => Iff.rfl
  · rw [image_inter_source_eq_iff]
    exact fun x _ => Iff.rfl
  · ext x
    constructor
    · rintro ⟨hx, hxs⟩
      exact ⟨(key 1 x hxs).1 hx, hxs⟩
    · rintro ⟨hx, hxs⟩
      exact ⟨(key 1 x hxs).2 hx, hxs⟩
  · ext x
    constructor
    · rintro ⟨hx, hxs⟩
      exact ⟨(key (-1) x hxs).1 hx, hxs⟩
    · rintro ⟨hx, hxs⟩
      exact ⟨(key (-1) x hxs).2 hx, hxs⟩

/-- The smoothing of the cross with sign `1`, in coordinates: the parts of the axes outside the
open square, and the two sides of the square in the quadrants where the coordinates have the
same sign. -/
theorem mem_smoothing_one_iff {w : ℂ} :
    w ∈ smoothing 1 ↔
      ((w.im = 0 ∧ 1 ≤ w.re) ∨ (w.re + w.im = 1 ∧ 0 ≤ w.re ∧ 0 ≤ w.im) ∨
        (w.re = 0 ∧ 1 ≤ w.im)) ∨
      ((w.im = 0 ∧ w.re ≤ -1) ∨ (w.re + w.im = -1 ∧ w.re ≤ 0 ∧ w.im ≤ 0) ∨
        (w.re = 0 ∧ w.im ≤ -1)) := by
  change ((1 ≤ |w.re| + |w.im| ∧ (w.re = 0 ∨ w.im = 0)) ∨
    (|w.re| + |w.im| = 1 ∧ 0 ≤ 1 * (w.re * w.im))) ↔ _
  constructor
  · rintro (⟨h1, h | h⟩ | ⟨h1, h2⟩)
    · rw [h, abs_zero, zero_add] at h1
      rcases le_abs.1 h1 with h3 | h3
      · exact Or.inl (Or.inr (Or.inr ⟨h, h3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h, by linarith⟩))
    · rw [h, abs_zero, add_zero] at h1
      rcases le_abs.1 h1 with h3 | h3
      · exact Or.inl (Or.inl ⟨h, h3⟩)
      · exact Or.inr (Or.inl ⟨h, by linarith⟩)
    · rw [one_mul] at h2
      rcases mul_nonneg_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [abs_of_nonneg h3, abs_of_nonneg h4] at h1
        exact Or.inl (Or.inr (Or.inl ⟨h1, h3, h4⟩))
      · rw [abs_of_nonpos h3, abs_of_nonpos h4] at h1
        exact Or.inr (Or.inr (Or.inl ⟨by linarith, h3, h4⟩))
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩))
    · exact Or.inl ⟨by rw [h1, abs_zero, add_zero]; exact h2.trans (le_abs_self _), Or.inr h1⟩
    · exact Or.inr ⟨by rw [abs_of_nonneg h2, abs_of_nonneg h3]; exact h1,
        by rw [one_mul]; exact mul_nonneg h2 h3⟩
    · exact Or.inl ⟨by rw [h1, abs_zero, zero_add]; exact h2.trans (le_abs_self _), Or.inl h1⟩
    · exact Or.inl ⟨by rw [h1, abs_zero, add_zero]; exact le_abs.2 (Or.inr (by linarith)),
        Or.inr h1⟩
    · exact Or.inr ⟨by rw [abs_of_nonpos h2, abs_of_nonpos h3]; linarith,
        by rw [one_mul]; exact mul_nonneg_of_nonpos_of_nonpos h2 h3⟩
    · exact Or.inl ⟨by rw [h1, abs_zero, zero_add]; exact le_abs.2 (Or.inr (by linarith)),
        Or.inl h1⟩

/-- Complex conjugation exchanges the two smoothings of the cross. -/
theorem conj_mem_smoothing_iff {ε : ℝ} {w : ℂ} :
    starRingEnd ℂ w ∈ smoothing ε ↔ w ∈ smoothing (-ε) := by
  change ((1 ≤ |(starRingEnd ℂ w).re| + |(starRingEnd ℂ w).im| ∧
      ((starRingEnd ℂ w).re = 0 ∨ (starRingEnd ℂ w).im = 0)) ∨
    (|(starRingEnd ℂ w).re| + |(starRingEnd ℂ w).im| = 1 ∧
      0 ≤ ε * ((starRingEnd ℂ w).re * (starRingEnd ℂ w).im))) ↔
    ((1 ≤ |w.re| + |w.im| ∧ (w.re = 0 ∨ w.im = 0)) ∨
      (|w.re| + |w.im| = 1 ∧ 0 ≤ -ε * (w.re * w.im)))
  rw [Complex.conj_re, Complex.conj_im, abs_neg, neg_eq_zero, mul_neg, mul_neg, neg_mul]

/-- The segment from the real sign `σ` to `σ / 2`, in coordinates. -/
theorem mem_segment_real_half {σ : ℝ} (hσ : σ ^ 2 = 1) {z : ℂ} :
    z ∈ segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ↔ z.im = 0 ∧ 1 / 2 ≤ σ * z.re ∧ σ * z.re ≤ 1 := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    have hre : ((1 - θ) • (σ : ℂ) + θ • ((σ : ℂ) / 2)).re = (1 - θ / 2) * σ := by
      simp
      ring
    have hmul : σ * ((1 - θ / 2) * σ) = 1 - θ / 2 := by linear_combination (1 - θ / 2) * hσ
    refine ⟨by simp, ?_, ?_⟩
    · rw [hre, hmul]
      linarith
    · rw [hre, hmul]
      linarith
  · rintro ⟨him, h1, h2⟩
    refine ⟨2 * (1 - σ * z.re), ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext
    · simp
      linear_combination (z.re) * hσ
    · simp [him]

/-- The segment from `τ i / 2` to `τ i`, for a real sign `τ`, in coordinates. -/
theorem mem_segment_imag_half {τ : ℝ} (hτ : τ ^ 2 = 1) {z : ℂ} :
    z ∈ segment ℝ ((τ : ℂ) * I / 2) ((τ : ℂ) * I) ↔
      z.re = 0 ∧ 1 / 2 ≤ τ * z.im ∧ τ * z.im ≤ 1 := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    have him : ((1 - θ) • ((τ : ℂ) * I / 2) + θ • ((τ : ℂ) * I)).im = ((1 + θ) / 2) * τ := by
      simp
      ring
    have hmul : τ * (((1 + θ) / 2) * τ) = (1 + θ) / 2 := by
      linear_combination ((1 + θ) / 2) * hτ
    refine ⟨by simp, ?_, ?_⟩
    · rw [him, hmul]
      linarith
    · rw [him, hmul]
      linarith
  · rintro ⟨hre, h1, h2⟩
    refine ⟨2 * (τ * z.im) - 1, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext
    · simp [hre]
    · simp
      linear_combination (z.im) * hτ

/-- The segment from `σ / 2` to `τ i / 2`, for real signs `σ` and `τ`, in coordinates. -/
theorem mem_segment_side {σ τ : ℝ} (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) {z : ℂ} :
    z ∈ segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * I / 2) ↔
      σ * z.re + τ * z.im = 1 / 2 ∧ 0 ≤ σ * z.re ∧ 0 ≤ τ * z.im := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    have hre : ((1 - θ) • ((σ : ℂ) / 2) + θ • ((τ : ℂ) * I / 2)).re = ((1 - θ) / 2) * σ := by
      simp
      ring
    have him : ((1 - θ) • ((σ : ℂ) / 2) + θ • ((τ : ℂ) * I / 2)).im = (θ / 2) * τ := by
      simp
      ring
    have hmul : σ * (((1 - θ) / 2) * σ) = (1 - θ) / 2 := by
      linear_combination ((1 - θ) / 2) * hσ
    have hmul' : τ * ((θ / 2) * τ) = θ / 2 := by linear_combination (θ / 2) * hτ
    rw [hre, him, hmul, hmul']
    exact ⟨by ring, by linarith, by linarith⟩
  · rintro ⟨hsum, h1, h2⟩
    refine ⟨2 * (τ * z.im), ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext
    · simp
      linear_combination (z.re) * hσ - σ * hsum
    · simp
      linear_combination (z.im) * hτ

/-- A segment of the plane is closed. -/
theorem isClosed_segment_complex (a b : ℂ) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

/-- On the broken line from the real sign `σ` through `σ / 2` and `τ i / 2` to `τ i`, the linear
function `σ re z + τ im z` is at least `1 / 2`. -/
theorem half_le_of_mem_brokenLine {σ τ : ℝ} (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) {z : ℂ}
    (hz : z ∈ segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ∪ segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * I / 2) ∪
      segment ℝ ((τ : ℂ) * I / 2) ((τ : ℂ) * I)) : 1 / 2 ≤ σ * z.re + τ * z.im := by
  rcases hz with (h | h) | h
  · obtain ⟨h1, h2, -⟩ := (mem_segment_real_half hσ).1 h
    rw [h1, mul_zero, add_zero]
    exact h2
  · exact ((mem_segment_side hσ hτ).1 h).1.ge
  · obtain ⟨h1, h2, -⟩ := (mem_segment_imag_half hτ).1 h
    rw [h1, mul_zero, zero_add]
    exact h2

/-- In the closed unit disc, the half-size smoothing of the cross with sign `1` consists of the
broken line from `1` through `1 / 2` and `i / 2` to `i` and of the broken line from `-1` through
`-1 / 2` and `-i / 2` to `-i`. -/
theorem two_mul_mem_smoothing_one_iff {z : ℂ} (hz : ‖z‖ ≤ 1) :
    2 * z ∈ smoothing 1 ↔
      z ∈ segment ℝ (1 : ℂ) (1 / 2) ∪ segment ℝ (1 / 2) (I / 2) ∪ segment ℝ (I / 2) I ∨
      z ∈ segment ℝ (-1 : ℂ) (-1 / 2) ∪ segment ℝ (-1 / 2) (-I / 2) ∪
        segment ℝ (-I / 2) (-I) := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have him := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  have s1 := mem_segment_real_half (σ := 1) (by norm_num) (z := z)
  have s2 := mem_segment_side (σ := 1) (τ := 1) (by norm_num) (by norm_num) (z := z)
  have s3 := mem_segment_imag_half (τ := 1) (by norm_num) (z := z)
  have s4 := mem_segment_real_half (σ := -1) (by norm_num) (z := z)
  have s5 := mem_segment_side (σ := -1) (τ := -1) (by norm_num) (by norm_num) (z := z)
  have s6 := mem_segment_imag_half (τ := -1) (by norm_num) (z := z)
  simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul] at s1 s2 s3 s4 s5 s6
  have e1 : (2 * z).re = 2 * z.re := by simp
  have e2 : (2 * z).im = 2 * z.im := by simp
  rw [mem_smoothing_one_iff, Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_union, s1, s2,
    s3, s4, s5, s6, e1, e2]
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩))
    · exact Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩))
    · exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩)
  · rintro (((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) |
      ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩))
    · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

/-- In the closed unit disc, the half-size smoothing of the cross with sign `-1` consists of the
broken line from `1` through `1 / 2` and `-i / 2` to `-i` and of the broken line from `-1`
through `-1 / 2` and `i / 2` to `i`. -/
theorem two_mul_mem_smoothing_neg_one_iff {z : ℂ} (hz : ‖z‖ ≤ 1) :
    2 * z ∈ smoothing (-1) ↔
      z ∈ segment ℝ (1 : ℂ) (1 / 2) ∪ segment ℝ (1 / 2) (-I / 2) ∪ segment ℝ (-I / 2) (-I) ∨
      z ∈ segment ℝ (-1 : ℂ) (-1 / 2) ∪ segment ℝ (-1 / 2) (I / 2) ∪ segment ℝ (I / 2) I := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have him := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  have s1 := mem_segment_real_half (σ := 1) (by norm_num) (z := z)
  have s2 := mem_segment_side (σ := 1) (τ := -1) (by norm_num) (by norm_num) (z := z)
  have s3 := mem_segment_imag_half (τ := -1) (by norm_num) (z := z)
  have s4 := mem_segment_real_half (σ := -1) (by norm_num) (z := z)
  have s5 := mem_segment_side (σ := -1) (τ := 1) (by norm_num) (by norm_num) (z := z)
  have s6 := mem_segment_imag_half (τ := 1) (by norm_num) (z := z)
  simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul] at s1 s2 s3 s4 s5 s6
  have e1 : (starRingEnd ℂ (2 * z)).re = 2 * z.re := by simp
  have e2 : (starRingEnd ℂ (2 * z)).im = -(2 * z.im) := by simp
  rw [← conj_mem_smoothing_iff (ε := 1), mem_smoothing_one_iff, Set.mem_union, Set.mem_union,
    Set.mem_union, Set.mem_union, s1, s2, s3, s4, s5, s6, e1, e2]
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩))
    · exact Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩))
    · exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩)
  · rintro (((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) |
      ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩))
    · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

/-- Near a point of the open unit disc, a half-size smoothing of the cross is a line in a
planar chart of the closed unit disc. -/
theorem planarAt_disc_smoothing_line {ε : ℝ} (hε : ε ≠ 0) {x : closedBall (0 : ℂ) 1}
    (hx : 2 * (x : ℂ) ∈ smoothing ε) (hxn : ‖(x : ℂ)‖ < 1) :
    PlanarAt {x : closedBall (0 : ℂ) 1 | 2 * (x : ℂ) ∈ smoothing ε} x {z | z.im = 0} := by
  refine exists_line_chart_of_resolution hε
    ((subtypeChart (closedBall (0 : ℂ) 1) isOpen_ball ball_subset_closedBall x).transHomeomorph
      (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero)) ?_ hx (mem_ball_zero_iff.2 hxn)
  rw [image_inter_source_eq_iff]
  exact fun y _ => Iff.rfl

/-- The broken line from the real sign `σ` through `σ / 2` and `τ i / 2` to `τ i`, in the
coordinates `σ re z` and `τ im z`. -/
theorem mem_brokenLine_iff {σ τ : ℝ} (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) {z : ℂ} :
    z ∈ segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ∪ segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * I / 2) ∪
        segment ℝ ((τ : ℂ) * I / 2) ((τ : ℂ) * I) ↔
      (τ * z.im = 0 ∧ 1 / 2 ≤ σ * z.re ∧ σ * z.re ≤ 1) ∨
      (σ * z.re + τ * z.im = 1 / 2 ∧ 0 ≤ σ * z.re ∧ 0 ≤ τ * z.im) ∨
      (σ * z.re = 0 ∧ 1 / 2 ≤ τ * z.im ∧ τ * z.im ≤ 1) := by
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    norm_num at hσ
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    norm_num at hτ
  have e1 : τ * z.im = 0 ↔ z.im = 0 := by simp [hτ0]
  have e2 : σ * z.re = 0 ↔ z.re = 0 := by simp [hσ0]
  rw [Set.mem_union, Set.mem_union, mem_segment_real_half hσ, mem_segment_side hσ hτ,
    mem_segment_imag_half hτ, e1, e2, or_assoc]

/-- On the broken line from `σ` through `σ / 2` and `τ i / 2` to `τ i`, the linear function
`σ re z - τ im z` is injective: it decreases from `1` to `-1` along the line. -/
theorem injOn_brokenLine {σ τ : ℝ} (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) :
    Set.InjOn (fun z : ℂ => σ * z.re - τ * z.im)
      (segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ∪ segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * I / 2) ∪
        segment ℝ ((τ : ℂ) * I / 2) ((τ : ℂ) * I)) := by
  intro z hz w hw h
  have h' : σ * z.re - τ * z.im = σ * w.re - τ * w.im := h
  rw [mem_brokenLine_iff hσ hτ] at hz hw
  have key : σ * z.re = σ * w.re ∧ τ * z.im = τ * w.im := by
    rcases hz with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases hw with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    exact ⟨by linarith, by linarith⟩
  have h2 : ∀ c t : ℝ, c ^ 2 = 1 → c * (c * t) = t := fun c t hc => by
    linear_combination t * hc
  apply Complex.ext
  · have h3 := congrArg (fun t => σ * t) key.1
    simpa only [h2 σ _ hσ] using h3
  · have h3 := congrArg (fun t => τ * t) key.2
    simpa only [h2 τ _ hτ] using h3

/-- A point of the open segment from a point of the closed unit disc to a point of the open
unit disc lies in the open unit disc. -/
theorem norm_lt_one_of_mem_openSegment {a b z : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1)
    (hz : z ∈ openSegment ℝ a b) : ‖z‖ < 1 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  calc ‖s • a + t • b‖ ≤ ‖s • a‖ + ‖t • b‖ := norm_add_le _ _
    _ = s * ‖a‖ + t * ‖b‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le]
    _ < s * 1 + t * 1 := by nlinarith
    _ = 1 := by linarith

/-- A set of points of a subspace of the plane that contains an open segment and lies in the
closed segment is preconnected. -/
theorem isPreconnected_of_openSegment_subset {X : Set ℂ} {a b : ℂ} {T : Set X}
    (h1 : ∀ z ∈ openSegment ℝ a b, ∃ x ∈ T, (x : ℂ) = z)
    (h2 : ∀ x ∈ T, (x : ℂ) ∈ segment ℝ a b) : IsPreconnected T := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  refine (convex_openSegment a b).isPreconnected.subset_closure ?_ ?_
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := h1 z hz
    exact ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [closure_openSegment]
    exact h2 x hx

/-- The broken line in the closed unit disc from the real sign `σ` through `σ / 2` and
`τ i / 2` to `τ i`, without the marked points, is connected, if all marked points lie on the
unit circle: what is removed is at most its two end points. -/
theorem isConnected_disc_brokenLine_diff (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1) {σ τ : ℝ}
    (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) :
    IsConnected ({x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈
      segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ∪ segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * I / 2) ∪
        segment ℝ ((τ : ℂ) * I / 2) ((τ : ℂ) * I)} \ M) := by
  have habs : ∀ c : ℝ, c ^ 2 = 1 → |c| = 1 := fun c hc =>
    (sq_eq_sq₀ (abs_nonneg c) zero_le_one).1 (by rw [sq_abs, hc, one_pow])
  have n1 : ‖(σ : ℂ)‖ = 1 := by rw [Complex.norm_real, Real.norm_eq_abs, habs σ hσ]
  have n2 : ‖(σ : ℂ) / 2‖ = 1 / 2 := by rw [norm_div, n1, Complex.norm_two]
  have n4 : ‖(τ : ℂ) * I‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, habs τ hτ, Complex.norm_I, mul_one]
  have n3 : ‖(τ : ℂ) * I / 2‖ = 1 / 2 := by rw [norm_div, n4, Complex.norm_two]
  have hnotM : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ < 1 → x ∉ M := fun x hx hxM =>
    absurd (hM x hxM) hx.ne
  -- the three pieces
  have hS1 : IsPreconnected ({x : closedBall (0 : ℂ) 1 |
      (x : ℂ) ∈ segment ℝ (σ : ℂ) ((σ : ℂ) / 2)} \ M) := by
    refine isPreconnected_of_openSegment_subset (a := (σ : ℂ)) (b := (σ : ℂ) / 2)
      (fun z hz => ?_) fun x hx => hx.1
    have hlt := norm_lt_one_of_mem_openSegment n1.le (by rw [n2]; norm_num) hz
    exact ⟨⟨z, mem_closedBall_zero_iff.2 hlt.le⟩,
      ⟨openSegment_subset_segment ℝ _ _ hz, hnotM _ hlt⟩, rfl⟩
  have hS2 : IsPreconnected {x : closedBall (0 : ℂ) 1 |
      (x : ℂ) ∈ segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * I / 2)} := by
    refine isPreconnected_of_openSegment_subset (a := (σ : ℂ) / 2) (b := (τ : ℂ) * I / 2)
      (fun z hz => ?_) fun x hx => hx
    have hlt := norm_lt_one_of_mem_openSegment (by rw [n2]; norm_num) (by rw [n3]; norm_num) hz
    exact ⟨⟨z, mem_closedBall_zero_iff.2 hlt.le⟩, openSegment_subset_segment ℝ _ _ hz, rfl⟩
  have hS3 : IsPreconnected ({x : closedBall (0 : ℂ) 1 |
      (x : ℂ) ∈ segment ℝ ((τ : ℂ) * I / 2) ((τ : ℂ) * I)} \ M) := by
    refine isPreconnected_of_openSegment_subset (a := (τ : ℂ) * I / 2) (b := (τ : ℂ) * I)
      (fun z hz => ?_) fun x hx => hx.1
    have hlt := norm_lt_one_of_mem_openSegment n4.le (by rw [n3]; norm_num)
      (openSegment_symm ℝ ((τ : ℂ) * I / 2) ((τ : ℂ) * I) ▸ hz)
    exact ⟨⟨z, mem_closedBall_zero_iff.2 hlt.le⟩,
      ⟨openSegment_subset_segment ℝ _ _ hz, hnotM _ hlt⟩, rfl⟩
  -- the two corners
  have hc1 : (σ : ℂ) / 2 ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, n2]
    norm_num
  have hc2 : (τ : ℂ) * I / 2 ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, n3]
    norm_num
  have hc1M : (⟨(σ : ℂ) / 2, hc1⟩ : closedBall (0 : ℂ) 1) ∉ M :=
    hnotM _ (by change ‖(σ : ℂ) / 2‖ < 1; rw [n2]; norm_num)
  have hc2M : (⟨(τ : ℂ) * I / 2, hc2⟩ : closedBall (0 : ℂ) 1) ∉ M :=
    hnotM _ (by change ‖(τ : ℂ) * I / 2‖ < 1; rw [n3]; norm_num)
  have hside : ∀ x : closedBall (0 : ℂ) 1,
      (x : ℂ) ∈ segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * I / 2) → x ∉ M := by
    intro x hx
    have hmem := (convex_closedBall (0 : ℂ) (1 / 2)).segment_subset
      (mem_closedBall_zero_iff.2 n2.le) (mem_closedBall_zero_iff.2 n3.le) hx
    exact hnotM x (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hmem) (by norm_num))
  have heq : {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈
      segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ∪ segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * I / 2) ∪
        segment ℝ ((τ : ℂ) * I / 2) ((τ : ℂ) * I)} \ M =
      ({x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ segment ℝ (σ : ℂ) ((σ : ℂ) / 2)} \ M) ∪
        {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * I / 2)} ∪
        ({x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ segment ℝ ((τ : ℂ) * I / 2) ((τ : ℂ) * I)} \
          M) := by
    ext x
    constructor
    · rintro ⟨(h | h) | h, hxM⟩
      · exact Or.inl (Or.inl ⟨h, hxM⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨h, hxM⟩
    · rintro ((⟨h, hxM⟩ | h) | ⟨h, hxM⟩)
      · exact ⟨Or.inl (Or.inl h), hxM⟩
      · exact ⟨Or.inl (Or.inr h), hside x h⟩
      · exact ⟨Or.inr h, hxM⟩
  rw [heq]
  refine ⟨⟨⟨(σ : ℂ) / 2, hc1⟩, Or.inl (Or.inr (left_mem_segment ℝ _ _))⟩, ?_⟩
  refine IsPreconnected.union' ⟨⟨(τ : ℂ) * I / 2, hc2⟩, Or.inr (right_mem_segment ℝ _ _),
    left_mem_segment ℝ _ _, hc2M⟩ ?_ hS3
  exact IsPreconnected.union' ⟨⟨(σ : ℂ) / 2, hc1⟩, ⟨right_mem_segment ℝ _ _, hc1M⟩,
    left_mem_segment ℝ _ _⟩ hS1 hS2

end crossedDiameters

/-! ### Closed curves between two graphs -/

section graphCurve

open Set Metric

/-- A homeomorphism of the plane carries the closed unit disc onto a given rectangle and the
unit circle onto the boundary of the rectangle. -/
theorem exists_homeomorph_image_closedBall_eq_rect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∃ g : ℂ ≃ₜ ℂ, g '' closedBall (0 : ℂ) 1 = Icc a b ×ℂ Icc c d ∧
      g '' sphere (0 : ℂ) 1 = frontier (Icc a b ×ℂ Icc c d) := by
  have h1 : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall 0 1
  have h2 : (interior (closedBall (0 : ℂ) 1)).Nonempty := by
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self one_pos⟩
  have h3 : Bornology.IsVonNBounded ℝ (closedBall (0 : ℂ) 1) :=
    NormedSpace.isVonNBounded_closedBall ℝ ℂ 1
  have h4 : Convex ℝ (Icc a b ×ℂ Icc c d) :=
    ((convex_Icc a b).is_linear_preimage (.mk add_re smul_re)).inter
      ((convex_Icc c d).is_linear_preimage (.mk add_im smul_im))
  have h5 : (interior (Icc a b ×ℂ Icc c d)).Nonempty := by
    rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
    refine ⟨⟨(a + b) / 2, (c + d) / 2⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith
  have h6 : Bornology.IsVonNBounded ℝ (Icc a b ×ℂ Icc c d) :=
    NormedSpace.isVonNBounded_of_isBounded _
      ((Metric.isBounded_Icc a b).reProdIm (Metric.isBounded_Icc c d))
  obtain ⟨g, -, hg2, hg3⟩ := exists_homeomorph_image_eq h1 h2 h3 h4 h5 h6
  refine ⟨g, ?_, ?_⟩
  · rw [← isClosed_closedBall.closure_eq, hg2, Complex.closure_reProdIm, closure_Icc, closure_Icc]
  · rw [← frontier_closedBall _ one_ne_zero, hg3]

/-- The map `(x, y) ↦ (x, m x * y)` of the plane, which rescales the vertical line over `x` by
the factor `m x`. -/
noncomputable def fibreScale (m : ℝ → ℝ) (z : ℂ) : ℂ :=
  ((z.re : ℝ) : ℂ) + ((m z.re * z.im : ℝ) : ℂ) * I

@[simp]
theorem fibreScale_re (m : ℝ → ℝ) (z : ℂ) : (fibreScale m z).re = z.re := by
  simp [fibreScale]

@[simp]
theorem fibreScale_im (m : ℝ → ℝ) (z : ℂ) : (fibreScale m z).im = m z.re * z.im := by
  simp [fibreScale]

theorem continuous_fibreScale {m : ℝ → ℝ} (hm : Continuous m) : Continuous (fibreScale m) := by
  unfold fibreScale
  fun_prop

/-- Rescaling the vertical lines by a continuous positive factor is a homeomorphism of the
plane. -/
noncomputable def fibreScaleHomeomorph (m : ℝ → ℝ) (hm : Continuous m) (hpos : ∀ x, 0 < m x) :
    ℂ ≃ₜ ℂ where
  toFun := fibreScale m
  invFun := fibreScale fun x => (m x)⁻¹
  left_inv z := by
    apply Complex.ext
    · simp
    · simp [(hpos z.re).ne']
  right_inv z := by
    apply Complex.ext
    · simp
    · simp [(hpos z.re).ne']
  continuous_toFun := continuous_fibreScale hm
  continuous_invFun := continuous_fibreScale (hm.inv₀ fun x => (hpos x).ne')

/-- The region between the graphs of `-m` and `m` over the interval `[a, b]`. -/
def graphRegion (a b : ℝ) (m : ℝ → ℝ) : Set ℂ :=
  {z | z.re ∈ Icc a b ∧ |z.im| ≤ m z.re}

/-- The closed curve made of the graphs of `-m` and `m` over the interval `[a, b]` and of the
two vertical segments that join their end points. -/
def graphCurve (a b : ℝ) (m : ℝ → ℝ) : Set ℂ :=
  {z | z.re ∈ Icc a b ∧ |z.im| = m z.re} ∪ {z | (z.re = a ∨ z.re = b) ∧ |z.im| ≤ m z.re}

/-- The region between the graphs of `-m` and `m` over `[a, b]` is the image of the rectangle
`[a, b] × [-1, 1]` under the rescaling of the vertical lines by `m`. -/
theorem image_fibreScale_rect {m : ℝ → ℝ} (hm : ∀ x, 0 ≤ m x) (a b : ℝ) :
    fibreScale m '' (Icc a b ×ℂ Icc (-1) 1) = graphRegion a b m := by
  ext z
  simp only [mem_image, mem_reProdIm, graphRegion, mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    refine ⟨by simpa using hw1, ?_⟩
    rw [fibreScale_im, fibreScale_re, abs_mul, abs_of_nonneg (hm _)]
    exact mul_le_of_le_one_right (hm _) (abs_le.2 hw2)
  · rintro ⟨h1, h2⟩
    rcases (hm z.re).eq_or_lt with h0 | hpos
    · refine ⟨⟨z.re, 0⟩, ⟨h1, by simp⟩, ?_⟩
      have : z.im = 0 := by
        rw [← h0] at h2
        exact abs_eq_zero.1 (le_antisymm h2 (abs_nonneg _))
      apply Complex.ext <;> simp [this]
    · refine ⟨⟨z.re, z.im / m z.re⟩, ⟨h1, ?_⟩, ?_⟩
      · rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hpos]
        exact (div_le_one hpos).2 h2
      · apply Complex.ext
        · simp
        · simp only [fibreScale_im]
          field_simp

/-- The closed curve made of the graphs of `-m` and `m` over `[a, b]` and of the vertical
segments between their end points is the image of the boundary of the rectangle
`[a, b] × [-1, 1]` under the rescaling of the vertical lines by `m`. -/
theorem image_fibreScale_frontier_rect {m : ℝ → ℝ} (hm : ∀ x, 0 ≤ m x) {a b : ℝ} (hab : a ≤ b) :
    fibreScale m '' frontier (Icc a b ×ℂ Icc (-1) 1) = graphCurve a b m := by
  rw [Complex.frontier_reProdIm, closure_Icc, closure_Icc, frontier_Icc hab,
    frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  ext z
  simp only [mem_image, mem_union, mem_reProdIm, graphCurve, mem_ofPred_eq, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨w, ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩, rfl⟩
    · left
      refine ⟨by simpa using hw1, ?_⟩
      rw [fibreScale_im, fibreScale_re, abs_mul, abs_of_nonneg (hm _)]
      rcases hw2 with h | h <;> simp [h]
    · right
      refine ⟨by simpa using hw1, ?_⟩
      rw [fibreScale_im, fibreScale_re, abs_mul, abs_of_nonneg (hm _)]
      exact mul_le_of_le_one_right (hm _) (abs_le.2 hw2)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases (hm z.re).eq_or_lt with h0 | hpos
      · refine ⟨⟨z.re, 1⟩, Or.inl ⟨h1, Or.inr rfl⟩, ?_⟩
        have : z.im = 0 := by
          rw [← h0] at h2
          exact abs_eq_zero.1 h2
        apply Complex.ext <;> simp [this, ← h0]
      · refine ⟨⟨z.re, z.im / m z.re⟩, Or.inl ⟨h1, ?_⟩, ?_⟩
        · have h3 : |z.im / m z.re| = 1 := by
            rw [abs_div, abs_of_pos hpos, h2, div_self hpos.ne']
          rcases abs_eq (zero_le_one' ℝ) |>.1 h3 with h | h
          · exact Or.inr h
          · exact Or.inl h
        · apply Complex.ext
          · simp
          · simp only [fibreScale_im]
            field_simp
    · rcases (hm z.re).eq_or_lt with h0 | hpos
      · refine ⟨⟨z.re, 0⟩, Or.inr ⟨h1, by simp⟩, ?_⟩
        have : z.im = 0 := by
          rw [← h0] at h2
          exact abs_eq_zero.1 (le_antisymm h2 (abs_nonneg _))
        apply Complex.ext <;> simp [this]
      · refine ⟨⟨z.re, z.im / m z.re⟩, Or.inr ⟨h1, ?_⟩, ?_⟩
        · rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hpos]
          exact (div_le_one hpos).2 h2
        · apply Complex.ext
          · simp
          · simp only [fibreScale_im]
            field_simp

/-- The closed curve made of two graphs over an interval and of the vertical segments between
their end points is connected. -/
theorem isConnected_graphCurve {m : ℝ → ℝ} (hm : Continuous m) (hm0 : ∀ x, 0 ≤ m x) {a b : ℝ}
    (hab : a < b) : IsConnected (graphCurve a b m) := by
  obtain ⟨g, -, hg⟩ := exists_homeomorph_image_closedBall_eq_rect hab
    (by norm_num : (-1 : ℝ) < 1)
  rw [← image_fibreScale_frontier_rect hm0 hab.le, ← hg, ← setOf_norm_eq_one, ← image_comp]
  exact isConnected_unit_circle.image _ ((continuous_fibreScale hm).comp g.continuous).continuousOn

/-- The closed curve made of two graphs over an interval and of the vertical segments between
their end points is compact. -/
theorem isCompact_graphCurve {m : ℝ → ℝ} (hm : Continuous m) (hm0 : ∀ x, 0 ≤ m x) {a b : ℝ}
    (hab : a ≤ b) : IsCompact (graphCurve a b m) := by
  rw [← image_fibreScale_frontier_rect hm0 hab]
  have hc : IsCompact (Icc a b ×ℂ Icc (-1 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  exact (hc.of_isClosed_subset isClosed_frontier hc.isClosed.frontier_subset).image
    (continuous_fibreScale hm)

/-- In the coordinates `(x + y) / 2` and `(y - x) / 2` the sum of the absolute values is the
larger of `|x|` and `|y|`. -/
theorem abs_half_add_add_abs_half_sub (x y : ℝ) :
    |(x + y) / 2| + |(y - x) / 2| = max |x| |y| := by
  grind

/-- The product of `(x + y) / 2` and `(y - x) / 2` is nonnegative exactly if `|x| ≤ |y|`. -/
theorem half_add_mul_half_sub_nonneg_iff (x y : ℝ) :
    0 ≤ (x + y) / 2 * ((y - x) / 2) ↔ |x| ≤ |y| := by
  rw [← sq_le_sq]
  constructor <;> intro h <;> nlinarith

/-- The product of `(x + y) / 2` and `(y - x) / 2` is nonpositive exactly if `|y| ≤ |x|`. -/
theorem half_add_mul_half_sub_nonpos_iff (x y : ℝ) :
    0 ≤ -1 * ((x + y) / 2 * ((y - x) / 2)) ↔ |y| ≤ |x| := by
  rw [← sq_le_sq]
  constructor <;> intro h <;> nlinarith

/-- One of `(x + y) / 2` and `(y - x) / 2` vanishes exactly if `|y| = |x|`. -/
theorem half_add_eq_zero_or_half_sub_eq_zero_iff (x y : ℝ) :
    ((x + y) / 2 = 0 ∨ (y - x) / 2 = 0) ↔ |y| = |x| := by
  rw [abs_eq_abs]
  constructor
  · rintro (h | h)
    · right
      linarith
    · left
      linarith
  · rintro (h | h)
    · right
      linarith
    · left
      linarith

end graphCurve

end MarkedSurface
