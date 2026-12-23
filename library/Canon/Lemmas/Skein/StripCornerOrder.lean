/-
The direction of the boundary of the bigon, and the charts of the strip at its two punctures.
-/
import Canon.Skein.MullerBasis
import Canon.Lemmas.Skein.StripCorner
import Canon.Lemmas.Skein.BigonCharts
import Canon.Lemmas.Skein.BigonRotation
import Canon.Lemmas.Skein.BigonWallArc.Sign

/-!
# The two punctures of the bigon and the direction of its boundary

The bigon is the strip `[0, 1] × ℝ` with the orientation of the plane.  Its boundary runs down
the left edge `{0} × ℝ` and up the right edge `{1} × ℝ`.  Its upper end is a boundary puncture,
with the chart `Skein.StripCorner.chart`; the rotation of the strip by a half turn carries this
chart to a chart at the lower end.  Both charts carry the standard curve `4 x₀ = 1 - x₁²` onto
the segment across the strip, and each carries the half-line `x₀ = 0`, `x₁ > 0` to the edge that
arrives at its puncture: the right edge for the upper end, the left edge for the lower end.

## Main statements

* `Skein.StripCorner.boundaryPrecedes_left`, `Skein.StripCorner.boundaryPrecedes_right`: the
  direction of the boundary on the two edges.
* `Skein.StripCorner.snd_lt_snd_of_boundaryPrecedes_right`: on the right edge a point comes
  before the points above it only.
* `Skein.StripCorner.chart_bpt_pos`, `Skein.StripCorner.chart_bpt_neg`: the chart at the upper
  end on the boundary line.
* `Skein.StripCorner.isCornerChart_chart`, `Skein.StripCorner.isCornerChart_rotate_comp_chart`:
  the charts at the two ends are topological charts at boundary punctures.
* `Skein.StripCorner.rotate_comp_chart_image_cornerCurve`: the chart at the lower end carries
  the standard curve onto the segment across the strip.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.StripCorner

open Skein.HalfPlaneBoundary Skein.StripBoundary Skein.PuncturedHalfPlane Skein.PuncturedBoundary
  Skein.Bigon

/-- The point of the left edge of the strip at the height `h`. -/
def leftPt (h : ℝ) : Icc (0 : ℝ) 1 × ℝ :=
  (⟨0, left_mem_Icc.2 zero_le_one⟩, h)

/-- The point of the right edge of the strip at the height `h`. -/
def rightPt (h : ℝ) : Icc (0 : ℝ) 1 × ℝ :=
  (⟨1, right_mem_Icc.2 zero_le_one⟩, h)

/-! ### The direction of the boundary -/

/-- **The left edge runs downwards.**  On the left edge of the bigon a point comes before every
point below it, in the direction that the orientation induces on the boundary. -/
theorem boundaryPrecedes_left {h h' : ℝ} (hlt : h' < h) :
    BoundaryPrecedes Bigon.orientation (leftPt h) (leftPt h') := by
  have ha : 0 < (h - h') / 2 := by linarith
  refine ⟨leftChart ((h - h') / 2) ((h + h') / 2), isOrientedHalfDisc_leftChart ha _,
    bpt 1, bpt_mem_standardHalfDisc (by norm_num), bpt (-1),
    bpt_mem_standardHalfDisc (by norm_num), bpt_val_zero 1, bpt_val_zero (-1), ?_, ?_, ?_⟩
  · rw [bpt_val_one, bpt_val_one]
    norm_num
  · refine Prod.ext (Subtype.ext ?_) ?_
    · rw [leftChart_fst_coe, bpt_val_zero]
      simp [leftPt]
    · change (h - h') / 2 * (bpt 1).1 1 + (h + h') / 2 = h
      rw [bpt_val_one]
      ring
  · refine Prod.ext (Subtype.ext ?_) ?_
    · rw [leftChart_fst_coe, bpt_val_zero]
      simp [leftPt]
    · change (h - h') / 2 * (bpt (-1)).1 1 + (h + h') / 2 = h'
      rw [bpt_val_one]
      ring

/-- **The right edge runs upwards.**  On the right edge of the bigon a point comes before every
point above it, in the direction that the orientation induces on the boundary. -/
theorem boundaryPrecedes_right {h h' : ℝ} (hlt : h < h') :
    BoundaryPrecedes Bigon.orientation (rightPt h) (rightPt h') := by
  have ha : 0 < (h' - h) / 2 := by linarith
  refine ⟨rightChart ((h' - h) / 2) ((h + h') / 2), isOrientedHalfDisc_rightChart ha _,
    bpt 1, bpt_mem_standardHalfDisc (by norm_num), bpt (-1),
    bpt_mem_standardHalfDisc (by norm_num), bpt_val_zero 1, bpt_val_zero (-1), ?_, ?_, ?_⟩
  · rw [bpt_val_one, bpt_val_one]
    norm_num
  · refine Prod.ext (Subtype.ext ?_) ?_
    · rw [rightChart_fst_coe, bpt_val_zero]
      simp [rightPt]
    · change (h + h') / 2 - (h' - h) / 2 * (bpt 1).1 1 = h
      rw [bpt_val_one]
      ring
  · refine Prod.ext (Subtype.ext ?_) ?_
    · rw [rightChart_fst_coe, bpt_val_zero]
      simp [rightPt]
    · change (h + h') / 2 - (h' - h) / 2 * (bpt (-1)).1 1 = h'
      rw [bpt_val_one]
      ring

/-- On the right edge of the bigon a point comes before another one only if it lies below
it. -/
theorem snd_lt_snd_of_boundaryPrecedes_right {v w : Icc (0 : ℝ) 1 × ℝ}
    (h : BoundaryPrecedes Bigon.orientation v w) (hv : (v.1 : ℝ) = 1) : v.2 < w.2 := by
  obtain ⟨ψ, hψ, x, -, y, -, hx, hy, hyx, rfl, rfl⟩ := h
  have h1 : ((ψ 0).1 : ℝ) = 1 := by
    rw [← fst_eq_of_boundary_iff hψ.1.continuous hψ.2.2.2 hx
      (show (0 : EuclideanHalfSpace 2).1 0 = 0 from rfl)]
    exact hv
  have hφ := isOrientedHalfDisc_rightPull hψ h1
  have hlt := snd_lt_snd_of_isOrientedHalfDisc hφ hx hy hyx
  rw [rightPull_val_one, rightPull_val_one] at hlt
  linarith

/-! ### The chart at the upper end on the boundary line -/

/-- The parameter of the curve through a boundary point `(0, t)` is `|t|`. -/
theorem scale_bpt (t : ℝ) : scale (bpt t) = |t| := by
  unfold scale
  rw [bpt_val_zero, bpt_val_one]
  have h : (4 : ℝ) * 0 ^ 2 + t ^ 2 = t ^ 2 := by ring
  rw [h, Real.sqrt_sq_eq_abs]
  ring

/-- The chart at the upper end carries the boundary point `(0, t)`, `t > 0`, to the point of
the right edge at the height `- log t`. -/
theorem chart_bpt_pos {t : ℝ} (ht : 0 < t) : chart (bpt t) = rightPt (-Real.log t) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [chart_fst, scale_bpt, bpt_val_one, abs_of_pos ht, div_self ht.ne']
    simp [rightPt]
  · rw [chart_snd, scale_bpt, abs_of_pos ht]
    rfl

/-- The chart at the upper end carries the boundary point `(0, t)`, `t < 0`, to the point of
the left edge at the height `- log (-t)`. -/
theorem chart_bpt_neg {t : ℝ} (ht : t < 0) : chart (bpt t) = leftPt (-Real.log (-t)) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [chart_fst, scale_bpt, bpt_val_one, abs_of_neg ht, div_neg, div_self ht.ne]
    simp [leftPt]
  · rw [chart_snd, scale_bpt, abs_of_neg ht]
    rfl

/-! ### The charts at the two ends -/

/-- The chart of the strip at its upper end is a topological chart at a boundary puncture. -/
theorem isCornerChart_chart : IsCornerChart ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) chart :=
  ⟨continuousOn_chart, isClosedEmbedding_chart isClosed_standardHalfDisc,
    fun _ hx => chart_mem_boundary_iff hx⟩

/-- The rotation of the strip by a half turn, as a homeomorphism. -/
def rotateHomeomorph : (Icc (0 : ℝ) 1 × ℝ) ≃ₜ (Icc (0 : ℝ) 1 × ℝ) where
  toFun := rotate
  invFun := rotate
  left_inv := rotate_rotate
  right_inv := rotate_rotate
  continuous_toFun := contMDiff_rotate.continuous
  continuous_invFun := contMDiff_rotate.continuous

/-- The rotation of the strip keeps its boundary. -/
theorem rotate_mem_boundary_iff (z : Icc (0 : ℝ) 1 × ℝ) :
    rotate z ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔
      z ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
  rw [mem_boundary_strip_iff, mem_boundary_strip_iff, rotate_fst_coe]
  constructor
  · rintro (h | h)
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · right; linarith
    · left; linarith

/-- The chart of the strip at its upper end followed by the rotation by a half turn is a
topological chart of the strip at a boundary puncture, its lower end. -/
theorem isCornerChart_rotate_comp_chart :
    IsCornerChart ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (rotate ∘ chart) := by
  refine ⟨contMDiff_rotate.continuous.comp_continuousOn continuousOn_chart, ?_, fun x hx => ?_⟩
  · exact rotateHomeomorph.isClosedEmbedding.comp
      (isClosedEmbedding_chart isClosed_standardHalfDisc)
  · rw [Function.comp_apply, rotate_mem_boundary_iff]
    exact chart_mem_boundary_iff hx

/-- The chart at the lower end carries the standard curve `4 x₀ = 1 - x₁²` onto the segment
across the strip. -/
theorem rotate_comp_chart_image_cornerCurve : (rotate ∘ chart) '' cornerCurve = crossSegment := by
  rw [image_comp, chart_image_cornerCurve]
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    change -y.2 = 0
    rw [show y.2 = 0 from hy, neg_zero]
  · intro hz
    refine ⟨rotate z, ?_, rotate_rotate z⟩
    change -z.2 = 0
    rw [show z.2 = 0 from hz, neg_zero]

/-- The rotation exchanges the points of the two edges: it carries the point of the right edge
at the height `h` to the point of the left edge at the height `-h`. -/
theorem rotate_rightPt (h : ℝ) : rotate (rightPt h) = leftPt (-h) :=
  Prod.ext (Subtype.ext (by rw [rotate_fst_coe]; simp [rightPt, leftPt])) rfl

/-- The rotation carries the point of the left edge at the height `h` to the point of the right
edge at the height `-h`. -/
theorem rotate_leftPt (h : ℝ) : rotate (leftPt h) = rightPt (-h) :=
  Prod.ext (Subtype.ext (by rw [rotate_fst_coe]; simp [rightPt, leftPt])) rfl

end Skein.StripCorner
