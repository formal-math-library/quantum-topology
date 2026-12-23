/-
The chart of the strip `[0, 1] × ℝ` at its boundary puncture at infinity.
-/
import Canon.Lemmas.Skein.TangentArc

/-!
# The strip has a boundary puncture at infinity

The strip `[0, 1] × ℝ` is a disc without two points of its boundary circle, the bigon: its two
ends are boundary punctures.  Here is a chart of the strip at its upper end, defined on the
half-plane `{x₀ ≥ 0}` without the origin.

Through every point `x ≠ 0` of the half-plane there passes exactly one of the curves
`4 λ x₀ = λ² - x₁²`, `λ > 0`, the images of the standard curve `4 x₀ = 1 - x₁²` under the
dilations.  The chart sends `x` to the point `((x₁ / λ + 1) / 2, - log λ)` of the strip.  It is a
homeomorphism of the half-plane without the origin onto the strip, it sends the two half-lines of
the boundary line to the two boundary lines of the strip, a point that tends to the origin goes
to infinity in the strip, and the standard curve goes to the segment `[0, 1] × {0}`.

## Main definitions and statements

* `Skein.StripCorner.scale`: the parameter `λ = 2 x₀ + √(4 x₀² + x₁²)` of the curve through `x`.
* `Skein.StripCorner.chart`: the chart, and `Skein.StripCorner.back`: its inverse.
* `Skein.StripCorner.continuousOn_chart`, `Skein.StripCorner.isClosedEmbedding_chart`,
  `Skein.StripCorner.chart_mem_boundary_iff`: it is a topological chart at a boundary puncture.
* `Skein.StripCorner.chart_image_cornerCurve`: it carries the standard curve onto the segment
  across the strip.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.StripCorner

open Skein.HalfPlaneBoundary Skein.PuncturedHalfPlane Skein.StripBoundary Skein.TangentArc
  Skein.TwoPunctures

/-! ### The curve through a point -/

/-- The parameter `λ = 2 x₀ + √(4 x₀² + x₁²)` of the curve `4 λ x₀ = λ² - x₁²` through the
point `x` of the half-plane. -/
def scale (x : EuclideanHalfSpace 2) : ℝ :=
  2 * x.val 0 + Real.sqrt (4 * x.val 0 ^ 2 + x.val 1 ^ 2)

/-- The parameter is non-negative. -/
theorem scale_nonneg (x : EuclideanHalfSpace 2) : 0 ≤ scale x :=
  add_nonneg (mul_nonneg zero_le_two x.2) (Real.sqrt_nonneg _)

/-- The point `x` lies on the curve `4 λ x₀ = λ² - x₁²` for `λ = scale x`. -/
theorem scale_sq (x : EuclideanHalfSpace 2) :
    scale x ^ 2 = 4 * scale x * x.val 0 + x.val 1 ^ 2 := by
  have h : Real.sqrt (4 * x.val 0 ^ 2 + x.val 1 ^ 2) ^ 2 = 4 * x.val 0 ^ 2 + x.val 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  unfold scale
  linear_combination h

/-- The parameter is positive away from the origin. -/
theorem scale_pos {x : EuclideanHalfSpace 2} (hx : x ≠ 0) : 0 < scale x := by
  by_contra h
  have h0 : scale x = 0 := le_antisymm (not_lt.1 h) (scale_nonneg x)
  have hs := scale_sq x
  rw [h0] at hs
  have h1 : x.val 1 = 0 := by nlinarith
  have h2 : x.val 0 = 0 := by
    have h3 := Real.sqrt_nonneg (4 * x.val 0 ^ 2 + x.val 1 ^ 2)
    have h4 : 0 ≤ x.val 0 := x.2
    unfold scale at h0
    linarith
  rcases val_ne_zero_of_ne hx with h3 | h3
  · exact h3 h2
  · exact h3 h1

/-- The parameter depends continuously on the point. -/
theorem continuous_scale : Continuous scale :=
  (continuous_const.mul continuous_val_zero).add
    (Real.continuous_sqrt.comp
      ((continuous_const.mul (continuous_val_zero.pow 2)).add (continuous_val_one.pow 2)))

/-- The second coordinate of a point is at most the parameter of its curve, in absolute
value. -/
theorem abs_val_one_le_scale (x : EuclideanHalfSpace 2) : |x.val 1| ≤ scale x := by
  refine abs_le_of_sq_le_sq ?_ (scale_nonneg x)
  have h := scale_sq x
  have h1 : 0 ≤ 4 * scale x * x.val 0 := mul_nonneg (mul_nonneg (by norm_num) (scale_nonneg x)) x.2
  linarith

/-- The parameter of the origin is `0`. -/
theorem scale_zero : scale 0 = 0 := by
  have h0 : ∀ i : Fin 2, (0 : EuclideanHalfSpace 2).val i = 0 := fun i => rfl
  unfold scale
  rw [h0 0, h0 1]
  simp

/-- On the standard curve `4 x₀ = 1 - x₁²` the parameter is `1`. -/
theorem scale_eq_one_of_mem_cornerCurve {x : EuclideanHalfSpace 2} (hx : x ∈ cornerCurve) :
    scale x = 1 := by
  have h : 4 * x.val 0 = 1 - x.val 1 ^ 2 := hx
  have h0 : 0 ≤ x.val 0 := x.2
  have hr : 4 * x.val 0 ^ 2 + x.val 1 ^ 2 = (1 - 2 * x.val 0) ^ 2 := by
    linear_combination h
  have hpos : 0 ≤ 1 - 2 * x.val 0 := by nlinarith [sq_nonneg (x.val 1)]
  unfold scale
  rw [hr, Real.sqrt_sq hpos]
  ring

/-! ### The chart and its inverse -/

/-- The chart of the strip at its upper end: the point `x ≠ 0` of the half-plane, on the curve
`4 λ x₀ = λ² - x₁²`, goes to the point `((x₁ / λ + 1) / 2, - log λ)` of the strip. -/
def chart (x : EuclideanHalfSpace 2) : Icc (0 : ℝ) 1 × ℝ :=
  (projIcc 0 1 zero_le_one ((x.val 1 / scale x + 1) / 2), -Real.log (scale x))

/-- The first coordinate of the image of a point under the chart. -/
theorem chart_fst (x : EuclideanHalfSpace 2) :
    ((chart x).1 : ℝ) = (x.val 1 / scale x + 1) / 2 := by
  have h : |x.val 1 / scale x| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (scale_nonneg x)]
    exact div_le_one_of_le₀ (abs_val_one_le_scale x) (scale_nonneg x)
  rw [abs_le] at h
  have hmem : (x.val 1 / scale x + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
  change ((projIcc 0 1 zero_le_one ((x.val 1 / scale x + 1) / 2) : Icc (0 : ℝ) 1) : ℝ) = _
  rw [projIcc_of_mem zero_le_one hmem]

/-- The second coordinate of the image of a point under the chart. -/
theorem chart_snd (x : EuclideanHalfSpace 2) : (chart x).2 = -Real.log (scale x) :=
  rfl

/-- The inverse of the chart: the point `(s, h)` of the strip goes to the point of the curve
`4 λ x₀ = λ² - x₁²`, `λ = exp (-h)`, with `x₁ = λ (2 s - 1)`. -/
def back (z : Icc (0 : ℝ) 1 × ℝ) : EuclideanHalfSpace 2 :=
  pt (Real.exp (-z.2) * (1 - (2 * (z.1 : ℝ) - 1) ^ 2) / 4) (Real.exp (-z.2) * (2 * (z.1 : ℝ) - 1))
    (by
      have h1 : 0 ≤ 1 - (2 * (z.1 : ℝ) - 1) ^ 2 := by nlinarith [z.1.2.1, z.1.2.2]
      exact div_nonneg (mul_nonneg (Real.exp_pos _).le h1) (by norm_num))

/-- The parameter of the curve through the image of `(s, h)` is `exp (-h)`. -/
theorem scale_back (z : Icc (0 : ℝ) 1 × ℝ) : scale (back z) = Real.exp (-z.2) := by
  have hpos : 0 ≤ Real.exp (-z.2) * (1 + (2 * (z.1 : ℝ) - 1) ^ 2) / 2 := by positivity
  have hr : 4 * (Real.exp (-z.2) * (1 - (2 * (z.1 : ℝ) - 1) ^ 2) / 4) ^ 2 +
      (Real.exp (-z.2) * (2 * (z.1 : ℝ) - 1)) ^ 2 =
      (Real.exp (-z.2) * (1 + (2 * (z.1 : ℝ) - 1) ^ 2) / 2) ^ 2 := by ring
  unfold scale back
  rw [pt_val_zero, pt_val_one, hr, Real.sqrt_sq hpos]
  ring

/-- The inverse of the chart misses the origin. -/
theorem back_ne_zero (z : Icc (0 : ℝ) 1 × ℝ) : back z ≠ 0 := by
  intro h
  have h1 := scale_back z
  rw [h, scale_zero] at h1
  exact (Real.exp_pos _).ne h1

/-- Away from the origin the map `back` is a left inverse of the chart. -/
theorem back_chart {x : EuclideanHalfSpace 2} (hx : x ≠ 0) : back (chart x) = x := by
  have hpos := scale_pos hx
  have hexp : Real.exp (-(chart x).2) = scale x := by
    rw [chart_snd, neg_neg, Real.exp_log hpos]
  have hu : 2 * ((chart x).1 : ℝ) - 1 = x.val 1 / scale x := by
    rw [chart_fst]
    ring
  have hs := scale_sq x
  refine ext_val ?_ ?_
  · unfold back
    rw [pt_val_zero, hexp, hu]
    field_simp
    linear_combination hs
  · unfold back
    rw [pt_val_one, hexp, hu]
    field_simp

/-- The map `back` is a right inverse of the chart. -/
theorem chart_back (z : Icc (0 : ℝ) 1 × ℝ) : chart (back z) = z := by
  have hpos := Real.exp_pos (-z.2)
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [chart_fst, scale_back]
    unfold back
    rw [pt_val_one]
    field_simp
    ring
  · rw [chart_snd, scale_back, Real.log_exp, neg_neg]

/-- The chart is continuous away from the origin. -/
theorem continuousOn_chart : ContinuousOn chart {0}ᶜ := by
  have hne : ∀ x ∈ ({0}ᶜ : Set (EuclideanHalfSpace 2)), scale x ≠ 0 := fun x hx =>
    (scale_pos hx).ne'
  refine ContinuousOn.prodMk (continuous_projIcc.comp_continuousOn ?_) ?_
  · exact ((continuous_val_one.continuousOn.div continuous_scale.continuousOn hne).add
      continuousOn_const).div_const 2
  · exact (continuous_scale.continuousOn.log hne).neg

/-- The inverse of the chart is continuous. -/
theorem continuous_back : Continuous back :=
  continuous_pt (by fun_prop) (by fun_prop) _

/-- Restricted to a closed set of the half-plane without its origin, the chart is a closed
embedding: a point of the set that tends to the origin goes to infinity in the strip. -/
theorem isClosedEmbedding_chart {D : Set (EuclideanHalfSpace 2)} (hD : IsClosed D) :
    Topology.IsClosedEmbedding ((D \ {0}).domRestrict chart) := by
  have hval : back ∘ (D \ {0}).domRestrict chart = Subtype.val := by
    funext x
    exact back_chart x.2.2
  have hcont : Continuous ((D \ {0}).domRestrict chart) :=
    (continuousOn_chart.mono fun x hx => hx.2).domRestrict
  refine ⟨Topology.IsEmbedding.of_comp hcont continuous_back ?_, ?_⟩
  · rw [hval]
    exact Topology.IsEmbedding.subtypeVal
  · have hr : range ((D \ {0}).domRestrict chart) = back ⁻¹' D := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        change back (chart x) ∈ D
        rw [back_chart x.2.2]
        exact x.2.1
      · intro hz
        exact ⟨⟨back z, hz, back_ne_zero z⟩, chart_back z⟩
    rw [hr]
    exact hD.preimage continuous_back

/-- Away from the origin the chart sends exactly the boundary points of the half-plane to
boundary points of the strip. -/
theorem chart_mem_boundary_iff {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    chart x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔ x.val 0 = 0 := by
  have hpos := scale_pos hx
  have hs := scale_sq x
  rw [mem_boundary_strip_iff, chart_fst]
  constructor
  · rintro (h | h)
    · have h1 : x.val 1 = -scale x := by
        field_simp at h
        linarith
      rw [h1] at hs
      have h2 : 4 * scale x * x.val 0 = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · exact h3
    · have h1 : x.val 1 = scale x := by
        field_simp at h
        linarith
      rw [h1] at hs
      have h2 : 4 * scale x * x.val 0 = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · exact h3
  · intro h0
    rw [h0, mul_zero, zero_add] at hs
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with h | h
    · right
      rw [← h]
      field_simp
      norm_num
    · left
      have h1 : x.val 1 = -scale x := by linarith
      rw [h1]
      field_simp
      norm_num

/-- The chart carries the standard curve `4 x₀ = 1 - x₁²` onto the segment across the strip. -/
theorem chart_image_cornerCurve : chart '' cornerCurve = crossSegment := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (chart x).2 = 0
    rw [chart_snd, scale_eq_one_of_mem_cornerCurve hx, Real.log_one, neg_zero]
  · intro hz
    have hz0 : z.2 = 0 := hz
    refine ⟨back z, ?_, chart_back z⟩
    change 4 * (back z).val 0 = 1 - (back z).val 1 ^ 2
    unfold back
    rw [pt_val_zero, pt_val_one, hz0, neg_zero, Real.exp_zero]
    ring

end Skein.StripCorner
