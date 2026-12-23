/-
The figure of a cut diagram away from the coupons: below upright tails and above all tails.
-/
import Canon.Lemmas.RibbonGraph.Tail.CutFigure
import Canon.Lemmas.RibbonGraph.Tail.RaiseSystem
import Canon.Lemmas.RibbonGraph.Tail.Small

/-!
# The figure of a cut diagram at heights without coupons

The ribbons of a diagram cut along a system of tails are the ribbons of the diagram and the
spliced curves of the legs (`RibbonGraphB.Diagram.TailSystem.figure_cutDiagram`). For a system
of descending tails, this file describes the spliced curves at the heights that the squares of
the coupons do not reach.

* Above the squares of the coupons there is no point of a spliced curve: the ribbons of the cut
  diagram are there the ribbons of the diagram
  (`RibbonGraphB.Diagram.TailSystem.mem_figure_cutDiagram_iff_of_le_height`).
* Below the squares of the coupons, if the bands are there the vertical strips over the centre
  line, the spliced curve of a leg is the vertical line over the foot of the leg
  (`RibbonGraphB.Diagram.TailSystem.mem_spliceFigure_iff_of_height_le`); so if the ribbons of
  the diagram are vertical there, the ribbons of the cut diagram are the vertical ribbons over
  its bottom (`RibbonGraphB.Diagram.TailSystem.mem_figure_cutDiagram_iff_mem_cylinder`). The
  raised tails of a diagram retracted to the upper half of the cube are of this kind up to a
  height above the middle height (`RibbonGraphB.Diagram.TailSystem.IsRaise.exists_upright`).

In both cases the first piece of a spliced curve, where the ribbon of the leg passes to its
continuation, has to be at these heights; for small splicing widths it is as near to the square
of the coupon as one likes (`RibbonGraphB.Diagram.TailSystem.eventually_lt_height_splice`,
`RibbonGraphB.Diagram.TailSystem.eventually_height_splice_lt`).
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The height of a point of space differs from the height of another point by at most their
distance. -/
theorem abs_height_sub_le (p q : ℝ × ℝ × ℝ) : |p.2.2 - q.2.2| ≤ dist p q := by
  rw [← Real.dist_eq]
  exact (le_max_right _ _).trans (le_max_right _ _)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} (T : D.Tail c)

/-- Along a column of the band of a descending tail, the height in the cube increases strictly
with the second coordinate of the chart. -/
theorem IsMonotone.height_lt {T : D.Tail c} (hm : T.IsMonotone) {x y y' : ℝ}
    (hx : x ∈ Icc (T.column - T.halfWidth) (T.column + T.halfWidth)) (hy : -T.depth ≤ y)
    (hyy' : y < y') (hy' : y' ≤ 0) : (T.chart (x, y)).2.2 < (T.chart (x, y')).2.2 := by
  have hder : ∀ t, HasDerivAt (fun t => (T.chart (x, t)).2.2)
      (fderiv ℝ T.chart (x, t) (0, 1)).2.2 t := by
    intro t
    have h1 : HasFDerivAt T.chart (fderiv ℝ T.chart (x, t)) (x, t) :=
      (T.chart_contDiff.differentiable (by simp) _).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
        (h1.comp_hasDerivAt t h2)
  have hmono : StrictMonoOn (fun t => (T.chart (x, t)).2.2) (Icc (-T.depth) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hder t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hder t).deriv]
    exact hm (x, t) ⟨hx, ht.1.le, ht.2.le⟩
  exact hmono ⟨hy, by linarith⟩ ⟨by linarith, hy'⟩ hyy'

/-- Along a column of the band of a descending tail, the height in the cube increases with the
second coordinate of the chart. -/
theorem IsMonotone.height_le {T : D.Tail c} (hm : T.IsMonotone) {x y y' : ℝ}
    (hx : x ∈ Icc (T.column - T.halfWidth) (T.column + T.halfWidth)) (hy : -T.depth ≤ y)
    (hyy' : y ≤ y') (hy' : y' ≤ 0) : (T.chart (x, y)).2.2 ≤ (T.chart (x, y')).2.2 := by
  rcases hyy'.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (hm.height_lt hx hy h hy').le

variable {y₁ : ℝ}

/-- Where the chart of a tail is a vertical strip over the centre line, its derivative has no
component in the first coordinate direction, and its component in the second coordinate
direction is the first coordinate of the vector of the plane. -/
theorem fderiv_chart_of_upright
    (hv : ∀ q : ℝ × ℝ, q.2 < y₁ → (T.chart q).1 = 1 / 2 ∧ (T.chart q).2.1 = T.shift + q.1)
    {q : ℝ × ℝ} (hq : q.2 < y₁) (v : ℝ × ℝ) :
    (fderiv ℝ T.chart q v).1 = 0 ∧ (fderiv ℝ T.chart q v).2.1 = v.1 := by
  have hopen : IsOpen {q : ℝ × ℝ | q.2 < y₁} := isOpen_lt continuous_snd continuous_const
  have hF : HasFDerivAt T.chart (fderiv ℝ T.chart q) q :=
    (T.chart_contDiff.differentiable (by simp) _).hasFDerivAt
  have h1 : HasFDerivAt (fun q => (T.chart q).1)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (fderiv ℝ T.chart q)) q :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp q hF
  have h1' : HasFDerivAt (fun q => (T.chart q).1) (0 : ℝ × ℝ →L[ℝ] ℝ) q := by
    refine (hasFDerivAt_const (1 / 2 : ℝ) q).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hq] with q' hq'
    exact (hv q' hq').1
  have h2 : HasFDerivAt (fun q => (T.chart q).2.1)
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
        (fderiv ℝ T.chart q)) q :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp q hF
  have h2' : HasFDerivAt (fun q => (T.chart q).2.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    refine ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_add T.shift).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hq] with q' hq'
    exact (hv q' hq').2
  have e1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (h1.unique h1')
  have e2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (h2.unique h2')
  exact ⟨by simpa using e1, by simpa using e2⟩

/-- Where the chart of a tail is a vertical strip over the centre line, its derivative in the
second coordinate direction of the plane is vertical. -/
theorem fderiv_chart_snd_of_upright
    (hv : ∀ q : ℝ × ℝ, q.2 < y₁ → (T.chart q).1 = 1 / 2 ∧ (T.chart q).2.1 = T.shift + q.1)
    {q : ℝ × ℝ} (hq : q.2 < y₁) :
    fderiv ℝ T.chart q (0, 1) = (0, 0, (fderiv ℝ T.chart q (0, 1)).2.2) := by
  obtain ⟨h1, h2⟩ := T.fderiv_chart_of_upright hv hq (0, 1)
  exact Prod.ext h1 (Prod.ext h2 rfl)

/-- Where the chart of a tail is a vertical strip over the centre line, its normal vector is a
multiple of the first coordinate direction, by the vertical speed of the chart. -/
theorem chartNormal_of_upright
    (hv : ∀ q : ℝ × ℝ, q.2 < y₁ → (T.chart q).1 = 1 / 2 ∧ (T.chart q).2.1 = T.shift + q.1)
    {q : ℝ × ℝ} (hq : q.2 < y₁) :
    chartNormal T.chart q = ((fderiv ℝ T.chart q (0, 1)).2.2, 0, 0) := by
  obtain ⟨a1, a2⟩ := T.fderiv_chart_of_upright hv hq (1, 0)
  obtain ⟨b1, b2⟩ := T.fderiv_chart_of_upright hv hq (0, 1)
  simp only at a2 b2
  simp only [chartNormal, cross3, a1, a2, b1, b2]
  ext <;> simp

end Tail

/-- The direction in which the ribbon of a leg passes the bottom face at its foot is opposite to
the direction in which the spliced curve of the leg is run. -/
theorem outward_upward_legEnd (D : Diagram A B) (ℓ : D.graph.Leg) :
    outward (D.graph.upward (D.graph.legEnd ℓ) false) =
      -(outward (D.graph.dir (D.graph.legEnd ℓ).1) * outward (D.graph.legEnd ℓ).2) := by
  have h := outward_dir_mul_outward_upward D.graph (D.graph.legEnd ℓ).1 (D.graph.legEnd ℓ).2 false
  have hd := outward_mul_self (D.graph.dir (D.graph.legEnd ℓ).1)
  have hf : outward false = -1 := by simp [outward]
  rw [hf] at h
  calc outward (D.graph.upward (D.graph.legEnd ℓ) false)
      = outward (D.graph.dir (D.graph.legEnd ℓ).1) * (outward (D.graph.dir (D.graph.legEnd ℓ).1) *
          outward (D.graph.upward ((D.graph.legEnd ℓ).1, (D.graph.legEnd ℓ).2) false)) := by
        rw [← mul_assoc, hd, one_mul]
    _ = -(outward (D.graph.dir (D.graph.legEnd ℓ).1) * outward (D.graph.legEnd ℓ).2) := by
        rw [h]; ring

namespace TailSystem

variable (τ : D.TailSystem) {δ η : ℝ}

/-- The continuation of a leg crosses the bottom base of the square at a time that is not
negative. -/
theorem legTime_sub_depth_nonneg (ℓ : D.graph.Leg) :
    0 ≤ τ.legTime ℓ - (τ ℓ.coupon).depth := by
  obtain ⟨c, top, i⟩ := ℓ
  cases top
  · have := τ.le_turnHeight i
    have hd := (τ c).turnSize_pos
    simp only [legTime, Bool.false_eq_true, if_false]
    linarith
  · simp only [legTime, if_true]
    linarith

/-- **The spliced curve of a leg on an upright part of the band.** After the splicing, where the
continuation of the leg runs down a part of the band on which the chart is a vertical strip over
the centre line, the spliced curve is the column of the leg in the chart, its velocity points
down, and its framing is a multiple of the first coordinate direction, both by the vertical
speed of the chart. -/
theorem splice_of_upright (hδ : 0 < δ) (ℓ : D.graph.Leg) {y₁ : ℝ} (hy₁ : y₁ ≤ 0)
    (hv : ∀ q : ℝ × ℝ, q.2 < y₁ → ((τ ℓ.coupon).chart q).1 = 1 / 2 ∧
      ((τ ℓ.coupon).chart q).2.1 = (τ ℓ.coupon).shift + q.1)
    {t : ℝ} (ht : 2 * δ < t)
    (hy : τ.legTime ℓ - (τ ℓ.coupon).depth - τ.legSpeed ℓ * t < y₁) :
    τ.splice δ ℓ t = (τ ℓ.coupon).chart
        (τ.legColumn ℓ, τ.legTime ℓ - (τ ℓ.coupon).depth - τ.legSpeed ℓ * t) ∧
      deriv (τ.splice δ ℓ) t = (0, 0, -(τ.legSpeed ℓ * (fderiv ℝ (τ ℓ.coupon).chart
        (τ.legColumn ℓ, τ.legTime ℓ - (τ ℓ.coupon).depth - τ.legSpeed ℓ * t) (0, 1)).2.2)) ∧
      τ.spliceFrame δ ℓ t = ((fderiv ℝ (τ ℓ.coupon).chart
        (τ.legColumn ℓ, τ.legTime ℓ - (τ ℓ.coupon).depth - τ.legSpeed ℓ * t) (0, 1)).2.2,
          0, 0) := by
  have hs : τ.legTime ℓ - (τ ℓ.coupon).depth < τ.legSpeed ℓ * t := by linarith
  have hcurve := τ.legCurve_of_ge ℓ hs.le
  refine ⟨?_, ?_, ?_⟩
  · rw [τ.splice_of_ge hδ ℓ ht.le, cont, hcurve]
  · have hev : τ.legCurve ℓ =ᶠ[𝓝 (τ.legSpeed ℓ * t)] fun s =>
        (τ.legColumn ℓ, τ.legTime ℓ - (τ ℓ.coupon).depth - s) := by
      filter_upwards [Ioi_mem_nhds hs] with s hs'
      exact τ.legCurve_of_ge ℓ (mem_Ioi.1 hs').le
    have hd : HasDerivAt (fun s : ℝ => (τ.legColumn ℓ, τ.legTime ℓ - (τ ℓ.coupon).depth - s))
        ((0 : ℝ), (-1 : ℝ)) (τ.legSpeed ℓ * t) :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).const_sub _)
    have e : τ.legSpeed ℓ • ((0 : ℝ), (-1 : ℝ)) = (-τ.legSpeed ℓ) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [τ.deriv_splice_of_gt hδ ℓ ht, (τ.hasDerivAt_cont ℓ t).deriv, hev.deriv_eq, hd.deriv,
      hcurve, e, map_smul, (τ ℓ.coupon).fderiv_chart_snd_of_upright hv hy]
    ext <;> simp
  · rw [τ.spliceFrame_of_ge hδ ℓ ht.le, contFrame, hcurve,
      (τ ℓ.coupon).chartNormal_of_upright hv hy]

variable {τ}

/-- A point of the spliced curve of a leg of a descending tail that lies below the squares of
the coupon, below the first piece of the spliced curve and below a level row of the band, is a
point of the continuation of the leg below that row. -/
theorem lt_of_height_splice_le (hδ : 0 < δ) (ℓ : D.graph.Leg) (hm : (τ ℓ.coupon).IsMonotone)
    {y₁ H : ℝ} (hy₁ : y₁ ∈ Icc (-(τ ℓ.coupon).depth) 0)
    (hH : H < ((τ ℓ.coupon).chart (τ.legColumn ℓ, y₁)).2.2)
    (hsq : ∀ q ∈ unitSquare, H < (D.plaque ℓ.coupon q).2.2)
    (hsp : ∀ t ∈ Ioc 0 (2 * δ), H < (τ.splice δ ℓ t).2.2)
    {t : ℝ} (ht : t ∈ Ioc 0 (τ.lead ℓ)) (hz : (τ.splice δ ℓ t).2.2 ≤ H) :
    2 * δ < t ∧ τ.legTime ℓ - (τ ℓ.coupon).depth - τ.legSpeed ℓ * t < y₁ := by
  have h2δ : 2 * δ < t := by
    by_contra hcon
    exact absurd (hsp t ⟨ht.1, not_lt.1 hcon⟩) (not_lt.2 hz)
  refine ⟨h2δ, ?_⟩
  have hmem := τ.legSpeed_mul_mem ℓ ⟨ht.1.le, ht.2⟩
  have hcol := τ.legColumn_mem ℓ
  rw [τ.splice_of_ge hδ ℓ h2δ.le, cont] at hz
  rcases le_or_gt (τ.legSpeed ℓ * t) (τ.legTime ℓ - (τ ℓ.coupon).depth) with h | h
  · have hq := τ.legCurve_mem_unitSquare ℓ hmem.1 h
    rw [(τ ℓ.coupon).chart_eq_plaque hq] at hz
    exact absurd (hsq _ hq) (not_lt.2 hz)
  · rw [τ.legCurve_of_ge ℓ h.le] at hz
    by_contra hcon
    have := hm.height_le ⟨hcol.1.le, hcol.2.le⟩ hy₁.1 (not_lt.1 hcon) (by linarith)
    linarith

/-- **Above the squares of the coupon there is no point of the spliced curve of a leg of a
descending tail**, if its first piece lies below that height. -/
theorem height_lt_of_mem_spliceFigure (hδ : 0 < δ) (ℓ : D.graph.Leg)
    (hm : (τ ℓ.coupon).IsMonotone) {h : ℝ}
    (hsq : ∀ q ∈ unitSquare, (D.plaque ℓ.coupon q).2.2 < h)
    (hsp : ∀ t ∈ Ioc 0 (2 * δ), (τ.splice δ ℓ t).2.2 < h)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ τ.spliceFigure δ ℓ) :
    z.1.2.2 < h := by
  obtain ⟨t, ht, hzt⟩ := exists_of_mem_spliceFigure hz
  rw [hzt]
  rcases le_or_gt t (2 * δ) with h2 | h2
  · exact hsp t ⟨ht.1, h2⟩
  have hmem := τ.legSpeed_mul_mem ℓ ⟨ht.1.le, ht.2⟩
  have hcol := τ.legColumn_mem ℓ
  have hcol' := τ.legColumn_mem_Ioo ℓ
  rw [τ.splice_of_ge hδ ℓ h2.le, cont]
  rcases le_or_gt (τ.legSpeed ℓ * t) (τ.legTime ℓ - (τ ℓ.coupon).depth) with hs | hs
  · have hq := τ.legCurve_mem_unitSquare ℓ hmem.1 hs
    rw [(τ ℓ.coupon).chart_eq_plaque hq]
    exact hsq _ hq
  · rw [τ.legCurve_of_ge ℓ hs.le]
    have h0 : (τ.legColumn ℓ, (0 : ℝ)) ∈ unitSquare :=
      ⟨⟨hcol'.1.le, hcol'.2.le⟩, ⟨le_rfl, zero_le_one⟩⟩
    have h1 := hm.height_le ⟨hcol.1.le, hcol.2.le⟩
      (y := τ.legTime ℓ - (τ ℓ.coupon).depth - τ.legSpeed ℓ * t) (y' := 0)
      (by linarith [hmem.2]) (by linarith) le_rfl
    have h2 := hsq _ h0
    rw [← (τ ℓ.coupon).chart_eq_plaque h0] at h2
    exact lt_of_le_of_lt h1 h2

/-- **Below upright tails the spliced curve of a leg is the vertical line over its foot.** Let
the tail of the coupon of a leg descend, and let its chart be a vertical strip over the centre
line below a level row of the band. Then below a height `H` that lies below that row, below the
square of the coupon and below the first piece of the spliced curve, the points of the spliced
curve of the leg, with their directions and colour, are those of the vertical line over the foot
of the leg from the bottom face on, directed, framed and coloured as the foot. -/
theorem mem_spliceFigure_iff_of_height_le (hf : τ.IsFine δ η) (ℓ : D.graph.Leg)
    (hm : (τ ℓ.coupon).IsMonotone) {y₁ H : ℝ} (hy₁ : y₁ ∈ Icc (-(τ ℓ.coupon).depth) 0)
    (hv : ∀ q : ℝ × ℝ, q.2 < y₁ → ((τ ℓ.coupon).chart q).1 = 1 / 2 ∧
      ((τ ℓ.coupon).chart q).2.1 = (τ ℓ.coupon).shift + q.1)
    (hH : H < ((τ ℓ.coupon).chart (τ.legColumn ℓ, y₁)).2.2)
    (hsq : ∀ q ∈ unitSquare, H < (D.plaque ℓ.coupon q).2.2)
    (hsp : ∀ t ∈ Ioc 0 (2 * δ), H < (τ.splice δ ℓ t).2.2)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z.1.2.2 ≤ H) :
    z ∈ τ.spliceFigure δ ℓ ↔ 0 ≤ z.1.2.2 ∧ ∃ x > (0 : ℝ), ∃ y > (0 : ℝ),
      z.1.1 = (τ.foot ℓ).1.1 ∧ z.1.2.1 = (τ.foot ℓ).1.2 ∧ z.2.1.1 = 0 ∧ z.2.1.2.1 = 0 ∧
      z.2.1.2.2 = x * outward (τ.foot ℓ).2.2.2 ∧ z.2.2.1.1 = y * (τ.foot ℓ).2.1.1 ∧
      z.2.2.1.2.1 = y * (τ.foot ℓ).2.1.2 ∧ z.2.2.2 = (τ.foot ℓ).2.2.1 := by
  have hδ := hf.pos
  have hsp0 := τ.legSpeed_pos ℓ
  have hcol := τ.legColumn_mem ℓ
  have hdL := τ.legTime_sub_depth_nonneg ℓ
  have hout := D.outward_upward_legEnd ℓ
  have hg0 : ((τ ℓ.coupon).chart (τ.legColumn ℓ, -(τ ℓ.coupon).depth)).2.2 = 0 := by
    rw [(τ ℓ.coupon).chart_foot _ (by
      show -(τ ℓ.coupon).depth < (τ ℓ.coupon).margin - (τ ℓ.coupon).depth
      linarith [(τ ℓ.coupon).margin_pos])]
    simp
  constructor
  · rintro ⟨t, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨h2δ, hy⟩ := lt_of_height_splice_le hδ ℓ hm hy₁ hH hsq hsp ht hz
    obtain ⟨e1, e2, e3⟩ := τ.splice_of_upright hδ ℓ hy₁.2 hv h2δ hy
    have hmem := τ.legSpeed_mul_mem ℓ ⟨ht.1.le, ht.2⟩
    have hband : (τ.legColumn ℓ, τ.legTime ℓ - (τ ℓ.coupon).depth - τ.legSpeed ℓ * t) ∈
        (τ ℓ.coupon).band :=
      ⟨⟨hcol.1.le, hcol.2.le⟩, ⟨by simp only; linarith [hmem.2], by simp only; linarith [hy₁.2]⟩⟩
    have hg := hm _ hband
    obtain ⟨v1, v2⟩ := hv (τ.legColumn ℓ,
      τ.legTime ℓ - (τ ℓ.coupon).depth - τ.legSpeed ℓ * t) hy
    simp only at v2
    refine ⟨?_, a * (τ.legSpeed ℓ * (fderiv ℝ (τ ℓ.coupon).chart (τ.legColumn ℓ,
      τ.legTime ℓ - (τ ℓ.coupon).depth - τ.legSpeed ℓ * t) (0, 1)).2.2),
      mul_pos ha (mul_pos hsp0 hg), b * (fderiv ℝ (τ ℓ.coupon).chart (τ.legColumn ℓ,
      τ.legTime ℓ - (τ ℓ.coupon).depth - τ.legSpeed ℓ * t) (0, 1)).2.2, mul_pos hb hg, ?_⟩
    · show 0 ≤ (τ.splice δ ℓ t).2.2
      rw [e1, ← hg0]
      exact hm.height_le ⟨hcol.1.le, hcol.2.le⟩ le_rfl (by linarith [hmem.2])
        (by linarith [hy₁.2])
    · simp only [e1, e2, e3, v1, v2, foot, hout]
      refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · simp
      · simp
      · simp only [Prod.smul_mk, smul_eq_mul]
        ring
      · simp
      · simp
  · rintro ⟨h0, x, hx, y, hy, e1, e2, e3, e4, e5, e6, e7, e8⟩
    have hcont : Continuous fun s : ℝ => ((τ ℓ.coupon).chart (τ.legColumn ℓ, s)).2.2 :=
      (((τ ℓ.coupon).chart_contDiff.continuous.comp
        (Continuous.prodMk continuous_const continuous_id)).snd).snd
    obtain ⟨yy, hyy, hgy⟩ : ∃ yy ∈ Icc (-(τ ℓ.coupon).depth) y₁,
        ((τ ℓ.coupon).chart (τ.legColumn ℓ, yy)).2.2 = z.1.2.2 :=
      intermediate_value_Icc hy₁.1 hcont.continuousOn ⟨by rw [hg0]; exact h0, by linarith⟩
    have hyy1 : yy < y₁ := by
      refine lt_of_le_of_ne hyy.2 ?_
      rintro rfl
      linarith
    obtain ⟨t, ht⟩ : ∃ t, t = (τ.legTime ℓ - (τ ℓ.coupon).depth - yy) / τ.legSpeed ℓ := ⟨_, rfl⟩
    have hst : τ.legSpeed ℓ * t = τ.legTime ℓ - (τ ℓ.coupon).depth - yy := by
      rw [ht, mul_div_cancel₀ _ hsp0.ne']
    have hyt : τ.legTime ℓ - (τ ℓ.coupon).depth - τ.legSpeed ℓ * t = yy := by rw [hst]; ring
    have ht0 : 0 < t := by
      rw [ht]
      exact div_pos (by linarith [hy₁.2]) hsp0
    have htl : t ≤ τ.lead ℓ := by
      rw [ht, lead]
      exact div_le_div_of_nonneg_right (by linarith [hyy.1]) hsp0.le
    have h2δ : 2 * δ < t := by
      by_contra hcon
      have hcon := not_lt.1 hcon
      have h2l : 2 * δ < τ.lead ℓ := hf.lt.trans_le (hf.le_lead ℓ)
      have hmem := τ.legSpeed_mul_mem ℓ (t := 2 * δ) ⟨by linarith, h2l.le⟩
      have hle : τ.legSpeed ℓ * t ≤ τ.legSpeed ℓ * (2 * δ) :=
        mul_le_mul_of_nonneg_left hcon hsp0.le
      have h1 := hsp (2 * δ) ⟨by linarith, le_rfl⟩
      rw [τ.splice_of_ge hδ ℓ le_rfl, cont,
        τ.legCurve_of_ge ℓ (by linarith [hy₁.2] :
          τ.legTime ℓ - (τ ℓ.coupon).depth ≤ τ.legSpeed ℓ * (2 * δ))] at h1
      have h2 := hm.height_le ⟨hcol.1.le, hcol.2.le⟩
        (y := τ.legTime ℓ - (τ ℓ.coupon).depth - τ.legSpeed ℓ * (2 * δ)) (y' := yy)
        (by linarith [hmem.2]) (by linarith) (by linarith [hy₁.2])
      linarith
    obtain ⟨s1, s2, s3⟩ := τ.splice_of_upright hδ ℓ hy₁.2 hv h2δ (by rw [hyt]; exact hyy1)
    rw [hyt] at s1 s2 s3
    have hband : (τ.legColumn ℓ, yy) ∈ (τ ℓ.coupon).band :=
      ⟨⟨hcol.1.le, hcol.2.le⟩, ⟨hyy.1, by simp only; linarith [hy₁.2]⟩⟩
    have hg := hm _ hband
    obtain ⟨v1, v2⟩ := hv (τ.legColumn ℓ, yy) hyy1
    simp only at v2
    have hne : (fderiv ℝ (τ ℓ.coupon).chart (τ.legColumn ℓ, yy) (0, 1)).2.2 ≠ 0 := hg.ne'
    refine ⟨t, ⟨ht0, htl⟩, x / (τ.legSpeed ℓ *
      (fderiv ℝ (τ ℓ.coupon).chart (τ.legColumn ℓ, yy) (0, 1)).2.2),
      div_pos hx (mul_pos hsp0 hg),
      y / (fderiv ℝ (τ ℓ.coupon).chart (τ.legColumn ℓ, yy) (0, 1)).2.2, div_pos hy hg,
      -z.2.2.1.2.2 / (τ.legSpeed ℓ *
        (fderiv ℝ (τ ℓ.coupon).chart (τ.legColumn ℓ, yy) (0, 1)).2.2), ?_⟩
    rw [s1, s2, s3]
    simp only [foot, hout] at e1 e2 e5 e6 e7 e8
    refine Prod.ext (Prod.ext (e1.trans v1.symm) (Prod.ext (e2.trans v2.symm) hgy.symm))
      (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) e8))
    · simp [e3]
    · simp [e4]
    · simp only [Prod.smul_mk, smul_eq_mul, e5]
      field_simp
    · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, e6]
      field_simp
      ring
    · simp [e7]
    · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
      field_simp
      ring

/-! ### The ribbons of the cut diagram -/

/-- **Above the squares of the coupons the ribbons of a diagram cut along descending tails are
the ribbons of the diagram**, if the first pieces of the spliced curves lie below that
height. -/
theorem mem_figure_cutDiagram_iff_of_le_height (hτ : τ.IsSeparated) (hf : τ.IsFine δ η)
    (A' : Boundary C) (hA' : A'.pts = A.pts ∪ τ.feet) (hm : ∀ c, (τ c).IsMonotone) {h : ℝ}
    (hsq : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 < h)
    (hsp : ∀ ℓ, ∀ t ∈ Ioc 0 (2 * δ), (τ.splice δ ℓ t).2.2 < h)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : h ≤ z.1.2.2) :
    z ∈ (τ.cutDiagram hτ hf A' hA').figure.1 ↔ z ∈ D.figure.1 := by
  rw [figure_cutDiagram]
  refine ⟨fun hmem => hmem.resolve_right fun hmem' => ?_, Or.inl⟩
  obtain ⟨ℓ, hℓ⟩ := mem_iUnion.1 hmem'
  exact absurd (height_lt_of_mem_spliceFigure hf.pos ℓ (hm _) (hsq _) (hsp ℓ) hℓ) (not_lt.2 hz)

/-- **Below upright tails the ribbons of a cut diagram are the vertical ribbons over its
bottom.** Let the tails descend, and let the chart of every tail be a vertical strip over the
centre line below a level row of its band. Let `H` be a height below these rows, below the
squares of the coupons and below the first pieces of the spliced curves, up to which the ribbons
of the diagram are the vertical ribbons over its bottom. Then up to the height `H` the ribbons
of the cut diagram are the vertical ribbons over its bottom: over the bottom of the diagram and
over the feet of the tails. -/
theorem mem_figure_cutDiagram_iff_mem_cylinder (hτ : τ.IsSeparated) (hf : τ.IsFine δ η)
    (A' : Boundary C) (hA' : A'.pts = A.pts ∪ τ.feet) (hm : ∀ c, (τ c).IsMonotone) {H : ℝ}
    (hH1 : H ≤ 1) (hD : ∀ z, z.1.2.2 ≤ H → (z ∈ D.figure.1 ↔ z ∈ A.cylinder.1))
    (hup : ∀ c, ∃ y₁ ∈ Icc (-(τ c).depth) 0,
      (∀ q : ℝ × ℝ, q.2 < y₁ →
        ((τ c).chart q).1 = 1 / 2 ∧ ((τ c).chart q).2.1 = (τ c).shift + q.1) ∧
      ∀ x ∈ Icc ((τ c).column - (τ c).halfWidth) ((τ c).column + (τ c).halfWidth),
        H < ((τ c).chart (x, y₁)).2.2)
    (hsq : ∀ c, ∀ q ∈ unitSquare, H < (D.plaque c q).2.2)
    (hsp : ∀ ℓ, ∀ t ∈ Ioc 0 (2 * δ), H < (τ.splice δ ℓ t).2.2)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z.1.2.2 ≤ H) :
    z ∈ (τ.cutDiagram hτ hf A' hA').figure.1 ↔ z ∈ A'.cylinder.1 := by
  have key : ∀ ℓ : D.graph.Leg, z ∈ τ.spliceFigure δ ℓ ↔ 0 ≤ z.1.2.2 ∧ ∃ x > (0 : ℝ),
      ∃ y > (0 : ℝ), z.1.1 = (τ.foot ℓ).1.1 ∧ z.1.2.1 = (τ.foot ℓ).1.2 ∧ z.2.1.1 = 0 ∧
      z.2.1.2.1 = 0 ∧ z.2.1.2.2 = x * outward (τ.foot ℓ).2.2.2 ∧
      z.2.2.1.1 = y * (τ.foot ℓ).2.1.1 ∧ z.2.2.1.2.1 = y * (τ.foot ℓ).2.1.2 ∧
      z.2.2.2 = (τ.foot ℓ).2.2.1 := by
    intro ℓ
    obtain ⟨y₁, hy₁, hv, hrow⟩ := hup ℓ.coupon
    have hcol := τ.legColumn_mem ℓ
    exact mem_spliceFigure_iff_of_height_le hf ℓ (hm _) hy₁ hv
      (hrow _ ⟨hcol.1.le, hcol.2.le⟩) (hsq _) (hsp ℓ) hz
  rw [figure_cutDiagram, A'.mem_cylinder_iff]
  constructor
  · rintro (hmem | hmem)
    · obtain ⟨hI, a, ha, hrest⟩ := (A.mem_cylinder_iff z).1 ((hD z hz).1 hmem)
      exact ⟨hI, a, hA' ▸ Or.inl ha, hrest⟩
    · obtain ⟨ℓ, hℓ⟩ := mem_iUnion.1 hmem
      obtain ⟨h0, hrest⟩ := (key ℓ).1 hℓ
      exact ⟨⟨h0, hz.trans hH1⟩, τ.foot ℓ, hA' ▸ Or.inr ⟨ℓ, rfl⟩, hrest⟩
  · rintro ⟨hI, a, ha, hrest⟩
    rw [hA'] at ha
    rcases ha with ha | ⟨ℓ, rfl⟩
    · exact Or.inl ((hD z hz).2 ((A.mem_cylinder_iff z).2 ⟨hI, a, ha, hrest⟩))
    · exact Or.inr (mem_iUnion.2 ⟨ℓ, (key ℓ).2 ⟨hI.1, hrest⟩⟩)

/-! ### The first pieces of the spliced curves -/

/-- For small splicing widths the first pieces of the spliced curves of the legs lie above a
height that lies below the squares of the coupons. -/
theorem eventually_lt_height_splice (τ : D.TailSystem) {H : ℝ}
    (hsq : ∀ c, ∀ q ∈ unitSquare, H < (D.plaque c q).2.2) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ℓ, ∀ t ∈ Ioc 0 (2 * δ), H < (τ.splice δ ℓ t).2.2 := by
  refine eventually_all.2 fun ℓ => ?_
  have hpos : 0 < (D.legPath ℓ 0).2.2 - H := by
    rw [D.legPath_zero, D.strand_legEnd]
    linarith [hsq ℓ.coupon _ (D.legBase_mem_unitSquare ℓ)]
  filter_upwards [τ.eventually_dist_splice_lt ℓ hpos] with δ hδ t ht
  have h1 := (abs_height_sub_le _ _).trans_lt (hδ τ t ⟨ht.1.le, ht.2⟩)
  linarith [(abs_lt.1 h1).1]

/-- For small splicing widths the first pieces of the spliced curves of the legs lie below a
height that lies above the squares of the coupons. -/
theorem eventually_height_splice_lt (τ : D.TailSystem) {h : ℝ}
    (hsq : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 < h) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ℓ, ∀ t ∈ Ioc 0 (2 * δ), (τ.splice δ ℓ t).2.2 < h := by
  refine eventually_all.2 fun ℓ => ?_
  have hpos : 0 < h - (D.legPath ℓ 0).2.2 := by
    rw [D.legPath_zero, D.strand_legEnd]
    linarith [hsq ℓ.coupon _ (D.legBase_mem_unitSquare ℓ)]
  filter_upwards [τ.eventually_dist_splice_lt ℓ hpos] with δ hδ t ht
  have h1 := (abs_height_sub_le _ _).trans_lt (hδ τ t ⟨ht.1.le, ht.2⟩)
  linarith [(abs_lt.1 h1).2]

/-! ### Raised tails -/

variable {A₁ B₁ : Boundary C} {D₁ : Diagram A₁ B₁}

/-- **Raised tails are upright up to a height above the middle height**: for some `ε > 0`, the
chart of every raised tail is a vertical strip over the centre line below a row of its band
that lies at the height `1 / 2 + ε`. -/
theorem IsRaise.exists_upright {τ₁ : D₁.TailSystem}
    {ι : Fin D.graph.coupons ≃ Fin D₁.graph.coupons} (h : τ₁.IsRaise τ ι) :
    ∃ ε > 0, ∀ c₁, ∃ y₁ ∈ Icc (-(τ₁ c₁).depth) 0,
      (∀ q : ℝ × ℝ, q.2 < y₁ →
        ((τ₁ c₁).chart q).1 = 1 / 2 ∧ ((τ₁ c₁).chart q).2.1 = (τ₁ c₁).shift + q.1) ∧
      ∀ x : ℝ, ((τ₁ c₁).chart (x, y₁)).2.2 = 1 / 2 + ε := by
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c, ε ≤ (τ c).margin / 5 :=
    eventually_all.2 fun c =>
      (eventually_le_nhds (div_pos (τ c).margin_pos (by norm_num))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨ε, hle, hε⟩ := (key.and self_mem_nhdsWithin).exists
  refine ⟨ε, hε, fun c₁ => ?_⟩
  obtain ⟨c, rfl⟩ := ι.surjective c₁
  have hm := (τ c).margin_pos
  have hd := (τ c).margin_lt
  have hle' := hle c
  have hR : (τ c).raiseDepth = (1 + (τ c).depth + (τ c).margin / 5) / 2 := rfl
  have hch : ∀ q : ℝ × ℝ, q.2 ≤ 1 / 2 + ε - (τ c).raiseDepth →
      (τ₁ (ι c)).chart q = (1 / 2, (τ c).shift + q.1, q.2 + (τ c).raiseDepth) := by
    intro q hq
    rw [h.chart]
    exact (τ c).raiseChart_of_le (by linarith) (by linarith)
  refine ⟨1 / 2 + ε - (τ c).raiseDepth, ⟨by rw [h.depth]; linarith, by linarith⟩,
    fun q hq => ?_, fun x => ?_⟩
  · rw [hch q hq.le, h.shift]
    exact ⟨rfl, rfl⟩
  · rw [hch _ le_rfl]
    simp

end TailSystem

end Diagram

end RibbonGraphB

end
