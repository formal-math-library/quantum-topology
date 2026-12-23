/-
Straightening the rows of the bands of tails.
-/
import Canon.Lemmas.Analysis.LevelReparam
import Canon.Lemmas.Analysis.StraightChart
import Canon.Lemmas.RibbonGraph.TailIndep.FanClose
import Canon.Lemmas.RibbonGraph.TailIndep.Ruled

/-!
# Straightening the rows of the bands of tails

Let the chart of a tail measure the height in the cube below a row `b` near its middle column.
Below a row `a < b` the rows of the band can then be straightened about the middle column: the
row at the height `t` is magnified by the factor `1 / L t` about its point on the middle column,
for a smooth scale `L` with values in `[0, 1]` that is `1` from the row `a` on; where `L`
vanishes the row becomes a straight horizontal segment, and the tail is ruled there. The new
chart is the chart of a tail as long as the new band stays in the cube, which holds for narrow
bands.

For a system of tails that is clear for all narrower bands, the systems with straightened rows
are clear for all narrower bands as soon as the bands are narrow enough, uniformly in the
scales; so narrow bands can be made ruled below a row without changing the isotopy class of the
cut.

## Main definitions and results

* `RibbonGraphB.Diagram.Tail.axis`, `RibbonGraphB.Diagram.Tail.axisRow`: the middle column of
  the band of a tail and the directions of the rows there, as curves of the plane.
* `RibbonGraphB.Diagram.Tail.IsStraightening`: a scale that straightens the rows of a tail.
* `RibbonGraphB.Diagram.Tail.straighten`: the tail with straightened rows.
* `RibbonGraphB.Diagram.Tail.isRuled_straighten`: it is ruled where the scale vanishes.
* `RibbonGraphB.Diagram.TailSystem.IsFanClear.exists_straighten`: all sufficiently narrow
  bands of a clear system of tails whose charts measure the height below the rows `b c` can be
  made ruled below the rows `t₁ c`, keeping the system clear and the isotopy class of the cut.
-/

open CategoryTheory MonoidalCategory Set Filter RowRescale
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- If the height of a map into space is, near a point, the second coordinate plus a constant,
its derivative raises the height by the second coordinate. -/
theorem fderiv_apply_snd_snd_of_eventuallyEq {N : ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ} {d : ℝ}
    (hN : DifferentiableAt ℝ N q) (h : (fun q' => (N q').2.2) =ᶠ[𝓝 q] fun q' => q'.2 + d)
    (v : ℝ × ℝ) : (fderiv ℝ N q v).2.2 = v.2 := by
  rw [LevelReparam.fderiv_apply_snd_snd hN, h.fderiv_eq]
  have h1 : HasFDerivAt (fun q' : ℝ × ℝ => q'.2 + d) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd.add_const d
  rw [h1.fderiv]
  rfl

/-- The scale of the family that straightens the rows below the row `a`: it is `1` for
`s ≤ 0` and from the row `a` on, and for `s ≥ 1` it vanishes below the row `t₁`. -/
def straightenScale (t₁ a s t : ℝ) : ℝ :=
  1 - Real.smoothTransition s * (1 - Real.smoothTransition ((t - t₁) / (a - t₁)))

/-- The scale `straightenScale t₁ a s t` is a smooth function of `(s, t)`. -/
theorem contDiff_straightenScale (t₁ a : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => straightenScale t₁ a p.1 p.2 :=
  contDiff_const.sub ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_snd.sub contDiff_const).div_const _))))

/-- The scale `straightenScale t₁ a s t` lies in `[0, 1]`. -/
theorem straightenScale_mem_Icc (t₁ a s t : ℝ) : straightenScale t₁ a s t ∈ Icc (0 : ℝ) 1 := by
  have h1 := Real.smoothTransition.nonneg s
  have h2 := Real.smoothTransition.le_one s
  have h3 := Real.smoothTransition.nonneg ((t - t₁) / (a - t₁))
  have h4 := Real.smoothTransition.le_one ((t - t₁) / (a - t₁))
  unfold straightenScale
  constructor
  · nlinarith
  · nlinarith

/-- For `t₁ < a` the scale `straightenScale t₁ a s t` is `1` from the row `a` on. -/
theorem straightenScale_of_ge {t₁ a : ℝ} (h : t₁ < a) (s : ℝ) {t : ℝ} (ht : a ≤ t) :
    straightenScale t₁ a s t = 1 := by
  unfold straightenScale
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 h)).2 (by linarith))]
  ring

/-- For `s ≤ 0` the scale `straightenScale t₁ a s t` is `1`. -/
theorem straightenScale_of_nonpos (t₁ a : ℝ) {s : ℝ} (hs : s ≤ 0) (t : ℝ) :
    straightenScale t₁ a s t = 1 := by
  unfold straightenScale
  rw [Real.smoothTransition.zero_of_nonpos hs]
  ring

/-- For `t₁ < a` and `s ≥ 1` the scale `straightenScale t₁ a s t` vanishes up to the row `t₁`. -/
theorem straightenScale_of_le {t₁ a : ℝ} (h : t₁ < a) {s : ℝ} (hs : 1 ≤ s) {t : ℝ}
    (ht : t ≤ t₁) : straightenScale t₁ a s t = 0 := by
  unfold straightenScale
  rw [Real.smoothTransition.one_of_one_le hs, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 h).le)]
  ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} (T : D.Tail c)

/-- The axis of the band of a tail: the point of the plane under the point of the middle column
whose second coordinate in the chart is `z - depth`, as a function of `z`. Where the chart
measures the height in the cube, `z` is the height of this point. -/
def axis (z : ℝ) : ℝ × ℝ :=
  ((T.chart (T.column, z - T.depth)).1, (T.chart (T.column, z - T.depth)).2.1)

/-- The directions of the rows of the band of a tail at its axis: the horizontal part of the
derivative of the chart along the row at the point of the middle column whose second coordinate
in the chart is `z - depth`, as a function of `z`. -/
def axisRow (z : ℝ) : ℝ × ℝ :=
  ((fderiv ℝ T.chart (T.column, z - T.depth) (1, 0)).1,
    (fderiv ℝ T.chart (T.column, z - T.depth) (1, 0)).2.1)

/-- The axis of the band of a tail is a smooth curve. -/
theorem contDiff_axis : ContDiff ℝ ∞ T.axis := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ => T.chart (T.column, z - T.depth) :=
    T.chart_contDiff.comp (contDiff_const.prodMk (contDiff_id.sub contDiff_const))
  exact h1.fst.prodMk h1.snd.fst

/-- The directions of the rows at the axis of the band of a tail form a smooth curve. -/
theorem contDiff_axisRow : ContDiff ℝ ∞ T.axisRow := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ => fderiv ℝ T.chart (T.column, z - T.depth) (1, 0) :=
    ((T.chart_contDiff.fderiv_right (m := ∞) (by simp)).comp
      (contDiff_const.prodMk (contDiff_id.sub contDiff_const))).clm_apply contDiff_const
  exact h1.fst.prodMk h1.snd.fst

/-- The scale `L` straightens the rows of the tail below the row `a`: it is smooth with values
in `[0, 1]` and is `1` from the row `a` on, which lies below the part of the chart that is the
square of the coupon; near the middle column and below a row `b` above `a` the chart measures
the height in the cube; and the straightened band stays in the open cube. -/
structure IsStraightening (L : ℝ → ℝ) (a b : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ L
  mem_Icc : ∀ t, L t ∈ Icc (0 : ℝ) 1
  eq_one : ∀ t, a ≤ t → L t = 1
  lt : a < b
  le_neg_margin : a ≤ -T.margin
  level : ∃ ε, T.halfWidth < ε ∧ ∀ q : ℝ × ℝ, |q.1 - T.column| < ε → q.2 ≤ b →
    (T.chart q).2.2 = q.2 + T.depth
  mem_openCube : ∀ q ∈ T.band, -T.depth < q.2 → q.2 < a →
    straightChart T.chart T.column (L q.2) q ∈ openCube

/-- Near the foot the straightened rows are the rows of the chart, for every scale. -/
theorem straightChart_of_lt (l : ℝ) {q : ℝ × ℝ} (hq : q.2 < T.margin - T.depth) :
    straightChart T.chart T.column l q = T.chart q := by
  have h := straightChart_of_affine T.chart_contDiff T.column (t := q.2)
    (A := (1 / 2, T.shift, q.2 + T.depth)) (v := (0, 1, 0))
    (fun x => by
      rw [T.chart_foot (x, q.2) hq]
      ext <;> simp) l q.1
  exact h

/-- A point of the band stays in the band when it is moved towards the middle column. -/
theorem mem_band_of_scale {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ T.band) :
    (T.column + l * (q.1 - T.column), q.2) ∈ T.band := by
  have h1 : |l * (q.1 - T.column)| ≤ T.halfWidth := by
    rw [abs_mul, abs_of_nonneg hl.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl.2).trans
      (abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)
  have h2 := abs_le.1 h1
  exact ⟨⟨by simp only; linarith [h2.1], by simp only; linarith [h2.2]⟩, hq.2⟩

/-- Along the band the derivative of the chart along the rows does not vanish. -/
theorem fderiv_one_zero_ne_zero {q : ℝ × ℝ} (hq : q ∈ T.band) :
    fderiv ℝ T.chart q (1, 0) ≠ 0 := by
  intro h0
  have h1 := T.chart_immersion q (Or.inr hq) (h0.trans (map_zero _).symm)
  simpa using congrArg Prod.fst h1

namespace IsStraightening

variable {T} {L : ℝ → ℝ} {a b : ℝ} (h : T.IsStraightening L a b)

include h

/-- Near the middle column and below the row `b`, the straightened rows stay at their
heights, for all scales in `[0, 1]`. -/
theorem height : ∃ ε, T.halfWidth < ε ∧ ∀ l ∈ Icc (0 : ℝ) 1, ∀ q : ℝ × ℝ,
    |q.1 - T.column| < ε → q.2 ≤ b →
      (straightChart T.chart T.column l q).2.2 = q.2 + T.depth := by
  obtain ⟨ε, hε, hlev⟩ := h.level
  refine ⟨ε, hε, fun l hl q hq hqb => ?_⟩
  exact apply_straightChart_of_forall T.chart_contDiff
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    (t := q.2) (ε := ε) (h := q.2 + T.depth) (fun x hx => hlev (x, q.2) hx hqb) hl hq

/-- The chart of the tail with its rows straightened by the scales `L` is smooth. -/
theorem contDiff_chart : ContDiff ℝ ∞ fun q : ℝ × ℝ => straightChart T.chart T.column (L q.2) q :=
  contDiff_straightChart T.chart_contDiff T.column (h.contDiff.comp contDiff_snd) contDiff_id

/-- From the row `a` on, the chart with straightened rows is the chart of the tail. -/
theorem chart_of_ge {q : ℝ × ℝ} (hq : a ≤ q.2) :
    straightChart T.chart T.column (L q.2) q = T.chart q := by
  rw [h.eq_one _ hq, straightChart_one T.chart_contDiff]

/-- Near every point above the row `a`, the chart with straightened rows is the chart of the tail.
-/
theorem chart_eventuallyEq {q : ℝ × ℝ} (hq : a < q.2) :
    (fun q : ℝ × ℝ => straightChart T.chart T.column (L q.2) q) =ᶠ[𝓝 q] T.chart := by
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hq] with p hp
  exact h.chart_of_ge (le_of_lt hp)

/-- Below the row `a` the derivative of the straightened chart raises the height by the second
coordinate. -/
theorem fderiv_chart_height {q : ℝ × ℝ} (hq : q ∈ T.band) (hqa : q.2 ≤ a) (v : ℝ × ℝ) :
    (fderiv ℝ (fun q : ℝ × ℝ => straightChart T.chart T.column (L q.2) q) q v).2.2 = v.2 := by
  obtain ⟨ε, hε, hheight⟩ := h.height
  refine fderiv_apply_snd_snd_of_eventuallyEq (d := T.depth)
    ((h.contDiff_chart.differentiable (by simp)) q) ?_ v
  have ho : IsOpen {p : ℝ × ℝ | |p.1 - T.column| < ε ∧ p.2 < b} :=
    (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const))
      continuous_const).inter (isOpen_lt continuous_snd continuous_const)
  have hmem : q ∈ {p : ℝ × ℝ | |p.1 - T.column| < ε ∧ p.2 < b} :=
    ⟨lt_of_le_of_lt (abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩) hε,
      lt_of_le_of_lt hqa h.lt⟩
  filter_upwards [ho.mem_nhds hmem] with p hp
  exact hheight _ (h.mem_Icc p.2) p hp.1 hp.2.le

/-- The derivative of the straightened chart along a row is the derivative of the chart along
the row at the rescaled point. -/
theorem fderiv_chart_one_zero (q : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => straightChart T.chart T.column (L q.2) q) q (1, 0) =
      fderiv ℝ T.chart (T.column + L q.2 * (q.1 - T.column), q.2) (1, 0) :=
  fderiv_apply_one_zero (h := fun q : ℝ × ℝ => straightChart T.chart T.column (L q.2) q)
    ((h.contDiff_chart.differentiable (by simp)) (q.1, q.2))
    (hasDerivAt_straightChart T.chart_contDiff T.column (L q.2) q.1 q.2)

end IsStraightening

variable {T} {L : ℝ → ℝ} {a b : ℝ}

/-- The tail with the rows of its band straightened by the scale `L`: the columns, the width,
the depth and the foot of the tail are not changed. -/
def straighten (h : T.IsStraightening L a b) : D.Tail c where
  chart q := straightChart T.chart T.column (L q.2) q
  column := T.column
  halfWidth := T.halfWidth
  depth := T.depth
  shift := T.shift
  margin := T.margin
  chart_contDiff := h.contDiff_chart
  margin_pos := T.margin_pos
  margin_lt := T.margin_lt
  halfWidth_pos := T.halfWidth_pos
  column_pos := T.column_pos
  lt_column := T.lt_column
  column_lt := T.column_lt
  chart_eq q hq := by
    rw [h.chart_of_ge (by linarith [h.le_neg_margin])]
    exact T.chart_eq q hq
  chart_foot q hq := by
    rw [T.straightChart_of_lt _ hq]
    exact T.chart_foot q hq
  foot_pos := T.foot_pos
  foot_lt := T.foot_lt
  chart_immersion q hq := by
    rcases lt_or_ge a q.2 with hlt | hge
    · rw [(h.chart_eventuallyEq hlt).fderiv_eq]
      exact T.chart_immersion q hq
    · have hqb : q ∈ T.band := by
        rcases hq with hq | hq
        · have h0 : (0 : ℝ) ≤ q.2 := hq.2.1
          linarith [h.le_neg_margin, T.margin_pos]
        · exact hq
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h2 : v.2 = 0 := by
        rw [← h.fderiv_chart_height hqb hge v, hv]
        rfl
      have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) := by
        ext
        · simp
        · simp [h2]
      rw [e, map_smul, h.fderiv_chart_one_zero] at hv
      rcases smul_eq_zero.1 hv with h0 | h0
      · rw [e, h0, zero_smul]
      · exact absurd h0 (T.fderiv_one_zero_ne_zero (T.mem_band_of_scale (h.mem_Icc q.2) hqb))
  chart_mem_openCube q hq hq' := by
    rcases lt_or_ge q.2 a with hlt | hge
    · exact h.mem_openCube q hq hq' hlt
    · rw [h.chart_of_ge hge]
      exact T.chart_mem_openCube q hq hq'

section Straighten

variable (h : T.IsStraightening L a b)

/-- The chart of the straightened tail is the chart of the tail with its rows straightened by the
scales `L`. -/
@[simp] theorem straighten_chart (q : ℝ × ℝ) :
    (T.straighten h).chart q = straightChart T.chart T.column (L q.2) q := rfl

/-- The straightened tail has the middle column of the tail. -/
@[simp] theorem straighten_column : (T.straighten h).column = T.column := rfl

/-- The straightened tail has the half width of the tail. -/
@[simp] theorem straighten_halfWidth : (T.straighten h).halfWidth = T.halfWidth := rfl

/-- The straightened tail has the depth of the tail. -/
@[simp] theorem straighten_depth : (T.straighten h).depth = T.depth := rfl

/-- The straightened tail has the shift of the tail. -/
@[simp] theorem straighten_shift : (T.straighten h).shift = T.shift := rfl

/-- The straightened tail has the margin of the tail. -/
@[simp] theorem straighten_margin : (T.straighten h).margin = T.margin := rfl

/-- From the row `a` on the chart of the tail is not changed. -/
theorem straighten_chart_of_ge {q : ℝ × ℝ} (hq : a ≤ q.2) :
    (T.straighten h).chart q = T.chart q :=
  h.chart_of_ge hq

/-- The tail with straightened rows descends if the tail does. -/
theorem isMonotone_straighten (hT : T.IsMonotone) : (T.straighten h).IsMonotone := by
  intro q hq
  have hq' : q ∈ T.band := hq
  have e : (T.straighten h).chart = fun q : ℝ × ℝ => straightChart T.chart T.column (L q.2) q :=
    rfl
  rw [e]
  rcases lt_or_ge a q.2 with hlt | hge
  · rw [(h.chart_eventuallyEq hlt).fderiv_eq]
    exact hT q hq'
  · rw [h.fderiv_chart_height hq' hge]
    exact one_pos

/-- The axis of the tail is not changed when its rows are straightened. -/
theorem axis_straighten : (T.straighten h).axis = T.axis := by
  funext z
  unfold axis
  rw [straighten_chart, straighten_column, straighten_depth, straightChart_column]

/-- The directions of the rows at the axis are not changed when the rows are straightened. -/
theorem axisRow_straighten : (T.straighten h).axisRow = T.axisRow := by
  funext z
  have e := h.fderiv_chart_one_zero (T.column, z - T.depth)
  simp only [sub_self, mul_zero, add_zero] at e
  unfold axisRow
  rw [straighten_column, straighten_depth]
  have e' : fderiv ℝ (T.straighten h).chart (T.column, z - T.depth) (1, 0) =
      fderiv ℝ T.chart (T.column, z - T.depth) (1, 0) := e
  rw [e']

/-- **The tail with straightened rows is ruled where the scale vanishes**: by the directions of
its rows at the axis, along the axis. -/
theorem isRuled_straighten {t₁ : ℝ} (ht₁ : -T.depth < t₁) (ht₁a : t₁ ≤ a)
    (hL : ∀ t, t ≤ t₁ → L t = 0) : (T.straighten h).IsRuled t₁ T.axis T.axisRow where
  contDiff_core := T.contDiff_axis
  contDiff_row := T.contDiff_axisRow
  neg_depth_lt := ht₁
  lt_zero := by linarith [h.le_neg_margin, T.margin_pos]
  chart_eq q hq := by
    obtain ⟨ε, hε, hheight⟩ := h.height
    have hε0 : 0 < ε := T.halfWidth_pos.trans hε
    have hqb : q.2 ≤ b := by linarith [h.lt]
    have h1 := hheight 0 ⟨le_rfl, zero_le_one⟩ (T.column, q.2) (by simpa using hε0) hqb
    have h2 := hheight 0 ⟨le_rfl, zero_le_one⟩ (T.column + ε / 2, q.2)
      (by
        simp only [add_sub_cancel_left]
        rw [abs_of_pos (half_pos hε0)]
        linarith) hqb
    rw [straightChart_zero T.chart_contDiff] at h1 h2
    simp only [sub_self, zero_smul, add_zero] at h1
    simp only [add_sub_cancel_left, Prod.snd_add, Prod.smul_snd, smul_eq_mul, h1] at h2
    have hv : (fderiv ℝ T.chart (T.column, q.2) (1, 0)).2.2 = 0 := by
      have h3 : ε / 2 * (fderiv ℝ T.chart (T.column, q.2) (1, 0)).2.2 = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · exact h4
    rw [straighten_chart, hL _ hq, straightChart_zero T.chart_contDiff]
    unfold ruledChart atHeight axis axisRow
    simp only [straighten_depth, straighten_column, add_sub_cancel_right]
    ext
    · simp
    · simp
    · simp [h1, hv]

end Straighten

end Tail

namespace TailSystem

variable {τ : D.TailSystem}

/-- **Narrow bands can be made ruled.** Let `τ` be a system of tails of a diagram between
centred boundaries that is clear for all narrower bands, and for every coupon `c` let
`-depth < t₁ c < a c < b c < 0` be rows, with `a c` below the part of the chart that is the
square of the coupon, such that near the middle column and below the row `b c` the chart of `c`
measures the height in the cube. Then there is `ε' > 0` such that for all half widths
`0 < w c ≤ ε'` there is a system of tails `σ` with the columns, widths, depths, feet and margins
of the bands of `τ` narrowed to the half widths `w`, whose charts are the charts of `τ` with
the rows straightened by the scales `straightenScale (t₁ c) (a c) 1` (so they are the charts of
`τ` from the rows `a c` on), that is clear for all narrower bands, descends if `τ` does, is
ruled below the rows `t₁ c` along its axes, and whose cut is isotopic to the cut along the
narrowed bands of `τ`. -/
theorem IsFanClear.exists_straighten (hτ : τ.IsFanClear) (hA : A.IsCentred) (hB : B.IsCentred)
    {t₁ a b ε : Fin D.graph.coupons → ℝ} (ht₁ : ∀ c, -(τ c).depth < t₁ c)
    (h1a : ∀ c, t₁ c < a c) (hab : ∀ c, a c < b c) (hb : ∀ c, b c < 0)
    (ham : ∀ c, a c ≤ -(τ c).margin) (hε : ∀ c, 0 < ε c)
    (hlevel : ∀ c (q : ℝ × ℝ), |q.1 - (τ c).column| < ε c → q.2 ≤ b c →
      ((τ c).chart q).2.2 = q.2 + (τ c).depth) :
    ∃ ε' > 0, ∀ w : Fin D.graph.coupons → ℝ, (∀ c, 0 < w c ∧ w c ≤ ε') →
      ∃ (σ : D.TailSystem) (hσ : σ.IsFanClear),
        (∀ c, (σ c).column = (τ c).column ∧ (σ c).halfWidth = (τ c).narrowWidth (w c) ∧
          (σ c).depth = (τ c).depth ∧ (σ c).shift = (τ c).shift ∧
          (σ c).margin = (τ c).margin) ∧
        (∀ c q, (σ c).chart q = straightChart (τ c).chart (τ c).column
          (straightenScale (t₁ c) (a c) 1 q.2) q) ∧
        ((∀ c, (τ c).IsMonotone) → ∀ c, (σ c).IsMonotone) ∧
        (∀ c, (σ c).IsRuled (t₁ c) (σ c).axis (σ c).axisRow) ∧
        CutsIsotopic (τ.narrow w) σ ((τ.narrow w).bottom (hτ.narrow w).isClear.isSeparated)
          (σ.bottom hσ.isClear.isSeparated) := by
  obtain ⟨ρ, hρ, hclose⟩ := hτ.exists_forall_isFanClear_of_close hab hb
  have hcolband : ∀ c, ∀ t ∈ Icc (-(τ c).depth) 0, (((τ c).column, t) : ℝ × ℝ) ∈ (τ c).band :=
    fun c t ht => ⟨⟨by simp only; linarith [(τ c).halfWidth_pos],
      by simp only; linarith [(τ c).halfWidth_pos]⟩, ht⟩
  -- room in the cube around the middle columns
  have hroom : ∀ c, ∃ δ > 0, Metric.thickening δ ((τ c).chart '' (({(τ c).column} : Set ℝ) ×ˢ
      Icc ((τ c).margin - (τ c).depth) (a c))) ⊆ openCube := by
    intro c
    refine ((isCompact_singleton.prod isCompact_Icc).image
      (τ c).chart_contDiff.continuous).exists_thickening_subset_open TailExists.isOpen_openCube' ?_
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have hx' : x = (τ c).column := hx
    subst hx'
    have ht1 : (τ c).margin - (τ c).depth ≤ t := ht.1
    have ht2 : t ≤ a c := ht.2
    exact (τ c).chart_mem_openCube _ (hcolband c t
      ⟨by linarith [(τ c).margin_pos], by linarith [hab c, hb c]⟩)
      (by simp only; linarith [(τ c).margin_pos])
  choose δc hδc hroom using hroom
  -- the widths for which the straightened rows stay close to the middle columns
  have hwidth : ∀ c, ∃ δ > 0, ∀ l ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-(τ c).depth) (a c), ∀ x : ℝ,
      |x - (τ c).column| ≤ δ →
        dist (straightChart (τ c).chart (τ c).column l (x, t)) ((τ c).chart ((τ c).column, t)) <
          min ρ (δc c) := fun c =>
    exists_forall_dist_straightChart_lt (τ c).chart_contDiff _ _ _ (lt_min hρ (hδc c))
  choose δw hδw hwidth using hwidth
  obtain ⟨ε', hε', hε'le⟩ := TangleB.exists_pos_forall_le_of_finite
    (fun c => min (δw c) (ε c / 2))
    fun c => lt_min (hδw c) (half_pos (hε c))
  refine ⟨ε', hε', fun w hw => ?_⟩
  have hnw : ∀ c, (τ c).narrowWidth (w c) ≤ ε' := fun c => by
    rw [Tail.narrowWidth, if_pos (hw c).1]
    exact (min_le_left _ _).trans (hw c).2
  have hnwδ : ∀ c, (τ c).narrowWidth (w c) ≤ δw c := fun c =>
    (hnw c).trans ((hε'le c).trans (min_le_left _ _))
  have hnwε : ∀ c, (τ c).narrowWidth (w c) < ε c := fun c =>
    lt_of_le_of_lt ((hnw c).trans ((hε'le c).trans (min_le_right _ _))) (half_lt_self (hε c))
  have habs : ∀ c, ∀ q ∈ (τ.narrow w c).band, |q.1 - (τ c).column| ≤ (τ c).narrowWidth (w c) :=
    fun c q hq => by
      have h1 : (τ c).column - (τ c).narrowWidth (w c) ≤ q.1 := hq.1.1
      have h2 : q.1 ≤ (τ c).column + (τ c).narrowWidth (w c) := hq.1.2
      exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the straightenings
  have hS : ∀ (s : ℝ) (c : Fin D.graph.coupons), (τ.narrow w c).IsStraightening
      (straightenScale (t₁ c) (a c) s) (a c) (b c) := by
    intro s c
    refine ⟨(contDiff_straightenScale _ _).comp (contDiff_const.prodMk contDiff_id),
      fun t => straightenScale_mem_Icc _ _ _ _, fun t ht => straightenScale_of_ge (h1a c) s ht,
      hab c, ham c, ⟨ε c, hnwε c, hlevel c⟩, fun q hq hq' hqa => ?_⟩
    rcases lt_or_ge q.2 ((τ c).margin - (τ c).depth) with hlt | hge
    · rw [(τ.narrow w c).straightChart_of_lt _ hlt]
      exact (τ.narrow w c).chart_mem_openCube q hq hq'
    · refine hroom c ?_
      rw [Metric.mem_thickening_iff]
      refine ⟨(τ c).chart ((τ c).column, q.2),
        ⟨((τ c).column, q.2), ⟨rfl, hge, hqa.le⟩, rfl⟩, ?_⟩
      exact lt_of_lt_of_le (hwidth c _ (straightenScale_mem_Icc _ _ _ _) q.2 ⟨hq.2.1, hqa.le⟩
        q.1 ((habs c q hq).trans (hnwδ c))) (min_le_right _ _)
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ → D.TailSystem,
      σ = fun s c => (τ.narrow w c).straighten (hS s c) := ⟨_, rfl⟩
  have hσc : ∀ s c, σ s c = (τ.narrow w c).straighten (hS s c) := fun s c => by rw [hσdef]
  have hclear : ∀ s, (σ s).IsFanClear := by
    intro s
    refine hclose (σ s) (fun c => ?_) (fun c => ?_) (fun c q hq => ?_) (fun c q hq hqa => ?_)
      fun c q hq q' hq' hqa hqb e => ?_
    · have e1 : (σ s).fan c = (τ.narrow w).fan c := by
        rw [hσdef]
        rfl
      rw [e1]
      exact τ.fan_narrow_subset w c
    · have e1 : (σ s c).band = (τ.narrow w c).band := by
        rw [hσc]
        rfl
      rw [e1]
      exact (τ c).band_narrow_subset (w c)
    · rw [hσc]
      exact Tail.straighten_chart_of_ge (hS s c) hq
    · rw [hσc] at hq ⊢
      exact lt_of_lt_of_le (hwidth c _ (straightenScale_mem_Icc _ _ _ _) q.2 ⟨hq.2.1, hqa⟩
        q.1 ((habs c q hq).trans (hnwδ c))) (min_le_left _ _)
    · rw [hσc] at hq hq' e
      obtain ⟨x, t⟩ := q
      obtain ⟨x', t'⟩ := q'
      have hq₁ : ((x, t) : ℝ × ℝ) ∈ (τ.narrow w c).band := hq
      have hq₁' : ((x', t') : ℝ × ℝ) ∈ (τ.narrow w c).band := hq'
      have hqa' : t ≤ a c := hqa
      have hqb' : t' ≤ b c := hqb
      obtain ⟨ε₀, hε₀, hheight⟩ := (hS s c).height
      have hw₀ : (τ c).narrowWidth (w c) < ε₀ := hε₀
      have h1 : (straightChart (τ c).chart (τ c).column (straightenScale (t₁ c) (a c) s t)
          (x, t)).2.2 = t + (τ c).depth :=
        hheight _ (straightenScale_mem_Icc (t₁ c) (a c) s t) (x, t)
          (lt_of_le_of_lt (habs c _ hq₁) hw₀) (hqa'.trans (hab c).le)
      have h2 : (straightChart (τ c).chart (τ c).column (straightenScale (t₁ c) (a c) s t')
          (x', t')).2.2 = t' + (τ c).depth :=
        hheight _ (straightenScale_mem_Icc (t₁ c) (a c) s t') (x', t')
          (lt_of_le_of_lt (habs c _ hq₁') hw₀) hqb'
      have e' : straightChart (τ c).chart (τ c).column (straightenScale (t₁ c) (a c) s t)
          (x, t) = straightChart (τ c).chart (τ c).column (straightenScale (t₁ c) (a c) s t')
            (x', t') := e
      have h3 : t = t' := by
        have h4 : (straightChart (τ c).chart (τ c).column (straightenScale (t₁ c) (a c) s t)
            (x, t)).2.2 = (straightChart (τ c).chart (τ c).column
              (straightenScale (t₁ c) (a c) s t') (x', t')).2.2 := by rw [e']
        rw [h1, h2] at h4
        linarith
      subst h3
      have hrow : ∀ y ∈ Icc ((τ c).column - (τ c).narrowWidth (w c))
          ((τ c).column + (τ c).narrowWidth (w c)), ((y, t) : ℝ × ℝ) ∈ (τ c).band :=
        fun y hy => (τ c).band_narrow_subset (w c) ⟨hy, hq₁.2⟩
      have hinj : InjOn (fun y => (τ c).chart (y, t))
          (Icc ((τ c).column - (τ c).narrowWidth (w c))
            ((τ c).column + (τ c).narrowWidth (w c))) := by
        intro y hy y' hy' e2
        exact congrArg Prod.fst
          (hτ.injOn c (Or.inr (hrow y hy)) (Or.inr (hrow y' hy')) e2)
      have h5 : x = x' := injOn_straightChart (τ c).chart_contDiff hinj
        ((τ c).fderiv_one_zero_ne_zero (hcolband c t hq₁.2))
        (straightenScale_mem_Icc (t₁ c) (a c) s t) hq₁.1 hq₁'.1 e'
      rw [h5]
  -- the family is smooth
  have hsmooth : IsSmoothOn σ (Ioo (-1 : ℝ) 2) := by
    rw [hσdef]
    refine ⟨fun c => ?_, fun _ => contDiffOn_const, fun _ => contDiffOn_const,
      fun _ => contDiffOn_const⟩
    have h1 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => straightChart (τ c).chart (τ c).column
        (straightenScale (t₁ c) (a c) p.1 p.2.2) p.2 :=
      contDiff_straightChart (τ c).chart_contDiff _ ((contDiff_straightenScale _ _).comp
        (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))) contDiff_snd
    exact h1.contDiffOn
  have key := hsmooth.cutsIsotopic_of_isSeparated (fun s _ => (hclear s).isClear.isSeparated)
    hA hB (s := 0) (s' := 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have e0 : ∀ δ, (σ 0).cutStrand δ = (τ.narrow w).cutStrand δ ∧
      (σ 0).cutFraming δ = (τ.narrow w).cutFraming δ := by
    intro δ
    refine cutStrand_congr (τ := σ 0) (τ' := τ.narrow w) (fun c => ⟨?_, ?_, ?_, ?_⟩) δ
    · funext q
      rw [hσc, Tail.straighten_chart, straightenScale_of_nonpos _ _ le_rfl,
        straightChart_one (τ.narrow w c).chart_contDiff]
    · rw [hσc, Tail.straighten_column]
    · rw [hσc, Tail.straighten_halfWidth]
    · rw [hσc, Tail.straighten_depth]
  have hfeet : ∀ s, (σ s).feet = (τ.narrow w).feet := fun s => by
    rw [hσdef]
    rfl
  refine ⟨σ 1, hclear 1, fun c => ?_, fun c q => ?_, fun hmono c => ?_, fun c => ?_, ?_⟩
  · rw [hσc]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [hσc]
    rfl
  · rw [hσc]
    exact Tail.isMonotone_straighten (hS 1 c) ((hmono c).narrow (w c))
  · rw [hσc, Tail.axis_straighten, Tail.axisRow_straighten]
    exact Tail.isRuled_straighten (hS 1 c) (ht₁ c) (h1a c).le
      fun t ht => straightenScale_of_le (h1a c) le_rfl ht
  · refine key.congr e0 (fun δ => ⟨rfl, rfl⟩) (Boundary.eq_of_pts_eq ?_) rfl
    rw [bottom_pts, bottom_pts, hfeet]

end TailSystem

end Diagram

end RibbonGraphB

end
