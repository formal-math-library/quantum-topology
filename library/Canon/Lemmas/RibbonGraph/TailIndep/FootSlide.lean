/-
Sliding the feet of a system of tails along the centre line of the bottom face.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutValue
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.TailIndep.ClearFamily

/-!
# Sliding the feet of tails

Near the bottom face the band of a tail is a vertical strip in the plane `x = 1 / 2`. The foot
of the tail is moved along the centre line of the bottom face by shearing this strip: below the
height `m / 3` the strip is translated by `Δ`, above the height `2 * m / 3` nothing is changed.
If the feet of all the tails of a clear system of descending tails are moved in this way, inside
the centre line, to the right of the points of the bottom of the diagram and without changing
the order of the blocks of feet of the coupons, the system stays clear, and the tangles of the
cut diagrams are isotopic with free ends.

## Main definitions and results

* `RibbonGraphB.Diagram.Tail.slideChart`, `RibbonGraphB.Diagram.Tail.slide`: the sheared chart,
  and the tail with its foot moved.
* `RibbonGraphB.Diagram.TailSystem.IsSlide`: the feet of a system of tails can be moved by `Δ`
  below the height `m`; `RibbonGraphB.Diagram.TailSystem.slide`: the system with its feet moved.
* `RibbonGraphB.Diagram.TailSystem.IsSlide.isClear_slide`: the moved system is clear.
* `RibbonGraphB.Diagram.TailSystem.IsSlide.cutsIsotopic_slide`: the cuts along the system and
  along the moved system are isotopic.
* `RibbonGraphB.Diagram.TailSystem.exists_isSlide`: the feet can be moved to any positions inside
  the centre line, to the right of the points of the bottom, in the same order.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The weight of a slide at the height `z` of the cube: `1` up to the height `m / 3` and `0`
from the height `2 * m / 3`. -/
def slideWeight (m z : ℝ) : ℝ :=
  1 - smoothStep (m / 3) (2 * m / 3) z

/-- Up to the height `m / 3` the weight of a slide is `1`. -/
theorem slideWeight_of_le {m z : ℝ} (hm : 0 < m) (h : z ≤ m / 3) : slideWeight m z = 1 := by
  unfold slideWeight
  rw [smoothStep_of_le (by linarith) h, sub_zero]

/-- From the height `2 * m / 3` the weight of a slide is `0`. -/
theorem slideWeight_of_ge {m z : ℝ} (hm : 0 < m) (h : 2 * m / 3 ≤ z) : slideWeight m z = 0 := by
  unfold slideWeight
  rw [smoothStep_of_ge (by linarith) h, sub_self]

/-- The weight of a slide is nonnegative. -/
theorem slideWeight_nonneg (m z : ℝ) : 0 ≤ slideWeight m z := by
  have := smoothStep_le_one (m / 3) (2 * m / 3) z
  unfold slideWeight
  linarith

/-- The weight of a slide is at most `1`. -/
theorem slideWeight_le_one (m z : ℝ) : slideWeight m z ≤ 1 := by
  have := smoothStep_nonneg (m / 3) (2 * m / 3) z
  unfold slideWeight
  linarith

/-- The weight of a slide is a smooth function of the height. -/
theorem contDiff_slideWeight (m : ℝ) : ContDiff ℝ ∞ (slideWeight m) :=
  contDiff_const.sub (contDiff_smoothStep _ _)

/-- A convex combination of two positive numbers is positive. -/
theorem convex_pos {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 < (1 - w) * a + w * b := by
  rcases eq_or_lt_of_le hw0 with h | h
  · rw [← h]
    simpa using ha
  · have h1 := mul_pos h hb
    have h2 := mul_nonneg (sub_nonneg.2 hw1) ha.le
    linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} (T : D.Tail c) {m Δ : ℝ} {q : ℝ × ℝ}

/-- The chart of a tail with its lower end sheared by `Δ` along the centre line of the bottom
face, below the height `m`. -/
def slideChart (m Δ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  T.chart q + (0, Δ * slideWeight m (q.2 + T.depth), 0)

/-- The sheared chart is jointly smooth in the size of the shear and the point. -/
theorem contDiff_slideChart (m : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => T.slideChart m p.1 p.2 := by
  unfold slideChart
  exact (T.chart_contDiff.comp contDiff_snd).add (contDiff_const.prodMk
    ((contDiff_fst.mul ((contDiff_slideWeight m).comp
      ((contDiff_snd.comp contDiff_snd).add contDiff_const))).prodMk contDiff_const))

/-- The shear is horizontal: it does not change heights. -/
theorem slideChart_height (m Δ : ℝ) (q : ℝ × ℝ) :
    (T.slideChart m Δ q).2.2 = (T.chart q).2.2 := by
  simp [slideChart]

/-- The chart sheared by `0` is the chart of the tail. -/
theorem slideChart_zero (m : ℝ) (q : ℝ × ℝ) : T.slideChart m 0 q = T.chart q := by
  simp [slideChart]

/-- From the height `2 * m / 3` the chart is not changed. -/
theorem slideChart_of_ge (hm : 0 < m) (h : 2 * m / 3 ≤ q.2 + T.depth) :
    T.slideChart m Δ q = T.chart q := by
  unfold slideChart
  rw [slideWeight_of_ge hm h, mul_zero]
  simp

/-- Near a point above the height `2 * m / 3` the sheared chart is the chart of the tail. -/
theorem slideChart_eventuallyEq (hm : 0 < m) (h : 2 * m / 3 < q.2 + T.depth) :
    T.slideChart m Δ =ᶠ[𝓝 q] T.chart := by
  have ho : IsOpen {q : ℝ × ℝ | 2 * m / 3 < q.2 + T.depth} :=
    isOpen_lt continuous_const (continuous_snd.add continuous_const)
  filter_upwards [ho.mem_nhds h] with q' hq'
  exact T.slideChart_of_ge hm (le_of_lt hq')

/-- Below the height `margin` the sheared chart is a shear of the plane `x = 1 / 2`. -/
theorem slideChart_of_lt (h : q.2 + T.depth < T.margin) :
    T.slideChart m Δ q =
      (1 / 2, T.shift + q.1 + Δ * slideWeight m (q.2 + T.depth), q.2 + T.depth) := by
  unfold slideChart
  rw [T.chart_foot q (by linarith)]
  simp [add_assoc]

/-- Up to the height `m / 3` the sheared chart is the chart translated by `Δ` along the centre
line. -/
theorem slideChart_of_le (hm : 0 < m) (hmT : m ≤ T.margin) (h : q.2 + T.depth ≤ m / 3) :
    T.slideChart m Δ q = (1 / 2, T.shift + Δ + q.1, q.2 + T.depth) := by
  rw [T.slideChart_of_lt (by linarith), slideWeight_of_le hm h, mul_one]
  congr 2
  ring

/-- The derivative of the sheared chart below the height `margin`. -/
theorem fderiv_slideChart_of_lt (h : q.2 + T.depth < T.margin) (v : ℝ × ℝ) :
    fderiv ℝ (T.slideChart m Δ) q v =
      (0, v.1 + Δ * deriv (slideWeight m) (q.2 + T.depth) * v.2, v.2) := by
  have ho : IsOpen {q : ℝ × ℝ | q.2 + T.depth < T.margin} :=
    isOpen_lt (continuous_snd.add continuous_const) continuous_const
  have he : T.slideChart m Δ =ᶠ[𝓝 q] fun q : ℝ × ℝ =>
      ((1 / 2 : ℝ), T.shift + q.1 + Δ * slideWeight m (q.2 + T.depth), q.2 + T.depth) := by
    filter_upwards [ho.mem_nhds h] with q' hq' using T.slideChart_of_lt hq'
  have hw : HasFDerivAt (fun q : ℝ × ℝ => slideWeight m (q.2 + T.depth))
      (deriv (slideWeight m) (q.2 + T.depth) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have h1 : HasDerivAt (slideWeight m) (deriv (slideWeight m) (q.2 + T.depth))
        (q.2 + T.depth) := ((contDiff_slideWeight m).differentiable (by simp) _).hasDerivAt
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 + T.depth) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      hasFDerivAt_snd.add_const _
    exact HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ => q.2 + T.depth)
      (h₂ := slideWeight m) q h1 h2
  have hd : HasFDerivAt (fun q : ℝ × ℝ =>
      ((1 / 2 : ℝ), T.shift + q.1 + Δ * slideWeight m (q.2 + T.depth), q.2 + T.depth))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ +
        Δ • deriv (slideWeight m) (q.2 + T.depth) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
    (hasFDerivAt_const ((1 / 2 : ℝ)) q).prodMk
      (((hasFDerivAt_fst.const_add T.shift).add (hw.const_mul Δ)).prodMk
        (hasFDerivAt_snd.add_const T.depth))
  rw [he.fderiv_eq, hd.fderiv]
  simp [mul_assoc]

/-- The sheared chart is an immersion below the height `margin`. -/
theorem injective_fderiv_slideChart_of_lt (h : q.2 + T.depth < T.margin) :
    Function.Injective (fderiv ℝ (T.slideChart m Δ) q) := by
  intro v v' hv
  rw [T.fderiv_slideChart_of_lt h, T.fderiv_slideChart_of_lt h] at hv
  have h2 : v.2 = v'.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv
  have h1 : v.1 + Δ * deriv (slideWeight m) (q.2 + T.depth) * v.2 =
      v'.1 + Δ * deriv (slideWeight m) (q.2 + T.depth) * v'.2 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hv
  rw [h2] at h1
  exact Prod.ext (by linarith) h2

/-- The sheared chart is an immersion where the chart is. -/
theorem injective_fderiv_slideChart (hm : 0 < m) (hmT : m ≤ T.margin)
    (hq : Function.Injective (fderiv ℝ T.chart q)) :
    Function.Injective (fderiv ℝ (T.slideChart m Δ) q) := by
  rcases lt_or_ge (2 * m / 3) (q.2 + T.depth) with h | h
  · rw [(T.slideChart_eventuallyEq hm h).fderiv_eq]
    exact hq
  · exact T.injective_fderiv_slideChart_of_lt (by linarith)

/-- Along the columns of the sheared chart the height increases where it does for the chart. -/
theorem fderiv_slideChart_height (hm : 0 < m) (hmT : m ≤ T.margin)
    (hq : 0 < (fderiv ℝ T.chart q (0, 1)).2.2) :
    0 < (fderiv ℝ (T.slideChart m Δ) q (0, 1)).2.2 := by
  rcases lt_or_ge (2 * m / 3) (q.2 + T.depth) with h | h
  · rw [(T.slideChart_eventuallyEq hm h).fderiv_eq]
    exact hq
  · rw [T.fderiv_slideChart_of_lt (by linarith)]
    exact one_pos

/-- The band of the sheared chart lies in the open cube above its lower edge, if the translated
foot lies inside the centre line. -/
theorem slideChart_mem_openCube (hm : 0 < m) (hmT : m ≤ T.margin)
    (h0 : 0 < T.shift + Δ + T.column - T.halfWidth)
    (h1 : T.shift + Δ + T.column + T.halfWidth < 1) (hq : q ∈ T.band) (hq' : -T.depth < q.2) :
    T.slideChart m Δ q ∈ openCube := by
  have hc := T.chart_mem_openCube q hq hq'
  rcases lt_or_ge (q.2 + T.depth) (2 * m / 3) with h | h
  · rw [T.slideChart_of_lt (by linarith)]
    rw [T.chart_foot q (by linarith)] at hc
    have hw0 := slideWeight_nonneg m (q.2 + T.depth)
    have hw1 := slideWeight_le_one m (q.2 + T.depth)
    have hq1 : T.column - T.halfWidth ≤ q.1 ∧ q.1 ≤ T.column + T.halfWidth := hq.1
    have f0 := T.foot_pos
    have f1 := T.foot_lt
    have e : T.shift + q.1 + Δ * slideWeight m (q.2 + T.depth) =
        (1 - slideWeight m (q.2 + T.depth)) * (T.shift + q.1) +
          slideWeight m (q.2 + T.depth) * (T.shift + q.1 + Δ) := by ring
    refine ⟨⟨hc.1.1, ?_, ?_⟩, hc.2⟩
    · show 0 < T.shift + q.1 + Δ * slideWeight m (q.2 + T.depth)
      rw [e]
      exact convex_pos (by linarith) (by linarith) hw0 hw1
    · show T.shift + q.1 + Δ * slideWeight m (q.2 + T.depth) < 1
      have := convex_pos (a := 1 - (T.shift + q.1)) (b := 1 - (T.shift + q.1 + Δ))
        (by linarith) (by linarith) hw0 hw1
      rw [e]
      linarith
  · rw [T.slideChart_of_ge hm h]
    exact hc

/-! ### Heights along a monotone tail -/

/-- Below the height `margin` the height of a point of the chart is its second coordinate
counted from the lower edge. -/
theorem chart_height_of_lt (h : q.2 + T.depth < T.margin) : (T.chart q).2.2 = q.2 + T.depth := by
  rw [T.chart_foot q (by linarith)]

/-- In a monotone tail the points of the band that are not low in the chart are not low in the
cube. -/
theorem le_chart_height (hmono : T.IsMonotone) (hm : 0 ≤ m) (hmT : m < T.margin)
    (hq : q ∈ T.band) (h : m ≤ q.2 + T.depth) : m ≤ (T.chart q).2.2 := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun t => (T.chart (q.1, t)).2.2 := ⟨_, rfl⟩
  have hq2 : -T.depth ≤ q.2 ∧ q.2 ≤ 0 := hq.2
  have hq1 : q.1 ∈ Icc (T.column - T.halfWidth) (T.column + T.halfWidth) := hq.1
  have hder : ∀ t, HasDerivAt f (fderiv ℝ T.chart (q.1, t) (0, 1)).2.2 t := by
    intro t
    have h1 : HasFDerivAt T.chart (fderiv ℝ T.chart (q.1, t)) (q.1, t) :=
      (T.chart_contDiff.differentiable (by simp) _).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (q.1, t)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t q.1).prodMk (hasDerivAt_id t)
    have h3 := h1.comp_hasDerivAt t h2
    have h4 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t h3
    rw [hf]
    exact h4
  have hmonoOn : StrictMonoOn f (Icc (m - T.depth) q.2) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hder t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hder t).deriv]
    exact hmono (q.1, t) ⟨hq1, by linarith [ht.1], by linarith [ht.2]⟩
  have h0 : f (m - T.depth) = m := by
    rw [hf]
    show (T.chart (q.1, m - T.depth)).2.2 = m
    rw [T.chart_height_of_lt (by simpa using hmT)]
    simp
  have h1 : f (m - T.depth) ≤ f q.2 :=
    hmonoOn.monotoneOn ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  rw [h0, hf] at h1
  exact h1

/-! ### Injectivity and disjointness after a slide -/

/-- The sheared chart is injective on a set on which the chart is, if the points of the set
that are not low in the chart are not low in the cube. -/
theorem injOn_slideChart (hm : 0 < m) (hmT : m < T.margin) {S : Set (ℝ × ℝ)}
    (hS : ∀ q ∈ S, m ≤ q.2 + T.depth → m ≤ (T.chart q).2.2) (hinj : InjOn T.chart S) :
    InjOn (T.slideChart m Δ) S := by
  intro q hq q' hq' he
  have hz : (T.chart q).2.2 = (T.chart q').2.2 := by
    rw [← T.slideChart_height m Δ q, ← T.slideChart_height m Δ q', he]
  rcases lt_or_ge (q.2 + T.depth) m with h | h
  · rcases lt_or_ge (q'.2 + T.depth) m with h' | h'
    · rw [T.slideChart_of_lt (by linarith), T.slideChart_of_lt (by linarith)] at he
      have e2 : q.2 + T.depth = q'.2 + T.depth := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) he
      have e1 : T.shift + q.1 + Δ * slideWeight m (q.2 + T.depth) =
          T.shift + q'.1 + Δ * slideWeight m (q'.2 + T.depth) :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) he
      rw [e2] at e1
      exact Prod.ext (by linarith) (by linarith)
    · have := hS q' hq' h'
      rw [T.chart_height_of_lt (by linarith)] at hz
      linarith
  · rcases lt_or_ge (q'.2 + T.depth) m with h' | h'
    · have := hS q hq h
      rw [T.chart_height_of_lt (q := q') (by linarith)] at hz
      linarith
    · rw [T.slideChart_of_ge hm (by linarith), T.slideChart_of_ge hm (by linarith)] at he
      exact hinj hq hq' he

/-- A point of the cube that is not in the image of a set under the chart is not in its image
under the sheared chart, if the points of the set that are low in the chart lie in the columns
of the band and the point is not in the part of the plane `x = 1 / 2` below the height `m` that
is swept by the band. -/
theorem notMem_image_slideChart (hm : 0 < m) (hmT : m < T.margin) {S : Set (ℝ × ℝ)}
    (hcol : ∀ q ∈ S, q.2 + T.depth < m →
      q.1 ∈ Icc (T.column - T.halfWidth) (T.column + T.halfWidth))
    {p : ℝ × ℝ × ℝ} {y₀ : ℝ} (hy : y₀ ≤ T.shift + T.column - T.halfWidth)
    (hy' : y₀ ≤ T.shift + Δ + T.column - T.halfWidth)
    (hp : p.2.2 < m → p.1 = 1 / 2 → p.2.1 < y₀) (h : p ∉ T.chart '' S) :
    p ∉ T.slideChart m Δ '' S := by
  rintro ⟨q, hq, rfl⟩
  rcases lt_or_ge (q.2 + T.depth) m with hl | hl
  · have hq1 := hcol q hq hl
    have hw0 := slideWeight_nonneg m (q.2 + T.depth)
    have hw1 := slideWeight_le_one m (q.2 + T.depth)
    rw [T.slideChart_of_lt (by linarith)] at hp
    have := hp hl rfl
    have e : T.shift + q.1 + Δ * slideWeight m (q.2 + T.depth) - y₀ =
        (1 - slideWeight m (q.2 + T.depth)) * (T.shift + q.1 - y₀) +
          slideWeight m (q.2 + T.depth) * (T.shift + q.1 + Δ - y₀) := by ring
    have h1 := mul_nonneg (sub_nonneg.2 hw1) (show 0 ≤ T.shift + q.1 - y₀ by linarith [hq1.1])
    have h2 := mul_nonneg hw0 (show 0 ≤ T.shift + q.1 + Δ - y₀ by linarith [hq1.1])
    have h3 : T.shift + q.1 + Δ * slideWeight m (q.2 + T.depth) < y₀ := this
    linarith
  · exact h ⟨q, hq, (T.slideChart_of_ge hm (by linarith)).symm⟩

/-- The images of two sets under the charts of two tails stay disjoint when the two charts are
sheared, if the two blocks of columns are in the same order before and after. -/
theorem disjoint_image_slideChart {c' : Fin D.graph.coupons} (T' : D.Tail c') {Δ' : ℝ}
    (hm : 0 < m) (hmT : m < T.margin) (hmT' : m < T'.margin) {S S' : Set (ℝ × ℝ)}
    (hS : ∀ q ∈ S, m ≤ q.2 + T.depth → m ≤ (T.chart q).2.2)
    (hS' : ∀ q ∈ S', m ≤ q.2 + T'.depth → m ≤ (T'.chart q).2.2)
    (hcol : ∀ q ∈ S, q.2 + T.depth < m →
      q.1 ∈ Icc (T.column - T.halfWidth) (T.column + T.halfWidth))
    (hcol' : ∀ q ∈ S', q.2 + T'.depth < m →
      q.1 ∈ Icc (T'.column - T'.halfWidth) (T'.column + T'.halfWidth))
    (hord : T.shift + T.column + T.halfWidth < T'.shift + T'.column - T'.halfWidth)
    (hord' : T.shift + Δ + T.column + T.halfWidth < T'.shift + Δ' + T'.column - T'.halfWidth)
    (h : Disjoint (T.chart '' S) (T'.chart '' S')) :
    Disjoint (T.slideChart m Δ '' S) (T'.slideChart m Δ' '' S') := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
  have hz : (T.chart q).2.2 = (T'.chart q').2.2 := by
    rw [← T.slideChart_height m Δ q, ← T'.slideChart_height m Δ' q', he]
  rcases lt_or_ge (q.2 + T.depth) m with hl | hl
  · rcases lt_or_ge (q'.2 + T'.depth) m with hl' | hl'
    · rw [T.slideChart_of_lt (by linarith), T'.slideChart_of_lt (by linarith)] at he
      have e2 : q'.2 + T'.depth = q.2 + T.depth := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) he
      have e1 : T'.shift + q'.1 + Δ' * slideWeight m (q'.2 + T'.depth) =
          T.shift + q.1 + Δ * slideWeight m (q.2 + T.depth) :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) he
      rw [e2] at e1
      have hq1 := hcol q hq hl
      have hq1' := hcol' q' hq' hl'
      have hw0 := slideWeight_nonneg m (q.2 + T.depth)
      have hw1 := slideWeight_le_one m (q.2 + T.depth)
      have := convex_pos (sub_pos.2 hord) (sub_pos.2 hord') hw0 hw1
      have h1 := mul_nonneg (sub_nonneg.2 hw1) (show 0 ≤ T.column + T.halfWidth - q.1 by
        linarith [hq1.2])
      have h2 := mul_nonneg (sub_nonneg.2 hw1) (show 0 ≤ q'.1 - (T'.column - T'.halfWidth) by
        linarith [hq1'.1])
      have h3 := mul_nonneg hw0 (show 0 ≤ T.column + T.halfWidth - q.1 by linarith [hq1.2])
      have h4 := mul_nonneg hw0 (show 0 ≤ q'.1 - (T'.column - T'.halfWidth) by
        linarith [hq1'.1])
      nlinarith
    · have := hS' q' hq' hl'
      rw [T.chart_height_of_lt (by linarith)] at hz
      linarith
  · rcases lt_or_ge (q'.2 + T'.depth) m with hl' | hl'
    · have := hS q hq hl
      rw [T'.chart_height_of_lt (q := q') (by linarith)] at hz
      linarith
    · rw [T.slideChart_of_ge hm (by linarith), T'.slideChart_of_ge hm (by linarith)] at he
      exact Set.disjoint_left.1 h ⟨q, hq, rfl⟩ ⟨q', hq', he⟩

/-! ### The tail with its foot moved -/

/-- A tail with its foot moved by `Δ` along the centre line of the bottom face: below the
height `m / 3` the band is translated by `Δ`, and from the height `2 * m / 3` it is not
changed. The height `m` is at most the margin of the tail, and the translated foot lies inside
the centre line. -/
def slide (m Δ : ℝ) (hm : 0 < m) (hmT : m ≤ T.margin)
    (h0 : 0 < T.shift + Δ + T.column - T.halfWidth)
    (h1 : T.shift + Δ + T.column + T.halfWidth < 1) : D.Tail c where
  chart := T.slideChart m Δ
  column := T.column
  halfWidth := T.halfWidth
  depth := T.depth
  shift := T.shift + Δ
  margin := m / 3
  chart_contDiff := (T.contDiff_slideChart m).comp (contDiff_const.prodMk contDiff_id)
  margin_pos := by positivity
  margin_lt := by linarith [T.margin_lt]
  halfWidth_pos := T.halfWidth_pos
  column_pos := T.column_pos
  lt_column := T.lt_column
  column_lt := T.column_lt
  chart_eq q hq := by
    rw [T.slideChart_of_ge hm (by linarith [T.margin_lt]),
      T.chart_eq q (by linarith [T.margin_lt])]
  chart_foot q hq := T.slideChart_of_le hm hmT (by linarith)
  foot_pos := h0
  foot_lt := h1
  chart_immersion q hq := T.injective_fderiv_slideChart hm hmT (T.chart_immersion q hq)
  chart_mem_openCube q hq hq' := T.slideChart_mem_openCube hm hmT h0 h1 hq hq'

section Slide

variable (hm : 0 < m) (hmT : m ≤ T.margin) (h0 : 0 < T.shift + Δ + T.column - T.halfWidth)
  (h1 : T.shift + Δ + T.column + T.halfWidth < 1)

/-- The chart of the tail with its foot moved is the sheared chart. -/
@[simp] theorem slide_chart : (T.slide m Δ hm hmT h0 h1).chart = T.slideChart m Δ := rfl

/-- Moving the foot of a tail does not change its column. -/
@[simp] theorem slide_column : (T.slide m Δ hm hmT h0 h1).column = T.column := rfl

/-- Moving the foot of a tail does not change its half-width. -/
@[simp] theorem slide_halfWidth : (T.slide m Δ hm hmT h0 h1).halfWidth = T.halfWidth := rfl

/-- Moving the foot of a tail does not change its depth. -/
@[simp] theorem slide_depth : (T.slide m Δ hm hmT h0 h1).depth = T.depth := rfl

/-- Moving the foot of a tail by `Δ` adds `Δ` to its shift. -/
@[simp] theorem slide_shift : (T.slide m Δ hm hmT h0 h1).shift = T.shift + Δ := rfl

/-- Moving the foot of a tail does not change its band, as a rectangle of the chart. -/
@[simp] theorem slide_band : (T.slide m Δ hm hmT h0 h1).band = T.band := rfl

/-- A tail with its foot moved descends if the tail does. -/
theorem isMonotone_slide (h : T.IsMonotone) : (T.slide m Δ hm hmT h0 h1).IsMonotone :=
  fun q hq => T.fderiv_slideChart_height hm hmT (h q hq)

end Slide

/-- In a monotone tail of a coupon whose square lies above the height `m`, the points of the
square and of the band that are not low in the chart are not low in the cube. -/
theorem le_chart_height_of_mem_region (hmono : T.IsMonotone) (hm : 0 ≤ m) (hmT : m < T.margin)
    (hpl : ∀ q ∈ unitSquare, m ≤ (D.plaque c q).2.2) (hq : q ∈ T.region)
    (h : m ≤ q.2 + T.depth) : m ≤ (T.chart q).2.2 := by
  rcases hq with hq | hq
  · rw [T.chart_eq_plaque hq]
    exact hpl q hq
  · exact T.le_chart_height hmono hm hmT hq h

/-- The points of the square and of the band that are low in the chart lie in the columns of
the band. -/
theorem fst_mem_of_mem_region (hq : q ∈ T.region) (h : q.2 + T.depth < T.margin) :
    q.1 ∈ Icc (T.column - T.halfWidth) (T.column + T.halfWidth) := by
  rcases hq with hq | hq
  · have := hq.2.1
    linarith [T.margin_lt]
  · exact hq.1

end Tail

namespace TailSystem

variable (τ : D.TailSystem) {m : ℝ} {Δ : Fin D.graph.coupons → ℝ}

/-- The feet of a system of tails can be moved by `Δ` below the height `m`: the height `m` is
below the margins of the tails, below it the ribbons of the diagram are vertical over the
points of its bottom, the squares of the coupons lie above it, and the blocks of the feet of
the coupons stay inside the centre line, to the right of the points of the bottom, and in the
same order. -/
structure IsSlide (m : ℝ) (Δ : Fin D.graph.coupons → ℝ) : Prop where
  pos : 0 < m
  lt_margin : ∀ c, m < (τ c).margin
  strand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 < m →
    ∃ a ∈ A.pts, (D.strand r s).2.1 = a.1.2
  plaque : ∀ c, ∀ q ∈ unitSquare, m ≤ (D.plaque c q).2.2
  foot_pos : ∀ c, 0 < τ.footLeft c + Δ c
  foot_lt : ∀ c, τ.footRight c + Δ c < 1
  rightFooted : τ.IsRightFooted
  right : ∀ a ∈ A.pts, ∀ c, a.1.2 < τ.footLeft c + Δ c
  blocks : ∀ c c', c ≠ c' → τ.footRight c < τ.footLeft c' ∨ τ.footRight c' < τ.footLeft c
  order : ∀ c c', τ.footRight c < τ.footLeft c' → τ.footRight c + Δ c < τ.footLeft c' + Δ c'

variable {τ}

/-- The system of tails with its feet moved by `Δ` below the height `m`. -/
def slide (h : τ.IsSlide m Δ) : D.TailSystem := fun c =>
  (τ c).slide m (Δ c) h.pos (h.lt_margin c).le
    (by have := h.foot_pos c; unfold footLeft at this; linarith)
    (by have := h.foot_lt c; unfold footRight at this; linarith)

namespace IsSlide

variable (h : τ.IsSlide m Δ)

/-- In the system with its feet moved, the chart of the tail of the coupon `c` is the chart of `τ c`
sheared by `Δ c`. -/
@[simp] theorem slide_chart (c : Fin D.graph.coupons) :
    (slide h c).chart = (τ c).slideChart m (Δ c) := rfl

/-- Moving the feet of a system of tails does not change the bands of its tails, as rectangles of
the charts. -/
@[simp] theorem slide_band (c : Fin D.graph.coupons) : (slide h c).band = (τ c).band := rfl

/-- Moving the feet of a system of tails does not change the core of a coupon in its chart. -/
@[simp] theorem slide_core (c : Fin D.graph.coupons) : (slide h).core c = τ.core c := rfl

/-- Moving the feet by `Δ` moves the left end of the interval of the feet of the coupon `c` by `Δ
c`. -/
theorem footLeft_slide (c : Fin D.graph.coupons) :
    (slide h).footLeft c = τ.footLeft c + Δ c := by
  simp only [footLeft, slide, Tail.slide_shift, Tail.slide_column, Tail.slide_halfWidth]
  ring

/-- Moving the feet by `Δ` moves the right end of the interval of the feet of the coupon `c` by `Δ
c`. -/
theorem footRight_slide (c : Fin D.graph.coupons) :
    (slide h).footRight c = τ.footRight c + Δ c := by
  simp only [footRight, slide, Tail.slide_shift, Tail.slide_column, Tail.slide_halfWidth]
  ring

/-- The feet of the moved system lie to the right of the points of the bottom. -/
theorem isRightFooted_slide : (slide h).IsRightFooted := fun a ha c => by
  rw [h.footLeft_slide]
  exact h.right a ha c

/-- The blocks of the feet of the moved system are in the same order. -/
theorem isFootOrder_slide {σ : List (Fin D.graph.coupons)} (hσ : τ.IsFootOrder σ) :
    (slide h).IsFootOrder σ :=
  ⟨hσ.1, hσ.2.imp fun {c c'} hcc => by
    rw [h.footRight_slide, h.footLeft_slide]
    exact h.order c c' hcc⟩

/-- The tails of the moved system descend if the tails of the system do. -/
theorem isMonotone_slide (hmono : ∀ c, (τ c).IsMonotone) (c : Fin D.graph.coupons) :
    (slide h c).IsMonotone :=
  (τ c).isMonotone_slide _ _ _ _ (hmono c)

/-- **A clear system of descending tails stays clear when its feet are moved.** -/
theorem isClear_slide (hτ : τ.IsClear) (hmono : ∀ c, (τ c).IsMonotone) : (slide h).IsClear := by
  have hS : ∀ c, ∀ q ∈ (τ c).region, m ≤ q.2 + (τ c).depth → m ≤ ((τ c).chart q).2.2 :=
    fun c q hq hle => (τ c).le_chart_height_of_mem_region (hmono c) h.pos.le (h.lt_margin c)
      (h.plaque c) hq hle
  have hcol : ∀ c, ∀ q ∈ (τ c).region, q.2 + (τ c).depth < m →
      q.1 ∈ Icc ((τ c).column - (τ c).halfWidth) ((τ c).column + (τ c).halfWidth) :=
    fun c q hq hlt => (τ c).fst_mem_of_mem_region hq (hlt.trans (h.lt_margin c))
  have hband : ∀ c, (τ c).band ⊆ (τ c).region := fun c => (τ c).subset_region_right
  refine ⟨fun c r s hs => ?_, fun c c' hne => ?_, fun c => ?_⟩
  · refine (τ c).notMem_image_slideChart h.pos (h.lt_margin c) (fun q hq _ => hq.1)
      (y₀ := min (τ.footLeft c) (τ.footLeft c + Δ c)) (min_le_left _ _)
      ((min_le_right _ _).trans (by unfold footLeft; linarith)) (fun hlt _ => ?_)
      (hτ.strand_notMem c r s hs)
    obtain ⟨a, ha, e⟩ := h.strand r s hs hlt
    rw [e]
    exact lt_min (h.rightFooted a ha c) (h.right a ha c)
  · have hd := hτ.disjoint c c' hne
    rcases h.blocks c c' hne with hb | hb
    · have ho := h.order c c' hb
      unfold footLeft footRight at hb ho
      exact (τ c).disjoint_image_slideChart (τ c') h.pos (h.lt_margin c) (h.lt_margin c')
        (fun q hq => hS c q (hband c hq)) (fun q hq => hS c' q (τ.core_subset_region c' hq))
        (fun q hq => hcol c q (hband c hq)) (fun q hq => hcol c' q (τ.core_subset_region c' hq))
        hb (by linarith) hd
    · have ho := h.order c' c hb
      unfold footLeft footRight at hb ho
      exact ((τ c').disjoint_image_slideChart (τ c) h.pos (h.lt_margin c') (h.lt_margin c)
        (fun q hq => hS c' q (τ.core_subset_region c' hq)) (fun q hq => hS c q (hband c hq))
        (fun q hq => hcol c' q (τ.core_subset_region c' hq)) (fun q hq => hcol c q (hband c hq))
        hb (by linarith) hd.symm).symm
  · refine (τ c).injOn_slideChart h.pos (h.lt_margin c) (fun q hq => hS c q ?_) (hτ.injOn c)
    rcases hq with hq | hq
    · exact τ.core_subset_region c hq
    · exact hband c hq

/-! ### The feet moving -/

include h in
/-- A slide by a part of `Δ` is again a slide. -/
theorem smul {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : τ.IsSlide m fun c => w * Δ c where
  pos := h.pos
  lt_margin := h.lt_margin
  strand := h.strand
  plaque := h.plaque
  foot_pos c := by
    have h0 : 0 < τ.footLeft c := (τ c).foot_pos
    have := convex_pos h0 (h.foot_pos c) hw0 hw1
    linarith
  foot_lt c := by
    have h1 : τ.footRight c < 1 := (τ c).foot_lt
    have := convex_pos (sub_pos.2 h1) (sub_pos.2 (h.foot_lt c)) hw0 hw1
    linarith
  rightFooted := h.rightFooted
  right a ha c := by
    have := convex_pos (sub_pos.2 (h.rightFooted a ha c)) (sub_pos.2 (h.right a ha c)) hw0 hw1
    linarith
  blocks := h.blocks
  order c c' hcc := by
    have := convex_pos (sub_pos.2 hcc) (sub_pos.2 (h.order c c' hcc)) hw0 hw1
    linarith

/-- Two slides of the same system of tails by equal displacements give the same system of tails. -/
theorem slide_congr {Δ' : Fin D.graph.coupons → ℝ} (h' : τ.IsSlide m Δ') (e : Δ = Δ') :
    slide h = slide h' := by
  subst e
  rfl

/-- A slide by zero does not change the cut ribbons. -/
theorem cutStrand_slide_of_eq_zero (hΔ : ∀ c, Δ c = 0) (δ : ℝ) :
    (slide h).cutStrand δ = τ.cutStrand δ ∧ (slide h).cutFraming δ = τ.cutFraming δ := by
  refine cutStrand_congr (τ := slide h) (τ' := τ) (fun c => ⟨?_, rfl, rfl, rfl⟩) δ
  funext q
  rw [slide_chart, hΔ c, (τ c).slideChart_zero]

/-- A slide by zero does not change the feet. -/
theorem feet_slide_of_eq_zero (hΔ : ∀ c, Δ c = 0) : (slide h).feet = τ.feet := by
  have e : (slide h).foot = τ.foot := by
    funext ℓ
    have h1 : (slide h ℓ.coupon).shift = (τ ℓ.coupon).shift := by
      show (τ ℓ.coupon).shift + Δ ℓ.coupon = _
      rw [hΔ, add_zero]
    unfold foot
    rw [h1]
    rfl
  unfold feet
  rw [e]

/-- The feet of a system of tails moving by `Δ`: at the time `s` they have moved by the part
`Real.smoothTransition s` of `Δ`. -/
def slideFamily (s : ℝ) : D.TailSystem :=
  slide (h.smul (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s))

/-- The moving feet are a smooth family of systems of tails. -/
theorem isSmoothOn_slideFamily (U : Set ℝ) : IsSmoothOn h.slideFamily U where
  chart c := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) =>
        (τ c).slideChart m (Real.smoothTransition p.1 * Δ c) p.2 :=
      ((τ c).contDiff_slideChart m).comp
        (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).prodMk
          contDiff_snd)
    exact h1.contDiffOn
  column _ := contDiffOn_const
  halfWidth _ := contDiffOn_const
  depth _ := contDiffOn_const

/-- **Moving the feet of a clear system of descending tails does not change the isotopy class
of the cut.** For all small splicing widths, the framed tangles of the diagram cut along the
system and of the diagram cut along the system with its feet moved are isotopic with free
ends. -/
theorem cutsIsotopic_slide (hτ : τ.IsClear) (hmono : ∀ c, (τ c).IsMonotone) (hA : A.IsCentred)
    (hB : B.IsCentred) :
    CutsIsotopic τ (slide h) (τ.bottom hτ.isSeparated)
      ((slide h).bottom (h.isClear_slide hτ hmono).isSeparated) := by
  have hcl : ∀ s ∈ Ioo (-1 : ℝ) 2, (h.slideFamily s).IsClear := fun s _ =>
    (h.smul (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)).isClear_slide hτ
      hmono
  have key := (h.isSmoothOn_slideFamily (Ioo (-1 : ℝ) 2)).cutsIsotopic_of_isSeparated
    (fun s hs => (hcl s hs).isSeparated) hA hB
    (s := 0) (s' := 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have h0 : ∀ c, Real.smoothTransition 0 * Δ c = 0 := fun c => by
    rw [Real.smoothTransition.zero, zero_mul]
  have h1 : h.slideFamily 1 = slide h :=
    slide_congr _ h (funext fun c => by rw [Real.smoothTransition.one, one_mul])
  refine key.congr (fun δ => cutStrand_slide_of_eq_zero _ h0 δ) (fun δ => by rw [h1]; simp)
    (Boundary.eq_of_pts_eq ?_) (Boundary.eq_of_pts_eq ?_)
  · rw [bottom_pts, bottom_pts]
    exact congrArg _ (feet_slide_of_eq_zero _ h0)
  · rw [bottom_pts, bottom_pts, h1]

end IsSlide

/-! ### Existence of slides -/

/-- Near the bottom face the ribbons of a diagram are vertical over the points of its bottom,
and the squares of its coupons are higher. -/
theorem _root_.RibbonGraphB.Diagram.exists_low (D : Diagram A B) :
    ∃ m₀ > 0, (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ≤ m₀ →
        ∃ a ∈ A.pts, (D.strand r s).2.1 = a.1.2) ∧
      ∀ c, ∀ q ∈ unitSquare, m₀ ≤ (D.plaque c q).2.2 := by
  obtain ⟨δ, hδ, -, h1, -, -, -, h2⟩ := D.exists_collar
  refine ⟨δ, hδ, fun r s hs hle => ?_, fun c q hq => ?_⟩
  · have hz : (D.strand r s, (1 * outward (D.graph.dir r)) • deriv (D.strand r) s,
        (1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s, D.colouring.ribbon r) ∈
        D.figure.1 := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
    obtain ⟨a, ha, t, -, x, -, y, -, w, e⟩ := h1 _ hz hle
    exact ⟨a, ha, congrArg (fun z => z.1.2.1) e⟩
  · have hw : (unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)) ∈
        D.figure.2 := ⟨c, rfl⟩
    exact (h2 _ hw ⟨q, hq⟩).1.le

/-- **The feet of a system of tails can be moved to any positions in the same order.** If the
feet of a system of tails lie to the right of the points of the bottom of the diagram, with the
blocks of the coupons in the order `σ`, and the blocks moved by `Δ` lie inside the centre line,
to the right of the points of the bottom and in the same order, then the feet can be moved by
`Δ` below some height. -/
theorem exists_isSlide (τ : D.TailSystem) (hr : τ.IsRightFooted)
    {σ : List (Fin D.graph.coupons)} (hσ : τ.IsFootOrder σ) {Δ : Fin D.graph.coupons → ℝ}
    (h0 : ∀ c, 0 < τ.footLeft c + Δ c) (h1 : ∀ c, τ.footRight c + Δ c < 1)
    (hright : ∀ a ∈ A.pts, ∀ c, a.1.2 < τ.footLeft c + Δ c)
    (hord : σ.Pairwise fun c c' => τ.footRight c + Δ c < τ.footLeft c' + Δ c') :
    ∃ m, τ.IsSlide m Δ := by
  obtain ⟨m₀, hm₀, hstr, hpl⟩ := D.exists_low
  -- a height below the margins of the tails
  obtain ⟨m₁, hm₁, hmarg⟩ : ∃ m₁ > 0, ∀ c, m₁ < (τ c).margin := by
    rcases isEmpty_or_nonempty (Fin D.graph.coupons) with hE | hN
    · exact ⟨1, one_pos, fun c => isEmptyElim c⟩
    · obtain ⟨c₀, hc₀⟩ := Finite.exists_min fun c => (τ c).margin
      exact ⟨(τ c₀).margin / 2, half_pos (τ c₀).margin_pos, fun c =>
        lt_of_lt_of_le (half_lt_self (τ c₀).margin_pos) (hc₀ c)⟩
  have hlt : ∀ c, τ.footLeft c < τ.footRight c := fun c => by
    unfold footLeft footRight
    linarith [(τ c).halfWidth_pos]
  -- two distinct coupons have their blocks in the same order before and after
  have hpair : ∀ c c', c ≠ c' →
      (τ.footRight c < τ.footLeft c' ∧ τ.footRight c + Δ c < τ.footLeft c' + Δ c') ∨
        (τ.footRight c' < τ.footLeft c ∧ τ.footRight c' + Δ c' < τ.footLeft c + Δ c) := by
    intro c c' hne
    have hp : σ.Pairwise fun c c' =>
        (τ.footRight c < τ.footLeft c' ∧ τ.footRight c + Δ c < τ.footLeft c' + Δ c') ∨
          (τ.footRight c' < τ.footLeft c ∧ τ.footRight c' + Δ c' < τ.footLeft c + Δ c) :=
      (hσ.2.and hord).imp Or.inl
    have : Std.Symm fun c c' =>
        (τ.footRight c < τ.footLeft c' ∧ τ.footRight c + Δ c < τ.footLeft c' + Δ c') ∨
          (τ.footRight c' < τ.footLeft c ∧ τ.footRight c' + Δ c' < τ.footLeft c + Δ c) :=
      ⟨fun _ _ hxy => hxy.symm⟩
    exact hp.forall (hσ.1 c) (hσ.1 c') hne
  refine ⟨min m₀ m₁, lt_min hm₀ hm₁, fun c => lt_of_le_of_lt (min_le_right _ _) (hmarg c),
    fun r s hs hlt' => hstr r s hs (hlt'.le.trans (min_le_left _ _)),
    fun c q hq => (min_le_left _ _).trans (hpl c q hq), h0, h1, hr, hright,
    fun c c' hne => (hpair c c' hne).imp And.left And.left, fun c c' hcc => ?_⟩
  have hne : c ≠ c' := by
    rintro rfl
    exact lt_irrefl _ (hcc.trans (hlt c))
  rcases hpair c c' hne with hp | hp
  · exact hp.2
  · exact absurd (hcc.trans ((hlt c').trans (hp.1.trans (hlt c)))) (lt_irrefl _)

end TailSystem

end Diagram

end RibbonGraphB

end
