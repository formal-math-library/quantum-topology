/-
Passing the lower end of a tail in front of the feet of another coupon.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.FootSlide
import Canon.Lemmas.RibbonGraph.Tail.Narrow
import Canon.Lemmas.RibbonGraph.TailExists.Width
import Canon.Lemmas.RibbonGraph.StackLaws

/-!
# Passing a tail in front of a block of feet

Near the bottom face the band of a tail is a vertical strip in the plane `x = 1 / 2`. The strip
is moved to the left by `Δ` as in `RibbonGraphB.Diagram.Tail.slide`, but while it is sheared it
is also pushed out of the plane `x = 1 / 2`, towards the first coordinate direction. So it can
pass in front of the feet of another coupon that stand between its old place and its new one.

## Main definitions and results

* `RibbonGraphB.passBump`: the profile of the push.
* `RibbonGraphB.Diagram.Tail.passChart`, `RibbonGraphB.Diagram.Tail.pass`: the chart of the
  passing band, and the tail with its foot moved.
* `RibbonGraphB.Diagram.TailSystem.IsPass`: the lower end of the tail of the coupon `c'` can be
  moved by `Δ` to the left, below the height `m`, in front of the feet of the coupon `c`;
  `RibbonGraphB.Diagram.TailSystem.pass`: the system with this tail moved.
* `RibbonGraphB.Diagram.TailSystem.IsPass.isFanClear_pass`: the new system is clear for all
  narrower bands.
* `RibbonGraphB.Diagram.TailSystem.IsPass.isFootOrder_pass`: in the order of the feet the two
  coupons are exchanged.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The profile of the push of a passing band at the height `z`: it vanishes up to the height
`m / 3` and from the height `2 * m / 3`, and is positive where the weight of the slide is
strictly between `0` and `1`. -/
def passBump (m z : ℝ) : ℝ :=
  slideWeight m z * (1 - slideWeight m z)

/-- The push is not negative. -/
theorem passBump_nonneg (m z : ℝ) : 0 ≤ passBump m z :=
  mul_nonneg (slideWeight_nonneg m z) (sub_nonneg.2 (slideWeight_le_one m z))

/-- The push is at most a quarter. -/
theorem passBump_le (m z : ℝ) : passBump m z ≤ 1 / 4 := by
  unfold passBump
  nlinarith [sq_nonneg (slideWeight m z - 1 / 2)]

/-- Up to the height `m / 3` there is no push. -/
theorem passBump_of_le {m z : ℝ} (hm : 0 < m) (h : z ≤ m / 3) : passBump m z = 0 := by
  rw [passBump, slideWeight_of_le hm h, sub_self, mul_zero]

/-- From the height `2 * m / 3` there is no push. -/
theorem passBump_of_ge {m z : ℝ} (hm : 0 < m) (h : 2 * m / 3 ≤ z) : passBump m z = 0 := by
  rw [passBump, slideWeight_of_ge hm h, zero_mul]

/-- The push vanishes only where the weight of the slide is `0` or `1`. -/
theorem passBump_eq_zero_iff {m z : ℝ} :
    passBump m z = 0 ↔ slideWeight m z = 0 ∨ slideWeight m z = 1 := by
  rw [passBump, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-- The profile of the push is smooth. -/
theorem contDiff_passBump (m : ℝ) : ContDiff ℝ ∞ (passBump m) :=
  (contDiff_slideWeight m).mul (contDiff_const.sub (contDiff_slideWeight m))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} (T : D.Tail c) {m Δ : ℝ} {q : ℝ × ℝ}

/-- The chart of a tail whose lower end is moved by `Δ` to the left along the centre line of
the bottom face, below the height `m`, and pushed towards the first coordinate direction while
it moves. -/
def passChart (m Δ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  T.chart q + (passBump m (q.2 + T.depth), -(Δ * slideWeight m (q.2 + T.depth)), 0)

/-- The chart of the passing band is smooth. -/
theorem contDiff_passChart (m Δ : ℝ) : ContDiff ℝ ∞ (T.passChart m Δ) := by
  unfold passChart
  have hz : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 + T.depth := contDiff_snd.add contDiff_const
  exact T.chart_contDiff.add (((contDiff_passBump m).comp hz).prodMk
    ((contDiff_const.mul ((contDiff_slideWeight m).comp hz)).neg.prodMk contDiff_const))

/-- The pass is horizontal: it does not change heights. -/
theorem passChart_height (m Δ : ℝ) (q : ℝ × ℝ) :
    (T.passChart m Δ q).2.2 = (T.chart q).2.2 := by
  simp [passChart]

/-- From the height `2 * m / 3` the chart is not changed. -/
theorem passChart_of_ge (hm : 0 < m) (h : 2 * m / 3 ≤ q.2 + T.depth) :
    T.passChart m Δ q = T.chart q := by
  unfold passChart
  rw [slideWeight_of_ge hm h, passBump_of_ge hm h, mul_zero]
  simp

/-- Above the height `2 * m / 3` the chart is not changed near a point. -/
theorem passChart_eventuallyEq (hm : 0 < m) (h : 2 * m / 3 < q.2 + T.depth) :
    T.passChart m Δ =ᶠ[𝓝 q] T.chart := by
  have ho : IsOpen {q : ℝ × ℝ | 2 * m / 3 < q.2 + T.depth} :=
    isOpen_lt continuous_const (continuous_snd.add continuous_const)
  filter_upwards [ho.mem_nhds h] with q' hq'
  exact T.passChart_of_ge hm (le_of_lt hq')

/-- Below the height `margin` the passing band is a strip over a plane curve. -/
theorem passChart_of_lt (h : q.2 + T.depth < T.margin) :
    T.passChart m Δ q = (1 / 2 + passBump m (q.2 + T.depth),
      T.shift + q.1 - Δ * slideWeight m (q.2 + T.depth), q.2 + T.depth) := by
  unfold passChart
  rw [T.chart_foot q (by linarith)]
  simp [sub_eq_add_neg]

/-- Up to the height `m / 3` the chart is translated by `Δ` to the left along the centre
line. -/
theorem passChart_of_le (hm : 0 < m) (hmT : m ≤ T.margin) (h : q.2 + T.depth ≤ m / 3) :
    T.passChart m Δ q = (1 / 2, T.shift - Δ + q.1, q.2 + T.depth) := by
  rw [T.passChart_of_lt (by linarith), slideWeight_of_le hm h, passBump_of_le hm h, mul_one,
    add_zero]
  congr 2
  ring

/-- The derivative of the chart of the passing band below the height `margin`. -/
theorem fderiv_passChart_of_lt (h : q.2 + T.depth < T.margin) (v : ℝ × ℝ) :
    fderiv ℝ (T.passChart m Δ) q v =
      (deriv (passBump m) (q.2 + T.depth) * v.2,
        v.1 - Δ * deriv (slideWeight m) (q.2 + T.depth) * v.2, v.2) := by
  have ho : IsOpen {q : ℝ × ℝ | q.2 + T.depth < T.margin} :=
    isOpen_lt (continuous_snd.add continuous_const) continuous_const
  have he : T.passChart m Δ =ᶠ[𝓝 q] fun q : ℝ × ℝ =>
      ((1 / 2 : ℝ) + passBump m (q.2 + T.depth),
        T.shift + q.1 - Δ * slideWeight m (q.2 + T.depth), q.2 + T.depth) := by
    filter_upwards [ho.mem_nhds h] with q' hq' using T.passChart_of_lt hq'
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 + T.depth) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd.add_const _
  have hw : HasFDerivAt (fun q : ℝ × ℝ => slideWeight m (q.2 + T.depth))
      (deriv (slideWeight m) (q.2 + T.depth) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have h1 : HasDerivAt (slideWeight m) (deriv (slideWeight m) (q.2 + T.depth))
        (q.2 + T.depth) := ((contDiff_slideWeight m).differentiable (by simp) _).hasDerivAt
    exact HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ => q.2 + T.depth)
      (h₂ := slideWeight m) q h1 h2
  have hb : HasFDerivAt (fun q : ℝ × ℝ => passBump m (q.2 + T.depth))
      (deriv (passBump m) (q.2 + T.depth) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have h1 : HasDerivAt (passBump m) (deriv (passBump m) (q.2 + T.depth))
        (q.2 + T.depth) := ((contDiff_passBump m).differentiable (by simp) _).hasDerivAt
    exact HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ => q.2 + T.depth)
      (h₂ := passBump m) q h1 h2
  have hd : HasFDerivAt (fun q : ℝ × ℝ =>
      ((1 / 2 : ℝ) + passBump m (q.2 + T.depth),
        T.shift + q.1 - Δ * slideWeight m (q.2 + T.depth), q.2 + T.depth))
      ((deriv (passBump m) (q.2 + T.depth) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ -
          Δ • deriv (slideWeight m) (q.2 + T.depth) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
    (hb.const_add (1 / 2 : ℝ)).prodMk
      (((hasFDerivAt_fst.const_add T.shift).sub (hw.const_mul Δ)).prodMk
        (hasFDerivAt_snd.add_const T.depth))
  rw [he.fderiv_eq, hd.fderiv]
  simp [mul_assoc]

/-- The chart of the passing band is an immersion below the height `margin`. -/
theorem injective_fderiv_passChart_of_lt (h : q.2 + T.depth < T.margin) :
    Function.Injective (fderiv ℝ (T.passChart m Δ) q) := by
  intro v v' hv
  rw [T.fderiv_passChart_of_lt h, T.fderiv_passChart_of_lt h] at hv
  have h2 : v.2 = v'.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv
  have h1 : v.1 - Δ * deriv (slideWeight m) (q.2 + T.depth) * v.2 =
      v'.1 - Δ * deriv (slideWeight m) (q.2 + T.depth) * v'.2 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hv
  rw [h2] at h1
  exact Prod.ext (by linarith) h2

/-- The chart of the passing band is an immersion where the chart is. -/
theorem injective_fderiv_passChart (hm : 0 < m) (hmT : m ≤ T.margin)
    (hq : Function.Injective (fderiv ℝ T.chart q)) :
    Function.Injective (fderiv ℝ (T.passChart m Δ) q) := by
  rcases lt_or_ge (2 * m / 3) (q.2 + T.depth) with h | h
  · rw [(T.passChart_eventuallyEq hm h).fderiv_eq]
    exact hq
  · exact T.injective_fderiv_passChart_of_lt (by linarith)

/-- Along the columns of the passing band the height increases where it does for the chart. -/
theorem fderiv_passChart_height (hm : 0 < m) (hmT : m ≤ T.margin)
    (hq : 0 < (fderiv ℝ T.chart q (0, 1)).2.2) :
    0 < (fderiv ℝ (T.passChart m Δ) q (0, 1)).2.2 := by
  rcases lt_or_ge (2 * m / 3) (q.2 + T.depth) with h | h
  · rw [(T.passChart_eventuallyEq hm h).fderiv_eq]
    exact hq
  · rw [T.fderiv_passChart_of_lt (by linarith)]
    exact one_pos

/-- The passing band lies in the open cube above its lower edge, if the translated foot lies
inside the centre line. -/
theorem passChart_mem_openCube (hm : 0 < m) (hmT : m ≤ T.margin) (hΔ : 0 ≤ Δ)
    (h0 : 0 < T.shift - Δ + T.column - T.halfWidth) (hq : q ∈ T.band) (hq' : -T.depth < q.2) :
    T.passChart m Δ q ∈ openCube := by
  have hc := T.chart_mem_openCube q hq hq'
  rcases lt_or_ge (q.2 + T.depth) (2 * m / 3) with h | h
  · rw [T.passChart_of_lt (by linarith)]
    rw [T.chart_foot q (by linarith)] at hc
    have hw0 := slideWeight_nonneg m (q.2 + T.depth)
    have hw1 := slideWeight_le_one m (q.2 + T.depth)
    have hb0 := passBump_nonneg m (q.2 + T.depth)
    have hb1 := passBump_le m (q.2 + T.depth)
    have hq1 : T.column - T.halfWidth ≤ q.1 ∧ q.1 ≤ T.column + T.halfWidth := hq.1
    have f1 := T.foot_lt
    have hΔw := mul_nonneg hΔ hw0
    have hΔw' : Δ * slideWeight m (q.2 + T.depth) ≤ Δ := mul_le_of_le_one_right hΔ hw1
    refine ⟨⟨?_, ?_, ?_⟩, hc.2⟩
    · exact ⟨by show (0 : ℝ) < 1 / 2 + passBump m (q.2 + T.depth); linarith,
        by show 1 / 2 + passBump m (q.2 + T.depth) < (1 : ℝ); linarith⟩
    · show 0 < T.shift + q.1 - Δ * slideWeight m (q.2 + T.depth)
      linarith
    · show T.shift + q.1 - Δ * slideWeight m (q.2 + T.depth) < 1
      linarith
  · rw [T.passChart_of_ge hm h]
    exact hc

/-! ### Injectivity and disjointness after a pass -/

/-- The chart of the passing band is injective on a set on which the chart is, if the points
of the set that are not low in the chart are not low in the cube. -/
theorem injOn_passChart (hm : 0 < m) (hmT : m < T.margin) {S : Set (ℝ × ℝ)}
    (hS : ∀ q ∈ S, m ≤ q.2 + T.depth → m ≤ (T.chart q).2.2) (hinj : InjOn T.chart S) :
    InjOn (T.passChart m Δ) S := by
  intro q hq q' hq' he
  have hz : (T.chart q).2.2 = (T.chart q').2.2 := by
    rw [← T.passChart_height m Δ q, ← T.passChart_height m Δ q', he]
  rcases lt_or_ge (q.2 + T.depth) m with h | h
  · rcases lt_or_ge (q'.2 + T.depth) m with h' | h'
    · rw [T.passChart_of_lt (by linarith), T.passChart_of_lt (by linarith)] at he
      have e2 : q.2 + T.depth = q'.2 + T.depth := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) he
      have e1 : T.shift + q.1 - Δ * slideWeight m (q.2 + T.depth) =
          T.shift + q'.1 - Δ * slideWeight m (q'.2 + T.depth) :=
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
    · rw [T.passChart_of_ge hm (by linarith), T.passChart_of_ge hm (by linarith)] at he
      exact hinj hq hq' he

/-- A point of the cube that is not in the image of a set under the chart is not in its image
under the chart of the passing band, if the points of the set that are low in the chart lie to
the right of the left edge of the band and the point is not, below the height `m`, to the right
of the left edge of the translated foot. -/
theorem notMem_image_passChart (hm : 0 < m) (hmT : m < T.margin) (hΔ : 0 ≤ Δ)
    {S : Set (ℝ × ℝ)} (hcol : ∀ q ∈ S, q.2 + T.depth < m → T.column - T.halfWidth ≤ q.1)
    {p : ℝ × ℝ × ℝ} (hp : p.2.2 < m → p.2.1 < T.shift - Δ + T.column - T.halfWidth)
    (h : p ∉ T.chart '' S) : p ∉ T.passChart m Δ '' S := by
  rintro ⟨q, hq, rfl⟩
  rcases lt_or_ge (q.2 + T.depth) m with hl | hl
  · have hq1 := hcol q hq hl
    have hw1 := slideWeight_le_one m (q.2 + T.depth)
    rw [T.passChart_of_lt (by linarith)] at hp
    have h3 : T.shift + q.1 - Δ * slideWeight m (q.2 + T.depth) <
        T.shift - Δ + T.column - T.halfWidth := hp hl
    have hΔw' : Δ * slideWeight m (q.2 + T.depth) ≤ Δ := mul_le_of_le_one_right hΔ hw1
    linarith
  · exact h ⟨q, hq, (T.passChart_of_ge hm (by linarith)).symm⟩

/-- The image of a set under the chart of a passing band stays disjoint from the image of a
set under the chart of another tail, if the block of the columns of the other tail lies to the
left of the translated foot, or to the right of the foot, or between them without meeting
either. -/
theorem disjoint_image_passChart {c₀ : Fin D.graph.coupons} (T₀ : D.Tail c₀) (hm : 0 < m)
    (hmT : m < T.margin) (hmT₀ : m < T₀.margin) (hΔ : 0 ≤ Δ) {S S₀ : Set (ℝ × ℝ)}
    (hS : ∀ q ∈ S, m ≤ q.2 + T.depth → m ≤ (T.chart q).2.2)
    (hS₀ : ∀ q ∈ S₀, m ≤ q.2 + T₀.depth → m ≤ (T₀.chart q).2.2)
    (hcol : ∀ q ∈ S, q.2 + T.depth < m →
      q.1 ∈ Icc (T.column - T.halfWidth) (T.column + T.halfWidth))
    (hcol₀ : ∀ q ∈ S₀, q.2 + T₀.depth < m →
      q.1 ∈ Icc (T₀.column - T₀.halfWidth) (T₀.column + T₀.halfWidth))
    (hsep : T₀.shift + T₀.column + T₀.halfWidth < T.shift - Δ + T.column - T.halfWidth ∨
      T.shift + T.column + T.halfWidth < T₀.shift + T₀.column - T₀.halfWidth ∨
      (T.shift - Δ + T.column + T.halfWidth < T₀.shift + T₀.column - T₀.halfWidth ∧
        T₀.shift + T₀.column + T₀.halfWidth < T.shift + T.column - T.halfWidth))
    (h : Disjoint (T.chart '' S) (T₀.chart '' S₀)) :
    Disjoint (T.passChart m Δ '' S) (T₀.chart '' S₀) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨q₀, hq₀, he⟩
  have hz : (T₀.chart q₀).2.2 = (T.chart q).2.2 := by
    rw [← T.passChart_height m Δ q, he]
  rcases lt_or_ge (q.2 + T.depth) m with hl | hl
  · rcases lt_or_ge (q₀.2 + T₀.depth) m with hl₀ | hl₀
    · rw [T.passChart_of_lt (by linarith), T₀.chart_foot q₀ (by linarith)] at he
      have e0 : (1 / 2 : ℝ) = 1 / 2 + passBump m (q.2 + T.depth) :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.1) he
      have e1 : T₀.shift + q₀.1 = T.shift + q.1 - Δ * slideWeight m (q.2 + T.depth) :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) he
      have hq1 := hcol q hq hl
      have hq1₀ := hcol₀ q₀ hq₀ hl₀
      have hw0 := slideWeight_nonneg m (q.2 + T.depth)
      have hw1 := slideWeight_le_one m (q.2 + T.depth)
      have hΔw := mul_nonneg hΔ hw0
      have hΔw' : Δ * slideWeight m (q.2 + T.depth) ≤ Δ := mul_le_of_le_one_right hΔ hw1
      rcases hsep with hs | hs | ⟨hs, hs'⟩
      · linarith [hq1.1, hq1₀.2]
      · linarith [hq1.2, hq1₀.1]
      · rcases passBump_eq_zero_iff.1 (by linarith : passBump m (q.2 + T.depth) = 0) with hw | hw
        · rw [hw, mul_zero] at e1
          linarith [hq1.1, hq1₀.2]
        · rw [hw, mul_one] at e1
          linarith [hq1.2, hq1₀.1]
    · have := hS₀ q₀ hq₀ hl₀
      rw [T.chart_height_of_lt (by linarith)] at hz
      linarith
  · rcases lt_or_ge (q₀.2 + T₀.depth) m with hl₀ | hl₀
    · have := hS q hq hl
      rw [T₀.chart_height_of_lt (q := q₀) (by linarith)] at hz
      linarith
    · rw [T.passChart_of_ge hm (by linarith)] at he
      exact Set.disjoint_left.1 h ⟨q, hq, rfl⟩ ⟨q₀, hq₀, he⟩

/-! ### The tail with its lower end passed to the left -/

/-- A tail whose foot is moved by `Δ` to the left along the centre line of the bottom face:
below the height `m / 3` the band is translated, between the heights `m / 3` and `2 * m / 3`
it leaves the plane `x = 1 / 2` towards the first coordinate direction, and from the height
`2 * m / 3` it is not changed. The height `m` is at most the margin of the tail, and the
translated foot lies inside the centre line. -/
def pass (m Δ : ℝ) (hm : 0 < m) (hmT : m ≤ T.margin) (hΔ : 0 ≤ Δ)
    (h0 : 0 < T.shift - Δ + T.column - T.halfWidth) : D.Tail c where
  chart := T.passChart m Δ
  column := T.column
  halfWidth := T.halfWidth
  depth := T.depth
  shift := T.shift - Δ
  margin := m / 3
  chart_contDiff := T.contDiff_passChart m Δ
  margin_pos := by positivity
  margin_lt := by linarith [T.margin_lt]
  halfWidth_pos := T.halfWidth_pos
  column_pos := T.column_pos
  lt_column := T.lt_column
  column_lt := T.column_lt
  chart_eq q hq := by
    rw [T.passChart_of_ge hm (by linarith [T.margin_lt]),
      T.chart_eq q (by linarith [T.margin_lt])]
  chart_foot q hq := T.passChart_of_le hm hmT (by linarith)
  foot_pos := h0
  foot_lt := by linarith [T.foot_lt]
  chart_immersion q hq := T.injective_fderiv_passChart hm hmT (T.chart_immersion q hq)
  chart_mem_openCube q hq hq' := T.passChart_mem_openCube hm hmT hΔ h0 hq hq'

section Pass

variable (hm : 0 < m) (hmT : m ≤ T.margin) (hΔ : 0 ≤ Δ)
  (h0 : 0 < T.shift - Δ + T.column - T.halfWidth)

/-- The chart of the tail with its lower end passed to the left. -/
@[simp] theorem pass_chart : (T.pass m Δ hm hmT hΔ h0).chart = T.passChart m Δ := rfl

/-- The pass keeps the middle column of the band. -/
@[simp] theorem pass_column : (T.pass m Δ hm hmT hΔ h0).column = T.column := rfl

/-- The pass keeps the width of the band. -/
@[simp] theorem pass_halfWidth : (T.pass m Δ hm hmT hΔ h0).halfWidth = T.halfWidth := rfl

/-- The pass keeps the depth of the band. -/
@[simp] theorem pass_depth : (T.pass m Δ hm hmT hΔ h0).depth = T.depth := rfl

/-- The pass moves the foot by `Δ` to the left. -/
@[simp] theorem pass_shift : (T.pass m Δ hm hmT hΔ h0).shift = T.shift - Δ := rfl

/-- The pass keeps the rectangle of the band in the chart. -/
@[simp] theorem pass_band : (T.pass m Δ hm hmT hΔ h0).band = T.band := rfl

/-- A tail with its lower end passed to the left descends if the tail does. -/
theorem isMonotone_pass (h : T.IsMonotone) : (T.pass m Δ hm hmT hΔ h0).IsMonotone :=
  fun q hq => T.fderiv_passChart_height hm hmT (h q hq)

end Pass

end Tail

namespace TailSystem

/-! ### Systems of tails with the same bands -/

section SameBands

variable {τ τ' : D.TailSystem}

/-- Two systems of tails whose bands have the same columns, widths and depths have the same
columns of the legs, the same plane curves of the continuations of the legs, the same fans and
the same bands in the charts. -/
theorem legCurve_eq_of_band_eq (h : ∀ d, (τ' d).column = (τ d).column ∧
    (τ' d).halfWidth = (τ d).halfWidth ∧ (τ' d).depth = (τ d).depth) :
    τ'.legColumn = τ.legColumn ∧ τ'.legCurve = τ.legCurve ∧ τ'.legTime = τ.legTime ∧
      (∀ d, τ'.core d = τ.core d) ∧ (∀ d, τ'.fan d = τ.fan d) ∧
      ∀ d, (τ' d).band = (τ d).band := by
  have hcol : τ'.legColumn = τ.legColumn := by
    funext ℓ
    unfold legColumn Tail.cableColumn
    rw [(h ℓ.coupon).1, (h ℓ.coupon).2.1]
    rfl
  have hcurve : τ'.legCurve = τ.legCurve := by
    funext ℓ s
    unfold legCurve
    rw [hcol]
    rfl
  have htime : τ'.legTime = τ.legTime := by
    funext ℓ
    unfold legTime
    rw [(h ℓ.coupon).2.2]
    rfl
  refine ⟨hcol, hcurve, htime, fun d => ?_, fun d => ?_, fun d => ?_⟩
  · unfold core
    rw [hcurve, htime]
  · unfold fan fanColumn
    rw [hcol, htime]
    refine iUnion_congr fun ℓ => iUnion_congr fun hℓ => ?_
    rw [(h ℓ.coupon).1]
  · unfold Tail.band
    rw [(h d).1, (h d).2.1, (h d).2.2]

end SameBands

variable (τ : D.TailSystem) {c c' : Fin D.graph.coupons} {m Δ : ℝ}

/-- The lower end of the tail of the coupon `c'` can be passed by `Δ` to the left, below the
height `m`, in front of the feet of the coupon `c`: the height `m` is the width of a collar of
the diagram in which its framing is the first coordinate direction, and is below the margins
of the tails; the feet of `c` stand between the translated feet of `c'` and the feet of `c'`,
and the feet of every other coupon stand to the left of the former or to the right of the
latter; the translated feet lie inside the centre line and to the right of the points of the
bottom of the diagram. -/
structure IsPass (c c' : Fin D.graph.coupons) (m Δ : ℝ) : Prop where
  collar : D.IsCollar m
  flat : A.IsCentred → ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (D.strand r t).2.2 ≤ m →
    D.framing r t = (1, 0, 0)
  lt_margin : ∀ d, m < (τ d).margin
  shift_pos : 0 < Δ
  foot_pos : 0 < τ.footLeft c' - Δ
  right : ∀ a ∈ A.pts, a.1.2 < τ.footLeft c' - Δ
  room : τ.footRight c' - Δ < τ.footLeft c
  order : τ.footRight c < τ.footLeft c'
  others : ∀ d, d ≠ c → d ≠ c' →
    τ.footRight d < τ.footLeft c' - Δ ∨ τ.footRight c' < τ.footLeft d

variable {τ}

namespace IsPass

variable (h : τ.IsPass c c' m Δ)

include h

/-- The height of a pass is positive. -/
theorem pos : 0 < m := h.collar.pos

/-- Up to the height `m` the ribbons of the diagram are vertical over the points of its
bottom. -/
theorem strand (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hle : (D.strand r s).2.2 ≤ m) :
    ∃ a ∈ A.pts, (D.strand r s).1 = a.1.1 ∧ (D.strand r s).2.1 = a.1.2 ∧
      (deriv (D.strand r) s).1 = 0 ∧ (deriv (D.strand r) s).2.1 = 0 := by
  have hz : (D.strand r s, (1 * outward (D.graph.dir r)) • deriv (D.strand r) s,
      (1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s, D.colouring.ribbon r) ∈
      D.figure.1 := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
  have key : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z ∈ D.figure.1 →
      z.1.2.2 ≤ m → z ∈ A.column := by
    intro z hz hzm
    have h1 := h.collar.bot z hzm one_pos
    rw [relevel_eq_self z rfl rfl] at h1
    exact (h1.1 hz).2
  obtain ⟨a, ha, x, -, y, -, e1, e2, e3, e4, -⟩ := key _ hz hle
  have ho := outward_ne_zero (D.graph.dir r)
  refine ⟨a, ha, e1, e2, ?_, ?_⟩
  · have e3' : 1 * outward (D.graph.dir r) * (deriv (D.strand r) s).1 = 0 := e3
    rw [one_mul] at e3'
    exact (mul_eq_zero.1 e3').resolve_left ho
  · have e4' : 1 * outward (D.graph.dir r) * (deriv (D.strand r) s).2.1 = 0 := e4
    rw [one_mul] at e4'
    exact (mul_eq_zero.1 e4').resolve_left ho

/-- The squares of the coupons lie above the height `m`. -/
theorem plaque (d : Fin D.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    m < (D.plaque d q).2.2 := by
  have hw : (unitSquare.domRestrict (D.plaque d), Arrow.mk (D.colouring.coupon d)) ∈
      D.figure.2 := ⟨d, rfl⟩
  exact (h.collar.coupon _ hw ⟨q, hq⟩).1

/-- The two coupons of a pass are different. -/
theorem ne : c ≠ c' := by
  rintro rfl
  have := h.order
  unfold footLeft footRight at this
  linarith [(τ c).halfWidth_pos]

end IsPass

open Classical in
/-- The system of tails in which the lower end of the tail of `c'` is passed by `Δ` to the
left, below the height `m`, in front of the feet of `c`. -/
def pass (h : τ.IsPass c c' m Δ) : D.TailSystem :=
  Function.update τ c' ((τ c').pass m Δ h.pos (h.lt_margin c').le h.shift_pos.le
    (by have := h.foot_pos; unfold footLeft at this; linarith))

namespace IsPass

variable (h : τ.IsPass c c' m Δ)

/-- The tail of `c'` in the new system is the passed tail. -/
theorem pass_self : pass h c' = (τ c').pass m Δ h.pos (h.lt_margin c').le h.shift_pos.le
    (by have := h.foot_pos; unfold footLeft at this; linarith) := by
  unfold pass
  exact Function.update_self ..

/-- The tails of the other coupons are not changed. -/
theorem pass_of_ne {d : Fin D.graph.coupons} (hd : d ≠ c') : pass h d = τ d := by
  unfold pass
  exact Function.update_of_ne hd ..

/-- The chart of the tail of `c'` in the new system. -/
@[simp] theorem pass_chart_self : (pass h c').chart = (τ c').passChart m Δ := by
  rw [h.pass_self]
  rfl

/-- The bands of the new system have the columns, the widths and the depths of the old
ones. -/
theorem pass_band_eq (d : Fin D.graph.coupons) : (pass h d).column = (τ d).column ∧
    (pass h d).halfWidth = (τ d).halfWidth ∧ (pass h d).depth = (τ d).depth := by
  rcases eq_or_ne d c' with rfl | hd
  · rw [h.pass_self]
    exact ⟨rfl, rfl, rfl⟩
  · rw [h.pass_of_ne hd]
    exact ⟨rfl, rfl, rfl⟩

/-- The new system has the fans of the old one. -/
@[simp] theorem pass_fan (d : Fin D.graph.coupons) : (pass h).fan d = τ.fan d :=
  (legCurve_eq_of_band_eq h.pass_band_eq).2.2.2.2.1 d

/-- The new system has the plane curves of the continuations of the old one. -/
@[simp] theorem pass_core (d : Fin D.graph.coupons) : (pass h).core d = τ.core d :=
  (legCurve_eq_of_band_eq h.pass_band_eq).2.2.2.1 d

/-- The new system has the rectangles of the bands of the old one. -/
@[simp] theorem pass_band (d : Fin D.graph.coupons) : (pass h d).band = (τ d).band :=
  (legCurve_eq_of_band_eq h.pass_band_eq).2.2.2.2.2 d

/-- The new system has the columns of the legs of the old one. -/
theorem pass_legColumn : (pass h).legColumn = τ.legColumn :=
  (legCurve_eq_of_band_eq h.pass_band_eq).1

/-- The new system has the plane curves of the legs of the old one. -/
theorem pass_legCurve : (pass h).legCurve = τ.legCurve :=
  (legCurve_eq_of_band_eq h.pass_band_eq).2.1

/-- The continuations of the legs of the new system take the same times. -/
theorem pass_legTime : (pass h).legTime = τ.legTime :=
  (legCurve_eq_of_band_eq h.pass_band_eq).2.2.1

/-- The block of the feet of `c'` is moved by `Δ` to the left. -/
theorem footLeft_pass_self : (pass h).footLeft c' = τ.footLeft c' - Δ := by
  unfold footLeft
  rw [h.pass_self]
  simp only [Tail.pass_shift, Tail.pass_column, Tail.pass_halfWidth]
  ring

/-- The block of the feet of `c'` is moved by `Δ` to the left. -/
theorem footRight_pass_self : (pass h).footRight c' = τ.footRight c' - Δ := by
  unfold footRight
  rw [h.pass_self]
  simp only [Tail.pass_shift, Tail.pass_column, Tail.pass_halfWidth]
  ring

/-- The blocks of the feet of the other coupons are not moved. -/
theorem footLeft_pass_of_ne {d : Fin D.graph.coupons} (hd : d ≠ c') :
    (pass h).footLeft d = τ.footLeft d := by
  unfold footLeft
  rw [h.pass_of_ne hd]

/-- The blocks of the feet of the other coupons are not moved. -/
theorem footRight_pass_of_ne {d : Fin D.graph.coupons} (hd : d ≠ c') :
    (pass h).footRight d = τ.footRight d := by
  unfold footRight
  rw [h.pass_of_ne hd]

/-- The tails of the new system descend if the tails of the system do. -/
theorem isMonotone_pass (hmono : ∀ d, (τ d).IsMonotone) (d : Fin D.graph.coupons) :
    (pass h d).IsMonotone := by
  rcases eq_or_ne d c' with rfl | hd
  · rw [h.pass_self]
    exact (τ d).isMonotone_pass _ _ _ _ (hmono d)
  · rw [h.pass_of_ne hd]
    exact hmono d

/-- The feet of the new system lie to the right of the points of the bottom. -/
theorem isRightFooted_pass (hr : τ.IsRightFooted) : (pass h).IsRightFooted := fun a ha d => by
  rcases eq_or_ne d c' with rfl | hd
  · rw [h.footLeft_pass_self]
    exact h.right a ha
  · rw [h.footLeft_pass_of_ne hd]
    exact hr a ha d

/-- **The new system is clear for all narrower bands**, if the system is and its tails
descend. -/
theorem isFanClear_pass (hτ : τ.IsFanClear) (hmono : ∀ d, (τ d).IsMonotone) :
    (pass h).IsFanClear := by
  have hS : ∀ d, ∀ q ∈ (τ d).region, m ≤ q.2 + (τ d).depth → m ≤ ((τ d).chart q).2.2 :=
    fun d q hq hle => (τ d).le_chart_height_of_mem_region (hmono d) h.pos.le (h.lt_margin d)
      (fun q hq => (h.plaque d hq).le) hq hle
  have hcol : ∀ d, ∀ q ∈ (τ d).region, q.2 + (τ d).depth < m →
      q.1 ∈ Icc ((τ d).column - (τ d).halfWidth) ((τ d).column + (τ d).halfWidth) :=
    fun d q hq hlt => (τ d).fst_mem_of_mem_region hq (hlt.trans (h.lt_margin d))
  have hband : ∀ d, (τ d).band ⊆ (τ d).region := fun d => (τ d).subset_region_right
  have hfan : ∀ d, τ.fan d ⊆ (τ d).region := τ.fan_subset_region
  -- the blocks of the feet of the other coupons and the passing band
  have hsep : ∀ d, d ≠ c' →
      (τ d).shift + (τ d).column + (τ d).halfWidth <
          (τ c').shift - Δ + (τ c').column - (τ c').halfWidth ∨
        (τ c').shift + (τ c').column + (τ c').halfWidth <
          (τ d).shift + (τ d).column - (τ d).halfWidth ∨
        ((τ c').shift - Δ + (τ c').column + (τ c').halfWidth <
            (τ d).shift + (τ d).column - (τ d).halfWidth ∧
          (τ d).shift + (τ d).column + (τ d).halfWidth <
            (τ c').shift + (τ c').column - (τ c').halfWidth) := by
    intro d hd
    rcases eq_or_ne d c with rfl | hdc
    · have h1 := h.room
      have h2 := h.order
      unfold footLeft footRight at h1 h2
      exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · rcases h.others d hdc hd with h1 | h1
      · unfold footLeft footRight at h1
        exact Or.inl (by linarith)
      · unfold footLeft footRight at h1
        exact Or.inr (Or.inl (by linarith))
  refine ⟨fun d r s hs => ?_, fun d d' hne => ?_, fun d => ?_⟩
  · rcases eq_or_ne d c' with rfl | hd
    · rw [h.pass_band, h.pass_chart_self]
      refine (τ d).notMem_image_passChart h.pos (h.lt_margin d) h.shift_pos.le
        (fun q hq _ => hq.1.1) (fun hlt => ?_) (hτ.strand_notMem d r s hs)
      obtain ⟨a, ha, -, e, -⟩ := h.strand r hs hlt.le
      have := h.right a ha
      unfold footLeft at this
      rw [e]
      linarith
    · rw [h.pass_band, h.pass_of_ne hd]
      exact hτ.strand_notMem d r s hs
  · rw [h.pass_band, h.pass_fan]
    rcases eq_or_ne d c' with rfl | hd
    · have hd' : d' ≠ d := hne.symm
      rw [h.pass_chart_self, h.pass_of_ne hd']
      exact (τ d).disjoint_image_passChart (τ d') h.pos (h.lt_margin d) (h.lt_margin d')
        h.shift_pos.le (fun q hq => hS d q (hband d hq)) (fun q hq => hS d' q (hfan d' hq))
        (fun q hq => hcol d q (hband d hq)) (fun q hq => hcol d' q (hfan d' hq))
        (hsep d' hd') (hτ.disjoint d d' hne)
    · rw [h.pass_of_ne hd]
      rcases eq_or_ne d' c' with rfl | hd'
      · rw [h.pass_chart_self]
        exact ((τ d').disjoint_image_passChart (τ d) h.pos (h.lt_margin d') (h.lt_margin d)
          h.shift_pos.le (fun q hq => hS d' q (hfan d' hq)) (fun q hq => hS d q (hband d hq))
          (fun q hq => hcol d' q (hfan d' hq)) (fun q hq => hcol d q (hband d hq))
          (hsep d hd) (hτ.disjoint d d' hne).symm).symm
      · rw [h.pass_of_ne hd']
        exact hτ.disjoint d d' hne
  · rw [h.pass_band, h.pass_fan]
    rcases eq_or_ne d c' with rfl | hd
    · rw [h.pass_chart_self]
      refine (τ d).injOn_passChart h.pos (h.lt_margin d) (fun q hq => hS d q ?_) (hτ.injOn d)
      rcases hq with hq | hq
      · exact hfan d hq
      · exact hband d hq
    · rw [h.pass_of_ne hd]
      exact hτ.injOn d

/-- **In the order of the feet of the new system the two coupons are exchanged.** -/
theorem isFootOrder_pass {l₁ l₂ : List (Fin D.graph.coupons)}
    (hσ : τ.IsFootOrder (l₁ ++ c :: c' :: l₂)) :
    (pass h).IsFootOrder (l₁ ++ c' :: c :: l₂) := by
  have hlt : ∀ d, τ.footLeft d < τ.footRight d := fun d => by
    unfold footLeft footRight
    linarith [(τ d).halfWidth_pos]
  obtain ⟨hall, hp⟩ := hσ
  rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hp
  obtain ⟨hp₁, ⟨hc, hc', hp₂⟩, hp₁₂⟩ := hp
  have hne₁ : ∀ d ∈ l₁, d ≠ c' := by
    rintro d hd rfl
    have := hp₁₂ d hd d (by simp)
    linarith [hlt d]
  have hne₂ : ∀ d ∈ l₂, d ≠ c' := by
    rintro d hd rfl
    have := hc' d hd
    linarith [hlt d]
  have hcc : c ≠ c' := h.ne
  refine ⟨fun d => ?_, ?_⟩
  · have := hall d
    simp only [List.mem_append, List.mem_cons] at this ⊢
    tauto
  · rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · refine hp₁.imp_of_mem fun {a b} ha hb hab => ?_
      rw [h.footRight_pass_of_ne (hne₁ a ha), h.footLeft_pass_of_ne (hne₁ b hb)]
      exact hab
    · intro b hb
      rw [h.footRight_pass_self]
      rcases List.mem_cons.1 hb with hb | hb
      · rw [hb, h.footLeft_pass_of_ne hcc]
        exact h.room
      · rw [h.footLeft_pass_of_ne (hne₂ b hb)]
        linarith [hc' b hb, h.shift_pos]
    · intro b hb
      rw [h.footRight_pass_of_ne hcc, h.footLeft_pass_of_ne (hne₂ b hb)]
      exact hc b (List.mem_cons_of_mem _ hb)
    · refine hp₂.imp_of_mem fun {a b} ha hb hab => ?_
      rw [h.footRight_pass_of_ne (hne₂ a ha), h.footLeft_pass_of_ne (hne₂ b hb)]
      exact hab
    · intro a ha b hb
      rw [h.footRight_pass_of_ne (hne₁ a ha)]
      rcases List.mem_cons.1 hb with hb | hb
      · rw [hb, h.footLeft_pass_self]
        have hac : a ≠ c := by
          rintro rfl
          have := hp₁₂ a ha a (by simp)
          linarith [hlt a]
        rcases h.others a hac (hne₁ a ha) with h1 | h1
        · exact h1
        · have := hp₁₂ a ha c' (by simp)
          linarith [hlt a, hlt c']
      · rcases List.mem_cons.1 hb with hb | hb
        · rw [hb, h.footLeft_pass_of_ne hcc]
          exact hp₁₂ a ha c (by simp)
        · rw [h.footLeft_pass_of_ne (hne₂ b hb)]
          exact hp₁₂ a ha b (by simp [hb])

end IsPass

/-- **A tail can be passed in front of the feet of the coupon before it.** Let the coupons be
listed in the order of their feet, `c'` directly after `c`, and let the block of the feet of
`c'`, moved by `Δ` to the left, lie inside the centre line, to the right of the points of the
bottom of the diagram and of the feet of the coupons before `c`, and to the left of the feet of
`c`. Then the lower end of the tail of `c'` can be passed by `Δ` to the left in front of the
feet of `c`, below some height inside a given collar of the diagram in which its framing is the
first coordinate direction. -/
theorem exists_isPass (τ : D.TailSystem) {l₁ l₂ : List (Fin D.graph.coupons)}
    (hσ : τ.IsFootOrder (l₁ ++ c :: c' :: l₂)) (hΔ : 0 < Δ) (h0 : 0 < τ.footLeft c' - Δ)
    (hright : ∀ a ∈ A.pts, a.1.2 < τ.footLeft c' - Δ)
    (hroom : τ.footRight c' - Δ < τ.footLeft c)
    (hl₁ : ∀ d ∈ l₁, τ.footRight d < τ.footLeft c' - Δ) {m₀ : ℝ} (hm₀ : D.IsCollar m₀)
    (hflat : A.IsCentred → ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (D.strand r t).2.2 ≤ m₀ →
      D.framing r t = (1, 0, 0)) :
    ∃ m, τ.IsPass c c' m Δ := by
  -- a height below the margins of the tails
  obtain ⟨m₁, hm₁, hmarg⟩ : ∃ m₁ > 0, ∀ d, m₁ < (τ d).margin := by
    rcases isEmpty_or_nonempty (Fin D.graph.coupons) with hE | hN
    · exact ⟨1, one_pos, fun d => isEmptyElim d⟩
    · obtain ⟨d₀, hd₀⟩ := Finite.exists_min fun d => (τ d).margin
      exact ⟨(τ d₀).margin / 2, half_pos (τ d₀).margin_pos, fun d =>
        lt_of_lt_of_le (half_lt_self (τ d₀).margin_pos) (hd₀ d)⟩
  obtain ⟨hall, hp⟩ := hσ
  rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hp
  obtain ⟨-, ⟨hc, hc', -⟩, -⟩ := hp
  refine ⟨min m₀ m₁, hm₀.mono (lt_min hm₀.pos hm₁) (min_le_left _ _),
    fun hA r t ht hle => hflat hA r t ht (hle.trans (min_le_left _ _)),
    fun d => lt_of_le_of_lt (min_le_right _ _) (hmarg d), hΔ, h0, hright, hroom,
    hc c' (by simp), fun d hdc hdc' => ?_⟩
  have := hall d
  simp only [List.mem_append, List.mem_cons] at this
  rcases this with hd | hd | hd | hd
  · exact Or.inl (hl₁ d hd)
  · exact absurd hd hdc
  · exact absurd hd hdc'
  · exact Or.inr (hc' d hd)

end TailSystem

end Diagram

end RibbonGraphB

end
