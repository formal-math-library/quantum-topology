/-
Tails whose bands are ruled by horizontal segments below a height.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.ClearFamily
import Canon.Lemmas.Analysis.PlanePartials

/-!
# Ruled tails

A tail of a coupon of a ribbon diagram is ruled below a height of its chart if, below that
height, the rows of the band are horizontal straight segments and the second coordinate of the
chart is the height in the cube: the chart is
`(q₁, q₂) ↦ (K z + (q₁ - column) • w z, z)` with `z = q₂ + depth`, for a curve `K` of the plane
(the core, as a function of the height) and a field `w` of vectors of the plane (the rows).
The continuations of the legs then run, in their lower parts, along the graphs over the height
`z ↦ (K z + ξ • w z, z)`, for the offsets `ξ` of their columns from the middle column.

The core and the rows of a ruled tail can be replaced by any other core and rows that agree
with them near the top of the ruled part and near the foot: the result is again a tail, with
the same columns, width, depth and foot. If a system of tails is separated, the system with one
tail replaced in this way is separated as soon as the new lower parts of the continuations miss
the ribbons of the diagram, the continuations of the other coupons and the upper parts of the
continuations of the same coupon.

## Main definitions and results

* `RibbonGraphB.atHeight`: the point of space over a point of the plane at a height.
* `RibbonGraphB.Diagram.Tail.IsRuled`: the tail is ruled below a height of its chart.
* `RibbonGraphB.Diagram.Tail.rule`: the tail with its core and rows replaced.
* `RibbonGraphB.Diagram.TailSystem.staticSet`: the ribbons, the continuations of the other
  coupons and the upper parts of the continuations of one coupon.
* `RibbonGraphB.Diagram.TailSystem.IsSeparated.update_rule`: the criterion of separation.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The point of space over the point `v` of the plane at the height `z`. -/
def atHeight (v : ℝ × ℝ) (z : ℝ) : ℝ × ℝ × ℝ :=
  (v.1, v.2, z)

@[simp] theorem atHeight_fst (v : ℝ × ℝ) (z : ℝ) : (atHeight v z).1 = v.1 := rfl

@[simp] theorem atHeight_snd_fst (v : ℝ × ℝ) (z : ℝ) : (atHeight v z).2.1 = v.2 := rfl

@[simp] theorem atHeight_snd_snd (v : ℝ × ℝ) (z : ℝ) : (atHeight v z).2.2 = z := rfl

theorem atHeight_add (v v' : ℝ × ℝ) (z z' : ℝ) :
    atHeight v z + atHeight v' z' = atHeight (v + v') (z + z') := rfl

theorem atHeight_smul (a : ℝ) (v : ℝ × ℝ) (z : ℝ) :
    a • atHeight v z = atHeight (a • v) (a * z) := rfl

theorem atHeight_injective {v v' : ℝ × ℝ} {z z' : ℝ} (h : atHeight v z = atHeight v' z') :
    v = v' ∧ z = z' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  exact ⟨Prod.ext h1 h2, h3⟩

theorem contDiff_atHeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ × ℝ}
    {g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => atHeight (f x) (g x) :=
  hf.fst.prodMk (hf.snd.prodMk hg)

/-- The chart of a band ruled by the rows `w` along the core `K`, around the column `x₀`, at
the depth `d`. -/
def ruledChart (x₀ d : ℝ) (K w : ℝ → ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  atHeight (K (q.2 + d) + (q.1 - x₀) • w (q.2 + d)) (q.2 + d)

theorem contDiff_ruledChart {x₀ d : ℝ} {K w : ℝ → ℝ × ℝ} (hK : ContDiff ℝ ∞ K)
    (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (ruledChart x₀ d K w) := by
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 + d := contDiff_snd.add contDiff_const
  exact contDiff_atHeight ((hK.comp h2).add ((contDiff_fst.sub contDiff_const).smul (hw.comp h2)))
    h2

/-- The derivative of a ruled chart along a row is the row. -/
theorem fderiv_ruledChart_one_zero {x₀ d : ℝ} {K w : ℝ → ℝ × ℝ} (hK : ContDiff ℝ ∞ K)
    (hw : ContDiff ℝ ∞ w) (q : ℝ × ℝ) :
    fderiv ℝ (ruledChart x₀ d K w) q (1, 0) = atHeight (w (q.2 + d)) 0 := by
  have hd : DifferentiableAt ℝ (ruledChart x₀ d K w) (q.1, q.2) :=
    (contDiff_ruledChart hK hw).differentiable (by simp) _
  refine fderiv_apply_one_zero hd ?_
  have h1 : HasDerivAt (fun t : ℝ => K (q.2 + d) + (t - x₀) • w (q.2 + d)) (w (q.2 + d)) q.1 := by
    have := ((hasDerivAt_id q.1).sub_const x₀).smul_const (w (q.2 + d))
    simpa using this.const_add (K (q.2 + d))
  exact h1.fst.prodMk (h1.snd.prodMk (hasDerivAt_const q.1 (q.2 + d)))

/-- The derivative of a ruled chart raises the height by the second coordinate. -/
theorem fderiv_ruledChart_height {x₀ d : ℝ} {K w : ℝ → ℝ × ℝ} (hK : ContDiff ℝ ∞ K)
    (hw : ContDiff ℝ ∞ w) (q v : ℝ × ℝ) : (fderiv ℝ (ruledChart x₀ d K w) q v).2.2 = v.2 := by
  have hd : HasFDerivAt (ruledChart x₀ d K w) (fderiv ℝ (ruledChart x₀ d K w) q) q :=
    ((contDiff_ruledChart hK hw).differentiable (by simp) q).hasFDerivAt
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (ruledChart x₀ d K w q).2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (fderiv ℝ (ruledChart x₀ d K w) q))) q := hd.snd.snd
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => (ruledChart x₀ d K w q).2.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd.add_const d
  have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (h1.unique h2)
  simpa using this

/-- A ruled chart is an immersion where the row does not vanish. -/
theorem injective_fderiv_ruledChart {x₀ d : ℝ} {K w : ℝ → ℝ × ℝ} (hK : ContDiff ℝ ∞ K)
    (hw : ContDiff ℝ ∞ w) {q : ℝ × ℝ} (h : w (q.2 + d) ≠ 0) :
    Function.Injective (fderiv ℝ (ruledChart x₀ d K w) q) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h2 : v.2 = 0 := by
    rw [← fderiv_ruledChart_height hK hw q v, hv]
    rfl
  have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) := by
    ext
    · simp
    · simp [h2]
  rw [e, map_smul, fderiv_ruledChart_one_zero hK hw, atHeight_smul] at hv
  have h1 : v.1 • w (q.2 + d) = 0 := (atHeight_injective (v' := 0) (z' := 0) hv).1
  rcases smul_eq_zero.1 h1 with h0 | h0
  · rw [e, h0, zero_smul]
  · exact absurd h0 h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} (T : D.Tail c)

/-- The tail is ruled below the height `t₁` of its chart: there the rows of the band are
horizontal straight segments with the directions `w` along the core `K`, both given as
functions of the height in the cube, and the second coordinate of the chart is the height
counted from the lower edge of the band. -/
structure IsRuled (t₁ : ℝ) (K w : ℝ → ℝ × ℝ) : Prop where
  contDiff_core : ContDiff ℝ ∞ K
  contDiff_row : ContDiff ℝ ∞ w
  neg_depth_lt : -T.depth < t₁
  lt_zero : t₁ < 0
  chart_eq : ∀ q : ℝ × ℝ, q.2 ≤ t₁ → T.chart q = ruledChart T.column T.depth K w q

namespace IsRuled

variable {T} {t₁ : ℝ} {K w : ℝ → ℝ × ℝ}

theorem chart_eventuallyEq (h : T.IsRuled t₁ K w) {q : ℝ × ℝ} (hq : q.2 < t₁) :
    T.chart =ᶠ[𝓝 q] ruledChart T.column T.depth K w := by
  have ho : IsOpen {q : ℝ × ℝ | q.2 < t₁} := isOpen_lt continuous_snd continuous_const
  filter_upwards [ho.mem_nhds hq] with q' hq'
  exact h.chart_eq q' (le_of_lt hq')

/-- The rows of a ruled tail do not vanish. -/
theorem row_ne_zero (h : T.IsRuled t₁ K w) {z : ℝ} (h0 : 0 ≤ z) (hz : z < t₁ + T.depth) :
    w z ≠ 0 := by
  intro hw
  have hq : ((T.column, z - T.depth) : ℝ × ℝ).2 < t₁ := by simp only; linarith
  have hmem : ((T.column, z - T.depth) : ℝ × ℝ) ∈ unitSquare ∪
      Icc (T.column - T.halfWidth) (T.column + T.halfWidth) ×ˢ Icc (-T.depth) 0 :=
    Or.inr ⟨⟨by simp only; linarith [T.halfWidth_pos], by simp only; linarith [T.halfWidth_pos]⟩,
      ⟨by simp only; linarith, by simp only; linarith [h.lt_zero]⟩⟩
  have hinj := T.chart_immersion _ hmem
  rw [(h.chart_eventuallyEq hq).fderiv_eq] at hinj
  have h1 := fderiv_ruledChart_one_zero (x₀ := T.column) (d := T.depth) h.contDiff_core
    h.contDiff_row (T.column, z - T.depth)
  simp only [sub_add_cancel, hw] at h1
  have h2 : ((1 : ℝ), (0 : ℝ)) = 0 := hinj (by rw [h1, map_zero]; rfl)
  simpa using congrArg Prod.fst h2

/-- Near the foot the core of a ruled tail is the point over the foot of the middle column and
the rows are the direction of the centre line. -/
theorem foot (h : T.IsRuled t₁ K w) {z : ℝ} (hz : z < T.margin) (hz' : z ≤ t₁ + T.depth) :
    K z = (1 / 2, T.shift + T.column) ∧ w z = (0, 1) := by
  have key : ∀ x : ℝ, K z + (x - T.column) • w z = (1 / 2, T.shift + x) := by
    intro x
    have h1 := h.chart_eq (x, z - T.depth) (by simp only; linarith)
    rw [T.chart_foot (x, z - T.depth) (by simp only; linarith)] at h1
    simp only [ruledChart, sub_add_cancel] at h1
    exact (atHeight_injective (v := (1 / 2, T.shift + x)) (z := z) h1).1.symm
  have h0 := key T.column
  rw [sub_self, zero_smul, add_zero] at h0
  have h1 := key (T.column + 1)
  rw [h0, add_sub_cancel_left, one_smul] at h1
  refine ⟨h0, ?_⟩
  have e : w z = ((1 / 2 : ℝ), T.shift + (T.column + 1)) - (1 / 2, T.shift + T.column) := by
    rw [← h1, add_sub_cancel_left]
  rw [e]
  ext <;> simp

/-- The rows of the ruled part of a tail lie over the open square, above the lower edge of the
band. -/
theorem add_smul_mem_openSquare (h : T.IsRuled t₁ K w) {z : ℝ} (h0 : 0 < z)
    (hz : z ≤ t₁ + T.depth) {ξ : ℝ} (hξ : ξ ∈ Icc (-T.halfWidth) T.halfWidth) :
    K z + ξ • w z ∈ openSquare := by
  have hq : ((T.column + ξ, z - T.depth) : ℝ × ℝ) ∈
      Icc (T.column - T.halfWidth) (T.column + T.halfWidth) ×ˢ Icc (-T.depth) 0 :=
    ⟨⟨by simp only; linarith [hξ.1], by simp only; linarith [hξ.2]⟩,
      ⟨by simp only; linarith, by simp only; linarith [h.lt_zero]⟩⟩
  have hc := T.chart_mem_openCube _ hq (by simp only; linarith)
  rw [h.chart_eq _ (by simp only; linarith)] at hc
  simp only [ruledChart, sub_add_cancel, add_sub_cancel_left] at hc
  exact hc.1

end IsRuled

/-! ### Replacing the core and the rows of a ruled tail -/

/-- The chart of a tail with the core `K` and the rows `w` of its ruled part replaced by `K'`
and `w'`. -/
def ruleChart (K w K' w' : ℝ → ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  T.chart q + atHeight (K' (q.2 + T.depth) - K (q.2 + T.depth) +
    (q.1 - T.column) • (w' (q.2 + T.depth) - w (q.2 + T.depth))) 0

variable {T} {t₁ : ℝ} {K w K' w' : ℝ → ℝ × ℝ}

theorem contDiff_ruleChart (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) (hK' : ContDiff ℝ ∞ K')
    (hw' : ContDiff ℝ ∞ w') : ContDiff ℝ ∞ (T.ruleChart K w K' w') := by
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 + T.depth := contDiff_snd.add contDiff_const
  exact T.chart_contDiff.add (contDiff_atHeight (((hK'.comp h2).sub (hK.comp h2)).add
    ((contDiff_fst.sub contDiff_const).smul ((hw'.comp h2).sub (hw.comp h2)))) contDiff_const)

/-- Where the new core and rows are the old ones, the chart is not changed. -/
theorem ruleChart_of_eq {q : ℝ × ℝ} (hK : K' (q.2 + T.depth) = K (q.2 + T.depth))
    (hw : w' (q.2 + T.depth) = w (q.2 + T.depth)) : T.ruleChart K w K' w' q = T.chart q := by
  unfold ruleChart
  rw [hK, hw, sub_self, sub_self, smul_zero, add_zero]
  show T.chart q + 0 = T.chart q
  rw [add_zero]

/-- In the ruled part the new chart is ruled by the new rows along the new core. -/
theorem ruleChart_of_le (h : T.IsRuled t₁ K w) {q : ℝ × ℝ} (hq : q.2 ≤ t₁) :
    T.ruleChart K w K' w' q = ruledChart T.column T.depth K' w' q := by
  unfold ruleChart
  rw [h.chart_eq q hq]
  unfold ruledChart
  rw [atHeight_add, add_zero]
  congr 1
  module

/-- The tail with the core and the rows of its ruled part replaced. The new core `K'` and rows
`w'` agree with the old ones from a height `z₁` below the top of the ruled part and below a
height `m` near the foot, the new rows do not vanish, and the new band lies over the open
square. The columns, the width, the depth and the foot of the tail are not changed. -/
def rule (h : T.IsRuled t₁ K w) (K' w' : ℝ → ℝ × ℝ) (hK' : ContDiff ℝ ∞ K')
    (hw' : ContDiff ℝ ∞ w') {z₁ m : ℝ} (hz₁ : z₁ < t₁ + T.depth)
    (htop : ∀ z, z₁ ≤ z → K' z = K z ∧ w' z = w z) (hm : 0 < m)
    (hfoot : ∀ z, z < m → K' z = K z ∧ w' z = w z) (hrow : ∀ z ∈ Icc 0 z₁, w' z ≠ 0)
    (hsq : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-T.halfWidth) T.halfWidth, K' z + ξ • w' z ∈ openSquare) :
    D.Tail c where
  chart := T.ruleChart K w K' w'
  column := T.column
  halfWidth := T.halfWidth
  depth := T.depth
  shift := T.shift
  margin := min T.margin (min m (T.depth - z₁))
  chart_contDiff := contDiff_ruleChart h.contDiff_core h.contDiff_row hK' hw'
  margin_pos := lt_min T.margin_pos (lt_min hm (by linarith [h.lt_zero]))
  margin_lt := lt_of_le_of_lt (min_le_left _ _) T.margin_lt
  halfWidth_pos := T.halfWidth_pos
  column_pos := T.column_pos
  lt_column := T.lt_column
  column_lt := T.column_lt
  chart_eq q hq := by
    have h1 : min T.margin (min m (T.depth - z₁)) ≤ T.depth - z₁ :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : min T.margin (min m (T.depth - z₁)) ≤ T.margin := min_le_left _ _
    obtain ⟨e1, e2⟩ := htop (q.2 + T.depth) (by linarith)
    rw [ruleChart_of_eq e1 e2]
    exact T.chart_eq q (by linarith)
  chart_foot q hq := by
    have h1 : min T.margin (min m (T.depth - z₁)) ≤ m :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h2 : min T.margin (min m (T.depth - z₁)) ≤ T.margin := min_le_left _ _
    obtain ⟨e1, e2⟩ := hfoot (q.2 + T.depth) (by linarith)
    rw [ruleChart_of_eq e1 e2]
    exact T.chart_foot q (by linarith)
  foot_pos := T.foot_pos
  foot_lt := T.foot_lt
  chart_immersion q hq := by
    rcases lt_or_ge z₁ (q.2 + T.depth) with hlt | hge
    · have ho : IsOpen {q : ℝ × ℝ | z₁ < q.2 + T.depth} :=
        isOpen_lt continuous_const (continuous_snd.add continuous_const)
      have he : T.ruleChart K w K' w' =ᶠ[𝓝 q] T.chart := by
        filter_upwards [ho.mem_nhds hlt] with q' hq'
        obtain ⟨e1, e2⟩ := htop (q'.2 + T.depth) (le_of_lt hq')
        exact ruleChart_of_eq e1 e2
      rw [he.fderiv_eq]
      exact T.chart_immersion q hq
    · have hq1 : q.2 < t₁ := by linarith
      have ho : IsOpen {q : ℝ × ℝ | q.2 < t₁} := isOpen_lt continuous_snd continuous_const
      have he : T.ruleChart K w K' w' =ᶠ[𝓝 q] ruledChart T.column T.depth K' w' := by
        filter_upwards [ho.mem_nhds hq1] with q' hq'
        exact ruleChart_of_le h (le_of_lt hq')
      rw [he.fderiv_eq]
      have h0 : 0 ≤ q.2 + T.depth := by
        rcases hq with hq | hq
        · have : (0 : ℝ) ≤ q.2 := hq.2.1
          linarith [h.lt_zero]
        · have : -T.depth ≤ q.2 := hq.2.1
          linarith
      exact injective_fderiv_ruledChart hK' hw' (hrow _ ⟨h0, hge⟩)
  chart_mem_openCube q hq hq' := by
    have hc := T.chart_mem_openCube q hq hq'
    rcases lt_or_ge z₁ (q.2 + T.depth) with hlt | hge
    · obtain ⟨e1, e2⟩ := htop (q.2 + T.depth) (le_of_lt hlt)
      rw [ruleChart_of_eq e1 e2]
      exact hc
    · have hq1 : q.2 ≤ t₁ := by linarith
      rw [ruleChart_of_le h hq1]
      rw [h.chart_eq q hq1] at hc
      have hξ : q.1 - T.column ∈ Icc (-T.halfWidth) T.halfWidth := by
        have : T.column - T.halfWidth ≤ q.1 ∧ q.1 ≤ T.column + T.halfWidth := hq.1
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      exact ⟨hsq _ ⟨by linarith, hge⟩ _ hξ, hc.2⟩

section Rule

variable (h : T.IsRuled t₁ K w) (hK' : ContDiff ℝ ∞ K') (hw' : ContDiff ℝ ∞ w') {z₁ m : ℝ}
  (hz₁ : z₁ < t₁ + T.depth) (htop : ∀ z, z₁ ≤ z → K' z = K z ∧ w' z = w z) (hm : 0 < m)
  (hfoot : ∀ z, z < m → K' z = K z ∧ w' z = w z) (hrow : ∀ z ∈ Icc 0 z₁, w' z ≠ 0)
  (hsq : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-T.halfWidth) T.halfWidth, K' z + ξ • w' z ∈ openSquare)

@[simp] theorem rule_chart :
    (T.rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq).chart = T.ruleChart K w K' w' := rfl

@[simp] theorem rule_column :
    (T.rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq).column = T.column := rfl

@[simp] theorem rule_halfWidth :
    (T.rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq).halfWidth = T.halfWidth := rfl

@[simp] theorem rule_depth :
    (T.rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq).depth = T.depth := rfl

@[simp] theorem rule_shift :
    (T.rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq).shift = T.shift := rfl

/-- The tail with its core and rows replaced is ruled, below the same height, by the new rows
along the new core. -/
theorem isRuled_rule : (T.rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq).IsRuled t₁ K' w' where
  contDiff_core := hK'
  contDiff_row := hw'
  neg_depth_lt := h.neg_depth_lt
  lt_zero := h.lt_zero
  chart_eq _ hq := ruleChart_of_le h hq

/-- From the height `z₁` the chart of the tail is not changed. -/
theorem rule_chart_of_ge {q : ℝ × ℝ} (hq : z₁ ≤ q.2 + T.depth) :
    (T.rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq).chart q = T.chart q :=
  ruleChart_of_eq (htop _ hq).1 (htop _ hq).2

/-- Below the height `m` the chart of the tail is not changed. -/
theorem rule_chart_of_lt {q : ℝ × ℝ} (hq : q.2 + T.depth < m) :
    (T.rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq).chart q = T.chart q :=
  ruleChart_of_eq (hfoot _ hq).1 (hfoot _ hq).2

/-- Replacing the core and the rows by themselves does not change the chart. -/
theorem ruleChart_self : T.ruleChart K w K w = T.chart :=
  funext fun _ => ruleChart_of_eq rfl rfl

/-- A tail with its core and rows replaced descends as the tail does. -/
theorem isMonotone_rule (hT : T.IsMonotone) :
    (T.rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq).IsMonotone := by
  intro q hq
  rcases lt_or_ge z₁ (q.2 + T.depth) with hlt | hge
  · have ho : IsOpen {q : ℝ × ℝ | z₁ < q.2 + T.depth} :=
      isOpen_lt continuous_const (continuous_snd.add continuous_const)
    have he : T.ruleChart K w K' w' =ᶠ[𝓝 q] T.chart := by
      filter_upwards [ho.mem_nhds hlt] with q' hq'
      exact ruleChart_of_eq (htop _ (le_of_lt hq')).1 (htop _ (le_of_lt hq')).2
    rw [rule_chart, he.fderiv_eq]
    exact hT q hq
  · have hq1 : q.2 < t₁ := by linarith
    have ho : IsOpen {q : ℝ × ℝ | q.2 < t₁} := isOpen_lt continuous_snd continuous_const
    have he : T.ruleChart K w K' w' =ᶠ[𝓝 q] ruledChart T.column T.depth K' w' := by
      filter_upwards [ho.mem_nhds hq1] with q' hq'
      exact ruleChart_of_le h (le_of_lt hq')
    rw [rule_chart, he.fderiv_eq, fderiv_ruledChart_height hK' hw']
    exact one_pos

end Rule

end Tail

namespace TailSystem

variable {τ : D.TailSystem} {c : Fin D.graph.coupons}

/-! ### Replacing one tail of a system -/

/-- The continuation of a leg in the chart of its coupon depends only on the column and the
width of the band of the coupon. -/
theorem legCurve_eq_of_column_eq {τ τ' : D.TailSystem} (ℓ : D.graph.Leg)
    (hcol : (τ ℓ.coupon).column = (τ' ℓ.coupon).column)
    (hw : (τ ℓ.coupon).halfWidth = (τ' ℓ.coupon).halfWidth) : τ.legCurve ℓ = τ'.legCurve ℓ := by
  have hc : τ.legColumn ℓ = τ'.legColumn ℓ := by
    unfold legColumn Tail.cableColumn
    rw [hcol, hw]
    rfl
  funext s
  unfold legCurve
  rw [hc]
  rfl

theorem legTime_eq_of_depth_eq {τ τ' : D.TailSystem} (ℓ : D.graph.Leg)
    (hd : (τ ℓ.coupon).depth = (τ' ℓ.coupon).depth) : τ.legTime ℓ = τ'.legTime ℓ := by
  unfold legTime
  rw [hd]
  rfl

/-- The plane curves of the continuations of a coupon depend only on the columns, the widths and
the depths of the bands. -/
theorem core_eq_of_column_eq {τ τ' : D.TailSystem} (c : Fin D.graph.coupons)
    (hcol : (τ c).column = (τ' c).column) (hw : (τ c).halfWidth = (τ' c).halfWidth)
    (hd : (τ c).depth = (τ' c).depth) : τ.core c = τ'.core c := by
  unfold core
  refine iUnion_congr fun ℓ => iUnion_congr fun hℓ => ?_
  subst hℓ
  rw [legCurve_eq_of_column_eq ℓ hcol hw, legTime_eq_of_depth_eq ℓ hd]

section Update

variable (τ) {T : D.Tail c}

theorem update_column (hcol : T.column = (τ c).column) (c' : Fin D.graph.coupons) :
    (Function.update τ c T c').column = (τ c').column := by
  rcases eq_or_ne c' c with rfl | hne
  · rw [Function.update_self, hcol]
  · rw [Function.update_of_ne hne]

theorem update_halfWidth (hw : T.halfWidth = (τ c).halfWidth) (c' : Fin D.graph.coupons) :
    (Function.update τ c T c').halfWidth = (τ c').halfWidth := by
  rcases eq_or_ne c' c with rfl | hne
  · rw [Function.update_self, hw]
  · rw [Function.update_of_ne hne]

theorem update_depth (hd : T.depth = (τ c).depth) (c' : Fin D.graph.coupons) :
    (Function.update τ c T c').depth = (τ c').depth := by
  rcases eq_or_ne c' c with rfl | hne
  · rw [Function.update_self, hd]
  · rw [Function.update_of_ne hne]

/-- Replacing a tail by a tail with the same column, width and depth does not change the plane
curves of the continuations. -/
theorem core_update (hcol : T.column = (τ c).column) (hw : T.halfWidth = (τ c).halfWidth)
    (hd : T.depth = (τ c).depth) (c' : Fin D.graph.coupons) :
    TailSystem.core (Function.update τ c T) c' = τ.core c' :=
  core_eq_of_column_eq c' (update_column τ hcol c') (update_halfWidth τ hw c')
    (update_depth τ hd c')

theorem legColumn_update (hcol : T.column = (τ c).column) (hw : T.halfWidth = (τ c).halfWidth)
    (ℓ : D.graph.Leg) : TailSystem.legColumn (Function.update τ c T) ℓ = τ.legColumn ℓ := by
  unfold legColumn Tail.cableColumn
  rw [update_column τ hcol, update_halfWidth τ hw]
  rfl

end Update

/-- A point of the plane curves of the continuations of a coupon that lies below the base of
the coupon lies on the column of a leg, in the band. -/
theorem exists_leg_of_mem_core {q : ℝ × ℝ} (hq : q ∈ τ.core c) (h : q.2 < 0) :
    ∃ ℓ : D.graph.Leg, ℓ.coupon = c ∧ q.1 = τ.legColumn ℓ ∧ -(τ c).depth ≤ q.2 := by
  simp only [core, mem_iUnion, mem_image] at hq
  obtain ⟨ℓ, hℓ, s, hs, rfl⟩ := hq
  subst hℓ
  rcases le_or_gt s (τ.legTime ℓ - (τ ℓ.coupon).depth) with h1 | h1
  · have := (τ.legCurve_mem_unitSquare ℓ hs.1 h1).2.1
    linarith
  · rw [τ.legCurve_of_ge ℓ h1.le]
    exact ⟨ℓ, rfl, rfl, by simp only; linarith [hs.2]⟩

/-- The set that the lower parts of the continuations of the coupon `c` have to avoid: the
ribbons of the diagram, the continuations of the other coupons, and the parts of the
continuations of `c` from the height `z₁` of the band. -/
def staticSet (τ : D.TailSystem) (c : Fin D.graph.coupons) (z₁ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  (⋃ r, D.strand r '' Icc (0 : ℝ) 1) ∪
    (⋃ c', ⋃ (_ : c' ≠ c), (τ c').chart '' τ.core c') ∪
      (τ c).chart '' {q | q ∈ τ.core c ∧ z₁ ≤ q.2 + (τ c).depth}

/-- In a separated system of tails, a point of the continuations of the coupon `c` that lies
below the base of the coupon and below the height `z₁` of the band is not in the set that the
lower parts of these continuations have to avoid. -/
theorem IsSeparated.chart_notMem_staticSet (hτ : τ.IsSeparated) {z₁ : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ τ.core c) (h0 : q.2 < 0) (h1 : q.2 + (τ c).depth < z₁) :
    (τ c).chart q ∉ τ.staticSet c z₁ := by
  rintro ((hr | hc) | hu)
  · simp only [mem_iUnion] at hr
    obtain ⟨r, s, hs, e⟩ := hr
    exact absurd (hτ.strand c r s hs q hq e).2.1 (not_le.2 h0)
  · simp only [mem_iUnion] at hc
    obtain ⟨c', hne, q', hq', e⟩ := hc
    exact disjoint_left.1 (hτ.disjoint c c' hne.symm) ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
  · obtain ⟨q', ⟨hq', h1'⟩, e⟩ := hu
    obtain rfl := hτ.injOn c hq' hq e
    linarith

section Criterion

variable {t₁ : ℝ} {K w K' w' : ℝ → ℝ × ℝ} (h : (τ c).IsRuled t₁ K w) (hK' : ContDiff ℝ ∞ K')
  (hw' : ContDiff ℝ ∞ w') {z₁ m : ℝ} (hz₁ : z₁ < t₁ + (τ c).depth)
  (htop : ∀ z, z₁ ≤ z → K' z = K z ∧ w' z = w z) (hm : 0 < m)
  (hfoot : ∀ z, z < m → K' z = K z ∧ w' z = w z) (hrow : ∀ z ∈ Icc 0 z₁, w' z ≠ 0)
  (hsq : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
    K' z + ξ • w' z ∈ openSquare)

include h hK' hw' hz₁ htop hm hfoot hrow hsq in
/-- **Criterion of separation for a replaced ruled tail.** Let a system of tails be separated
and let the tail of the coupon `c` be ruled. If the core and the rows of this tail are replaced
between the heights `m` and `z₁`, the system stays separated as soon as the new lower parts of
the continuations of `c`, the graphs `z ↦ (K' z + ξ • w' z, z)` over the heights from `m` to
below `z₁` for the offsets `ξ` of the columns of the legs, avoid the ribbons of the diagram, the
continuations of the other coupons and the upper parts of the continuations of `c`. -/
theorem IsSeparated.update_rule (hτ : τ.IsSeparated)
    (hmiss : ∀ ℓ : D.graph.Leg, ℓ.coupon = c → ∀ z ∈ Ico m z₁,
      atHeight (K' z + (τ.legColumn ℓ - (τ c).column) • w' z) z ∉ τ.staticSet c z₁) :
    TailSystem.IsSeparated
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)) := by
  set T' := (τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq with hT'
  have hcore : ∀ c', TailSystem.core (Function.update τ c T') c' = τ.core c' :=
    core_update τ rfl rfl rfl
  -- the chart of the new tail at a point of the plane curves of the continuations of `c`
  have key : ∀ q ∈ τ.core c, T'.chart q = (τ c).chart q ∨
      (z₁ > q.2 + (τ c).depth ∧ ∃ ℓ : D.graph.Leg, ℓ.coupon = c ∧ q.1 = τ.legColumn ℓ ∧
        q.2 + (τ c).depth ∈ Ico m z₁ ∧
        T'.chart q = atHeight (K' (q.2 + (τ c).depth) +
          (τ.legColumn ℓ - (τ c).column) • w' (q.2 + (τ c).depth)) (q.2 + (τ c).depth)) := by
    intro q hq
    rcases le_or_gt z₁ (q.2 + (τ c).depth) with h1 | h1
    · exact Or.inl (Tail.rule_chart_of_ge h hK' hw' hz₁ htop hm hfoot hrow hsq h1)
    rcases lt_or_ge (q.2 + (τ c).depth) m with h2 | h2
    · exact Or.inl (Tail.rule_chart_of_lt h hK' hw' hz₁ htop hm hfoot hrow hsq h2)
    · have hq2 : q.2 < t₁ := by linarith
      obtain ⟨ℓ, hℓ, hcol, -⟩ := exists_leg_of_mem_core hq (hq2.trans h.lt_zero)
      refine Or.inr ⟨h1, ℓ, hℓ, hcol, ⟨h2, h1⟩, ?_⟩
      rw [hT', Tail.rule_chart, Tail.ruleChart_of_le h hq2.le, ruledChart, hcol]
  -- the lower parts of the new continuations are graphs over the height
  have low : ∀ q ∈ τ.core c, q.2 + (τ c).depth < z₁ →
      T'.chart q = ruledChart (τ c).column (τ c).depth K' w' q ∧ q.2 < 0 ∧
        0 ≤ q.2 + (τ c).depth := by
    intro q hq h1
    have hq2 : q.2 < t₁ := by linarith
    obtain ⟨ℓ, -, -, hd⟩ := exists_leg_of_mem_core hq (hq2.trans h.lt_zero)
    exact ⟨by rw [hT', Tail.rule_chart, Tail.ruleChart_of_le h hq2.le], hq2.trans h.lt_zero,
      by linarith⟩
  refine ⟨fun c' => ?_, fun c' c'' hne => ?_, fun c' r s hs q hq hrs => ?_⟩
  · -- injectivity on the continuations of one coupon
    rw [hcore]
    rcases eq_or_ne c' c with rfl | hne
    · rw [Function.update_self]
      intro q hq q' hq' he
      rcases lt_or_ge (q.2 + (τ c').depth) z₁ with h1 | h1
      · rcases lt_or_ge (q'.2 + (τ c').depth) z₁ with h1' | h1'
        · -- two points of the lower parts
          obtain ⟨e, hneg, h0⟩ := low q hq h1
          obtain ⟨e', hneg', h0'⟩ := low q' hq' h1'
          rw [e, e'] at he
          obtain ⟨hv, hz⟩ := atHeight_injective he
          have hq2 : q.2 = q'.2 := by linarith
          rw [← hq2] at hv
          have hv' : (q.1 - q'.1) • w' (q.2 + (τ c').depth) = 0 := by
            have : (q.1 - (τ c').column) • w' (q.2 + (τ c').depth) =
                (q'.1 - (τ c').column) • w' (q.2 + (τ c').depth) := add_left_cancel hv
            rw [← sub_eq_zero, ← sub_smul] at this
            simpa using this
          rcases smul_eq_zero.1 hv' with h3 | h3
          · exact Prod.ext (by linarith) hq2
          · exact absurd h3 (hrow _ ⟨h0, h1.le⟩)
        · -- a point of the lower parts and a point of the upper parts
          rcases key q hq with e | ⟨-, ℓ, hℓ, -, hz, e⟩
          · rw [e, Tail.rule_chart_of_ge h hK' hw' hz₁ htop hm hfoot hrow hsq h1'] at he
            exact hτ.injOn c' hq hq' he
          · exfalso
            refine hmiss ℓ hℓ _ hz (Or.inr ⟨q', ⟨hq', h1'⟩, ?_⟩)
            rw [← e, he, Tail.rule_chart_of_ge h hK' hw' hz₁ htop hm hfoot hrow hsq h1']
      · rcases lt_or_ge (q'.2 + (τ c').depth) z₁ with h1' | h1'
        · rcases key q' hq' with e | ⟨-, ℓ, hℓ, -, hz, e⟩
          · rw [e, Tail.rule_chart_of_ge h hK' hw' hz₁ htop hm hfoot hrow hsq h1] at he
            exact hτ.injOn c' hq hq' he
          · exfalso
            refine hmiss ℓ hℓ _ hz (Or.inr ⟨q, ⟨hq, h1⟩, ?_⟩)
            rw [← e, ← he, Tail.rule_chart_of_ge h hK' hw' hz₁ htop hm hfoot hrow hsq h1]
        · rw [Tail.rule_chart_of_ge h hK' hw' hz₁ htop hm hfoot hrow hsq h1,
            Tail.rule_chart_of_ge h hK' hw' hz₁ htop hm hfoot hrow hsq h1'] at he
          exact hτ.injOn c' hq hq' he
    · rw [Function.update_of_ne hne]
      exact hτ.injOn c'
  · -- the continuations of two coupons are disjoint
    rw [hcore, hcore]
    have aux : ∀ c₂, c₂ ≠ c → ∀ q ∈ τ.core c, ∀ q₂ ∈ τ.core c₂,
        T'.chart q ≠ (τ c₂).chart q₂ := by
      intro c₂ hc₂ q hq q₂ hq₂ he
      rcases key q hq with e | ⟨-, ℓ, hℓ, -, hz, e⟩
      · rw [e] at he
        exact disjoint_left.1 (hτ.disjoint c c₂ hc₂.symm) ⟨q, hq, rfl⟩ ⟨q₂, hq₂, he.symm⟩
      · refine hmiss ℓ hℓ _ hz (Or.inl (Or.inr ?_))
        simp only [mem_iUnion]
        exact ⟨c₂, hc₂, q₂, hq₂, by rw [← e, he]⟩
    rw [disjoint_left]
    rintro x ⟨q, hq, rfl⟩ ⟨q'', hq'', he⟩
    rcases eq_or_ne c' c with rfl | hc'
    · rw [Function.update_self, Function.update_of_ne hne.symm] at he
      exact aux c'' hne.symm q hq q'' hq'' he.symm
    · rw [Function.update_of_ne hc'] at he
      rcases eq_or_ne c'' c with rfl | hc''
      · rw [Function.update_self] at he
        exact aux c' hc' q'' hq'' q hq he
      · rw [Function.update_of_ne hc''] at he
        exact disjoint_left.1 (hτ.disjoint c' c'' hne) ⟨q, hq, rfl⟩ ⟨q'', hq'', he⟩
  · -- the continuations meet the ribbons inside the squares only
    rw [hcore] at hq
    rcases eq_or_ne c' c with rfl | hc'
    · rw [Function.update_self] at hrs
      rcases key q hq with e | ⟨-, ℓ, hℓ, -, hz, e⟩
      · rw [e] at hrs
        exact hτ.strand c' r s hs q hq hrs
      · exfalso
        refine hmiss ℓ hℓ _ hz (Or.inl (Or.inl ?_))
        simp only [mem_iUnion]
        exact ⟨r, s, hs, by rw [← e, hrs]⟩
    · rw [Function.update_of_ne hc'] at hrs
      exact hτ.strand c' r s hs q hq hrs

end Criterion

end TailSystem

end Diagram

end RibbonGraphB

end
