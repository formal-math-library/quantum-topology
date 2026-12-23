/-
Tails of a coupon seen in a second diagram that agrees with the first near the coupon.
-/
import Canon.Lemmas.RibbonGraph.Tail.Narrow
import Canon.Lemmas.RibbonGraph.Tail.Splice

/-!
# Tails transferred between two diagrams

Let a coupon `c'` of a diagram `D'` have the square of a coupon `c` of a diagram `D`, with the
ribbons attached at the same positions. Then a tail of `c` is a tail of `c'`
(`RibbonGraphB.Diagram.Tail.transfer`). For two systems of tails, two legs at the same place of
two coupons whose tails have the same chart, column, width and depth are copies
(`RibbonGraphB.Diagram.TailSystem.IsCopyAt`): their continuations in the chart are the same
plane curves. If moreover the ribbon of the first leg reaches its coupon as the ribbon of the
second does, `lam` times as fast, then the continuation of the first leg is the continuation of
the second run `lam` times as fast, and the spliced curves agree after the same change of time,
with the splicing width multiplied by `lam`
(`RibbonGraphB.Diagram.TailSystem.IsCopyAt.cont`, `IsCopyAt.splice`).

Two coupons all of whose legs are copies have the same core and the same fan
(`RibbonGraphB.Diagram.TailSystem.core_eq_of_isCopyAt`, `fan_eq_of_isCopyAt`). For a map of the
legs of `D` to copies whose ribbons have the same germs at their ends, the spliced curves agree
for all small splicing widths (`RibbonGraphB.Diagram.TailSystem.exists_forall_splice_eq`).
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- The smooth step between `lam * a` and `lam * b` at the time `lam * t` is the smooth step
between `a` and `b` at the time `t`. -/
theorem smoothStep_mul_left {lam : ℝ} (hlam : lam ≠ 0) (a b t : ℝ) :
    smoothStep (lam * a) (lam * b) (lam * t) = smoothStep a b t := by
  unfold smoothStep
  congr 1
  rw [← mul_sub, ← mul_sub, mul_div_mul_left _ _ hlam]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B A' B' : Boundary C} {D : Diagram A B} {D' : Diagram A' B'}

/-- Two legs at the same place of two coupons whose ribbons are attached at the same positions
are attached at the same position. -/
theorem legX_congr {ℓ' : D'.graph.Leg} {ℓ : D.graph.Leg}
    (hpos : ∀ b, D'.legPos ℓ'.coupon b = D.legPos ℓ.coupon b) (ht : ℓ'.top = ℓ.top)
    (hi : (ℓ'.idx : ℕ) = ℓ.idx) : D'.legX ℓ' = D.legX ℓ := by
  obtain ⟨c', top', i'⟩ := ℓ'
  obtain ⟨c, top, i⟩ := ℓ
  simp only at hpos ht hi
  subst ht
  simp only [legX, hpos, hi]

/-- Two coupons whose ribbons are attached at the same positions have the same numbers of
attached ribbons. -/
theorem length_legs_congr {c' : Fin D'.graph.coupons} {c : Fin D.graph.coupons}
    (hpos : ∀ b, D'.legPos c' b = D.legPos c b) (b : Bool) :
    (D'.graph.legs c' b).length = (D.graph.legs c b).length := by
  rw [← D'.length_legPos, ← D.length_legPos, hpos]

/-- **The positions of the legs are read off the square and the ends of the ribbons.** If two
coupons have the same square and, along one base, the same number of attached ribbons, ending
at the same points, then the ribbons are attached to that base at the same positions. -/
theorem legPos_congr {c' : Fin D'.graph.coupons} {c : Fin D.graph.coupons}
    (hpl : D'.plaque c' = D.plaque c) {top : Bool}
    (hlen : (D'.graph.legs c' top).length = (D.graph.legs c top).length)
    (h0 : ∀ i : Fin (D.graph.legs c top).length,
      D'.legPath ⟨c', top, Fin.cast hlen.symm i⟩ 0 = D.legPath ⟨c, top, i⟩ 0) :
    D'.legPos c' top = D.legPos c top := by
  refine List.ext_get ?_ fun n h1 h2 => ?_
  · rw [D'.length_legPos, D.length_legPos, hlen]
  · have hn : n < (D.graph.legs c top).length := by
      rw [← D.length_legPos]
      exact h2
    have e := h0 ⟨n, hn⟩
    rw [legPath_zero, legPath_zero, D'.strand_legEnd, D.strand_legEnd, hpl] at e
    have hq := (D.plaque_injective c c _ _ (D'.legBase_mem_unitSquare _)
      (D.legBase_mem_unitSquare _) e).2
    have hx := congrArg Prod.fst hq
    simp only [legBase] at hx
    rw [legX_eq_get, legX_eq_get] at hx
    exact hx

/-- A union over the legs of a coupon, rewritten over the legs at the same places of a second
coupon with the same numbers of legs. -/
theorem iUnion_leg_congr {X : Type*} {F' : D'.graph.Leg → Set X} {F : D.graph.Leg → Set X}
    {c' : Fin D'.graph.coupons} {c : Fin D.graph.coupons}
    (hlen : ∀ b, (D'.graph.legs c' b).length = (D.graph.legs c b).length)
    (h : ∀ top (i : Fin (D.graph.legs c top).length),
      F' ⟨c', top, Fin.cast (hlen top).symm i⟩ = F ⟨c, top, i⟩) :
    ⋃ ℓ' : D'.graph.Leg, ⋃ (_ : ℓ'.coupon = c'), F' ℓ' =
      ⋃ ℓ : D.graph.Leg, ⋃ (_ : ℓ.coupon = c), F ℓ := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨⟨c₀, top, i⟩, hc, hx⟩
    simp only at hc
    subst hc
    refine ⟨⟨c, top, Fin.cast (hlen top) i⟩, rfl, ?_⟩
    rw [← h top (Fin.cast (hlen top) i)]
    exact hx
  · rintro ⟨⟨c₀, top, i⟩, hc, hx⟩
    simp only at hc
    subst hc
    refine ⟨⟨c', top, Fin.cast (hlen top).symm i⟩, rfl, ?_⟩
    rw [h top i]
    exact hx

namespace Tail

variable {c : Fin D.graph.coupons}

/-- **A tail of a coupon is a tail of every coupon with the same square.** If the coupon `c'`
of a second diagram has the square of the coupon `c`, and the ribbons attached to its bottom
base sit at the same positions, then a tail of `c` is a tail of `c'`, with the same chart and
the same numbers. -/
def transfer (T : D.Tail c) (c' : Fin D'.graph.coupons) (hpl : D'.plaque c' = D.plaque c)
    (hpos : D'.legPos c' false = D.legPos c false) : D'.Tail c' where
  chart := T.chart
  column := T.column
  halfWidth := T.halfWidth
  depth := T.depth
  shift := T.shift
  margin := T.margin
  chart_contDiff := T.chart_contDiff
  margin_pos := T.margin_pos
  margin_lt := T.margin_lt
  halfWidth_pos := T.halfWidth_pos
  column_pos := T.column_pos
  lt_column := by
    rw [hpos]
    exact T.lt_column
  column_lt := T.column_lt
  chart_eq q hq := by
    rw [hpl]
    exact T.chart_eq q hq
  chart_foot := T.chart_foot
  foot_pos := T.foot_pos
  foot_lt := T.foot_lt
  chart_immersion := T.chart_immersion
  chart_mem_openCube := T.chart_mem_openCube

section transfer

variable (T : D.Tail c) (c' : Fin D'.graph.coupons) (hpl : D'.plaque c' = D.plaque c)
  (hpos : D'.legPos c' false = D.legPos c false)

/-- The transferred tail has the chart of `T`. -/
@[simp] theorem transfer_chart : (T.transfer c' hpl hpos).chart = T.chart := rfl

/-- The transferred tail has the column of `T`. -/
@[simp] theorem transfer_column : (T.transfer c' hpl hpos).column = T.column := rfl

/-- The transferred tail has the half-width of `T`. -/
@[simp] theorem transfer_halfWidth : (T.transfer c' hpl hpos).halfWidth = T.halfWidth := rfl

/-- The transferred tail has the depth of `T`. -/
@[simp] theorem transfer_depth : (T.transfer c' hpl hpos).depth = T.depth := rfl

/-- The transferred tail has the shift of `T`. -/
@[simp] theorem transfer_shift : (T.transfer c' hpl hpos).shift = T.shift := rfl

/-- The transferred tail has the margin of `T`. -/
@[simp] theorem transfer_margin : (T.transfer c' hpl hpos).margin = T.margin := rfl

/-- The transferred tail has the band of `T`, the same rectangle of the chart. -/
@[simp] theorem transfer_band : (T.transfer c' hpl hpos).band = T.band := rfl

end transfer

end Tail

namespace TailSystem

/-- `τ'.IsCopyAt τ ℓ' ℓ`: the leg `ℓ'` of the diagram `D'` with the tails `τ'` is a copy of the
leg `ℓ` of the diagram `D` with the tails `τ`: the two legs are at the same place of their
coupons, the ribbons attached to the two coupons sit at the same positions, and the tails of
the two coupons have the same chart, column, width and depth. -/
structure IsCopyAt (τ' : D'.TailSystem) (τ : D.TailSystem) (ℓ' : D'.graph.Leg)
    (ℓ : D.graph.Leg) : Prop where
  top : ℓ'.top = ℓ.top
  idx : (ℓ'.idx : ℕ) = ℓ.idx
  legPos : ∀ b, D'.legPos ℓ'.coupon b = D.legPos ℓ.coupon b
  chart : (τ' ℓ'.coupon).chart = (τ ℓ.coupon).chart
  column : (τ' ℓ'.coupon).column = (τ ℓ.coupon).column
  halfWidth : (τ' ℓ'.coupon).halfWidth = (τ ℓ.coupon).halfWidth
  depth : (τ' ℓ'.coupon).depth = (τ ℓ.coupon).depth

namespace IsCopyAt

variable {τ' : D'.TailSystem} {τ : D.TailSystem} {ℓ' : D'.graph.Leg} {ℓ : D.graph.Leg}

/-- Being a copy is symmetric: if `ℓ'` is a copy of `ℓ`, then `ℓ` is a copy of `ℓ'`. -/
theorem symm (h : τ'.IsCopyAt τ ℓ' ℓ) : τ.IsCopyAt τ' ℓ ℓ' :=
  ⟨h.top.symm, h.idx.symm, fun b => (h.legPos b).symm, h.chart.symm, h.column.symm,
    h.halfWidth.symm, h.depth.symm⟩

/-- The coupons of two copies have the same number of ribbons attached to each base. -/
theorem length (h : τ'.IsCopyAt τ ℓ' ℓ) (b : Bool) :
    (D'.graph.legs ℓ'.coupon b).length = (D.graph.legs ℓ.coupon b).length :=
  length_legs_congr h.legPos b

/-- Two copies are attached at the same position along their bases. -/
theorem legX (h : τ'.IsCopyAt τ ℓ' ℓ) : D'.legX ℓ' = D.legX ℓ :=
  legX_congr h.legPos h.top h.idx

/-- Two copies are attached at the same point of the unit square. -/
theorem legBase (h : τ'.IsCopyAt τ ℓ' ℓ) : D'.legBase ℓ' = D.legBase ℓ := by
  rw [Diagram.legBase, Diagram.legBase, h.legX, h.top]

/-- The continuations of two copies run down the same column of the band. -/
theorem legColumn (h : τ'.IsCopyAt τ ℓ' ℓ) : τ'.legColumn ℓ' = τ.legColumn ℓ := by
  obtain ⟨c', top', i'⟩ := ℓ'
  obtain ⟨c, top, i⟩ := ℓ
  have ht := h.top
  have hi := h.idx
  have hc := h.column
  have hw := h.halfWidth
  have hn := h.length
  simp only at ht hi hc hw hn
  subst ht
  simp only [TailSystem.legColumn, Tail.cableColumn, legIndex, Tail.numLegs, hc, hw, hi, hn]

/-- The turns of the continuations of two copies have the same height. -/
theorem turnHeight (h : τ'.IsCopyAt τ ℓ' ℓ) : τ'.turnHeight ℓ' = τ.turnHeight ℓ := by
  have hi := h.idx
  have hn := h.length
  simp only [TailSystem.turnHeight, Tail.turnSize, Tail.numBottom, hi, hn]

/-- The continuations of two copies in the chart are the same plane curve. -/
theorem legCurve (h : τ'.IsCopyAt τ ℓ' ℓ) : τ'.legCurve ℓ' = τ.legCurve ℓ := by
  funext s
  have hn := h.length
  simp only [TailSystem.legCurve, h.top, h.legX, h.legColumn, h.turnHeight, Tail.turnSize,
    Tail.numBottom, hn]

/-- The continuations of two copies reach the lower edge of the band at the same time. -/
theorem legTime (h : τ'.IsCopyAt τ ℓ' ℓ) : τ'.legTime ℓ' = τ.legTime ℓ := by
  simp only [TailSystem.legTime, h.top, h.turnHeight, h.depth]

/-- The coupons of two copies have the same normal vector at the points where the copies are
attached. -/
theorem legNormal (h : τ'.IsCopyAt τ ℓ' ℓ) : τ'.legNormal ℓ' = τ.legNormal ℓ := by
  rw [TailSystem.legNormal, TailSystem.legNormal, h.chart, h.legBase]

/-- The continuations of two copies run towards the same column, for every scaling of the offset
from the middle column of the band. -/
theorem fanColumn (h : τ'.IsCopyAt τ ℓ' ℓ) : τ'.fanColumn ℓ' = τ.fanColumn ℓ := by
  funext θ
  rw [TailSystem.fanColumn, TailSystem.fanColumn, h.column, h.legColumn]

/-- For every column, the continuations of two copies in the charts of their coupons are the same
plane curve. -/
theorem legCurveAt (h : τ'.IsCopyAt τ ℓ' ℓ) : D'.legCurveAt ℓ' = D.legCurveAt ℓ := by
  funext p s
  have hn := h.length
  have hi := h.idx
  simp only [Diagram.legCurveAt, h.top, h.legX, Diagram.turnHeightOf, Diagram.turnSizeOf, hn, hi]

/-- The legs of a coupon whose legs are copies of the legs of a second coupon run along the same
plane curves: the two coupons have the same core. -/
theorem _root_.RibbonGraphB.Diagram.TailSystem.core_eq_of_isCopyAt {τ' : D'.TailSystem}
    {τ : D.TailSystem} {c' : Fin D'.graph.coupons} {c : Fin D.graph.coupons}
    (hpos : ∀ b, D'.legPos c' b = D.legPos c b) (hchart : (τ' c').chart = (τ c).chart)
    (hcol : (τ' c').column = (τ c).column) (hw : (τ' c').halfWidth = (τ c).halfWidth)
    (hd : (τ' c').depth = (τ c).depth) : τ'.core c' = τ.core c := by
  refine iUnion_leg_congr (length_legs_congr hpos) fun top i => ?_
  have hcopy : τ'.IsCopyAt τ ⟨c', top, Fin.cast (length_legs_congr hpos top).symm i⟩
      ⟨c, top, i⟩ := ⟨rfl, rfl, hpos, hchart, hcol, hw, hd⟩
  rw [hcopy.legCurve, hcopy.legTime]

/-- Two coupons whose legs are copies have the same fan. -/
theorem _root_.RibbonGraphB.Diagram.TailSystem.fan_eq_of_isCopyAt {τ' : D'.TailSystem}
    {τ : D.TailSystem} {c' : Fin D'.graph.coupons} {c : Fin D.graph.coupons}
    (hpos : ∀ b, D'.legPos c' b = D.legPos c b) (hchart : (τ' c').chart = (τ c).chart)
    (hcol : (τ' c').column = (τ c).column) (hw : (τ' c').halfWidth = (τ c).halfWidth)
    (hd : (τ' c').depth = (τ c).depth) : τ'.fan c' = τ.fan c := by
  refine iUnion_leg_congr (length_legs_congr hpos) fun top i => ?_
  have hcopy : τ'.IsCopyAt τ ⟨c', top, Fin.cast (length_legs_congr hpos top).symm i⟩
      ⟨c, top, i⟩ := ⟨rfl, rfl, hpos, hchart, hcol, hw, hd⟩
  rw [hcopy.legCurveAt, hcopy.fanColumn, hcopy.legTime]

variable {lam : ℝ}

/-- If the ribbon of a copy reaches its coupon `lam` times as fast, the speed of the copy is
`lam` times the speed of the leg. -/
theorem legSpeed (h : τ'.IsCopyAt τ ℓ' ℓ)
    (hv : deriv (D'.legPath ℓ') 0 = lam • deriv (D.legPath ℓ) 0) :
    τ'.legSpeed ℓ' = lam * τ.legSpeed ℓ := by
  have h1 := (D'.hasDerivAt_legPath ℓ' 0).deriv
  have h2 := (D.hasDerivAt_legPath ℓ 0).deriv
  rw [mul_zero, add_zero] at h1 h2
  rw [h1, h2] at hv
  unfold TailSystem.legSpeed
  rw [hv, h.legNormal, h.chart, h.legBase, h.top]
  have e : det3 (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0))
      (lam • outward (D.graph.legEnd ℓ).2 •
        deriv (D.strand (D.graph.legEnd ℓ).1) (level (D.graph.legEnd ℓ).2))
      (τ.legNormal ℓ) = lam * det3 (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0))
        (outward (D.graph.legEnd ℓ).2 •
          deriv (D.strand (D.graph.legEnd ℓ).1) (level (D.graph.legEnd ℓ).2))
        (τ.legNormal ℓ) := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e]
  ring

/-- If the ribbon of a copy reaches its coupon `lam` times as fast, the continuation of the
copy is the continuation of the leg run `lam` times as fast. -/
theorem cont (h : τ'.IsCopyAt τ ℓ' ℓ)
    (hv : deriv (D'.legPath ℓ') 0 = lam • deriv (D.legPath ℓ) 0) (t : ℝ) :
    τ'.cont ℓ' t = τ.cont ℓ (lam * t) := by
  rw [TailSystem.cont, TailSystem.cont, h.chart, h.legCurve, h.legSpeed hv]
  congr 2
  ring

/-- If the ribbon of a copy reaches its coupon `lam` times as fast, the framing along the
continuation of the copy is the framing along the continuation of the leg run `lam` times as fast.
-/
theorem contFrame (h : τ'.IsCopyAt τ ℓ' ℓ)
    (hv : deriv (D'.legPath ℓ') 0 = lam • deriv (D.legPath ℓ) 0) (t : ℝ) :
    τ'.contFrame ℓ' t = τ.contFrame ℓ (lam * t) := by
  rw [TailSystem.contFrame, TailSystem.contFrame, h.chart, h.legCurve, h.legSpeed hv]
  congr 2
  ring

/-- If the ribbon of a copy reaches its coupon `lam` times as fast, the continuation of the copy
reaches the bottom face in the time of the leg divided by `lam`. -/
theorem lead (h : τ'.IsCopyAt τ ℓ' ℓ)
    (hv : deriv (D'.legPath ℓ') 0 = lam • deriv (D.legPath ℓ) 0) :
    τ'.lead ℓ' = τ.lead ℓ / lam := by
  rw [TailSystem.lead, TailSystem.lead, h.legTime, h.legSpeed hv, div_div, mul_comm]

/-- The foot of a copy, for tails with the same shift and ribbons of the same colour and
direction. -/
theorem foot (h : τ'.IsCopyAt τ ℓ' ℓ) (hs : (τ' ℓ'.coupon).shift = (τ ℓ.coupon).shift)
    (hcol : D'.colouring.ribbon (D'.graph.legEnd ℓ').1 = D.colouring.ribbon (D.graph.legEnd ℓ).1)
    (hup : D'.graph.upward (D'.graph.legEnd ℓ') false = D.graph.upward (D.graph.legEnd ℓ) false) :
    τ'.foot ℓ' = τ.foot ℓ := by
  rw [TailSystem.foot, TailSystem.foot, hs, h.legColumn, hcol, hup]

variable {ε δ : ℝ}

/-- If near its end the ribbon of a copy is the ribbon of the leg run `lam` times as fast, the
velocities at the end differ by the factor `lam`. -/
theorem deriv_legPath (hε : 0 < ε)
    (hp : ∀ t, |t| < ε → D'.legPath ℓ' t = D.legPath ℓ (lam * t)) :
    deriv (D'.legPath ℓ') 0 = lam • deriv (D.legPath ℓ) 0 := by
  have hev : D'.legPath ℓ' =ᶠ[nhds 0] fun t => D.legPath ℓ (lam * t) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hε) hε] with t ht
    exact hp t (abs_lt.2 ht)
  rw [hev.deriv_eq]
  have h := deriv_comp_mul_left lam (D.legPath ℓ) 0
  rw [mul_zero] at h
  exact h

/-- **The spliced curve of a copy.** If near its end the ribbon of a copy is the ribbon of the
leg run `lam` times as fast, then from that neighbourhood on the spliced curve of the copy is
the spliced curve of the leg run `lam` times as fast, with the splicing width multiplied by
`lam`. -/
theorem splice (h : τ'.IsCopyAt τ ℓ' ℓ) (hlam : 0 < lam) (hε : 0 < ε)
    (hp : ∀ t, |t| < ε → D'.legPath ℓ' t = D.legPath ℓ (lam * t)) (hδ : 0 < δ)
    (h2 : 2 * δ < ε) {t : ℝ} (ht : -ε < t) :
    τ'.splice δ ℓ' t = τ.splice (lam * δ) ℓ (lam * t) := by
  have hv := deriv_legPath hε hp
  rcases lt_or_ge t ε with h1 | h1
  · rw [TailSystem.splice, TailSystem.splice, hp t (abs_lt.2 ⟨ht, h1⟩), h.cont hv,
      show 2 * (lam * δ) = lam * (2 * δ) by ring, smoothStep_mul_left hlam.ne']
  · rw [τ'.splice_of_ge hδ ℓ' (by linarith), τ.splice_of_ge (mul_pos hlam hδ) ℓ
      (by nlinarith), h.cont hv]

/-- **The framing of the spliced curve of a copy.** -/
theorem spliceFrame (h : τ'.IsCopyAt τ ℓ' ℓ) (hlam : 0 < lam) (hε : 0 < ε)
    (hp : ∀ t, |t| < ε → D'.legPath ℓ' t = D.legPath ℓ (lam * t))
    (hf : ∀ t, |t| < ε → D'.legFramePath ℓ' t = D.legFramePath ℓ (lam * t)) (hδ : 0 < δ)
    (h2 : 2 * δ < ε) {t : ℝ} (ht : -ε < t) :
    τ'.spliceFrame δ ℓ' t = τ.spliceFrame (lam * δ) ℓ (lam * t) := by
  have hv := deriv_legPath hε hp
  rcases lt_or_ge t ε with h1 | h1
  · rw [TailSystem.spliceFrame, TailSystem.spliceFrame, hf t (abs_lt.2 ⟨ht, h1⟩),
      h.contFrame hv, show 2 * (lam * δ) = lam * (2 * δ) by ring,
      smoothStep_mul_left hlam.ne']
  · rw [τ'.spliceFrame_of_ge hδ ℓ' (by linarith), τ.spliceFrame_of_ge (mul_pos hlam hδ) ℓ
      (by nlinarith), h.contFrame hv]

/-! ### Copies whose ribbons reach their coupons at the same speed -/

/-- Two copies whose ribbons reach their coupons with the same velocity take the same time to reach
the bottom face. -/
theorem lead_eq (h : τ'.IsCopyAt τ ℓ' ℓ)
    (hv : deriv (D'.legPath ℓ') 0 = deriv (D.legPath ℓ) 0) : τ'.lead ℓ' = τ.lead ℓ := by
  rw [h.lead (lam := 1) (by rw [hv, one_smul]), div_one]

end IsCopyAt

/-- **The spliced curves of copies with the same germs.** Let every leg `ℓ` of the diagram `D`
have a copy `f ℓ` in the diagram `D'` whose ribbon and framing agree near the end with those of
`ℓ`. Then for every small splicing width the spliced curves and their framings agree from a
time before the end on. -/
theorem exists_forall_splice_eq {τ' : D'.TailSystem} {τ : D.TailSystem}
    (f : D.graph.Leg → D'.graph.Leg) (h : ∀ ℓ, τ'.IsCopyAt τ (f ℓ) ℓ)
    (hp : ∀ ℓ, D'.legPath (f ℓ) =ᶠ[nhds 0] D.legPath ℓ)
    (hf : ∀ ℓ, D'.legFramePath (f ℓ) =ᶠ[nhds 0] D.legFramePath ℓ) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ ℓ t, -δ₀ < t →
      τ'.splice δ (f ℓ) t = τ.splice δ ℓ t ∧
        τ'.spliceFrame δ (f ℓ) t = τ.spliceFrame δ ℓ t := by
  have hev : ∀ᶠ t in nhds (0 : ℝ), ∀ ℓ, D'.legPath (f ℓ) t = D.legPath ℓ t ∧
      D'.legFramePath (f ℓ) t = D.legFramePath ℓ t :=
    Filter.eventually_all.2 fun ℓ => (hp ℓ).and (hf ℓ)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hε' : ∀ t : ℝ, |t| < ε → ∀ ℓ, D'.legPath (f ℓ) t = D.legPath ℓ (1 * t) ∧
      D'.legFramePath (f ℓ) t = D.legFramePath ℓ (1 * t) := by
    intro t ht ℓ
    rw [one_mul]
    exact hball (by rwa [Real.dist_eq, sub_zero]) ℓ
  refine ⟨ε / 2, half_pos hε, fun δ hδ hδε ℓ t ht => ?_⟩
  have h2 : 2 * δ < ε := by linarith
  have ht' : -ε < t := by linarith
  have e1 := (h ℓ).splice one_pos hε (fun t ht => (hε' t ht ℓ).1) hδ h2 ht'
  have e2 := (h ℓ).spliceFrame one_pos hε (fun t ht => (hε' t ht ℓ).1)
    (fun t ht => (hε' t ht ℓ).2) hδ h2 ht'
  rw [one_mul, one_mul] at e1 e2
  exact ⟨e1, e2⟩

end TailSystem

end Diagram

end RibbonGraphB

end
