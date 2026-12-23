/-
The ribbons of a diagram cut along a system of tails in which the lower end of one tail is
turned.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.TurnTail
import Canon.Lemmas.RibbonGraph.TailIndep.BlockPass
import Canon.Lemmas.RibbonGraph.Tail.LowCut
import Canon.Lemmas.RibbonGraph.Tail.Near
import Canon.Lemmas.RibbonGraph.Tail.CutUpright
import Canon.Lemmas.RibbonGraph.TailIndep.SameVal
import Canon.Lemmas.RibbonGraph.EvalLaws.FootWord

/-!
# Turning the lower end of one tail of a system

Let `τ` be a system of descending tails of a ribbon diagram over a centred bottom, and let the
lower end of the ruled tail of the coupon `c` be turned by a phase, inside a collar of the
diagram that lies below the margins of the tails, the feet of `c` being separated from the
points of the bottom and from the feet of the other coupons
(`RibbonGraphB.Diagram.TailSystem.IsTurn`).

* `RibbonGraphB.Diagram.TailSystem.isCollar_cutDiagram`: a collar of the diagram below the
  margins of the tails is a collar of the cut diagrams, for all small splicing widths.
* `RibbonGraphB.Diagram.TailSystem.IsTurn.isSeparated_turn`: the system with the tail turned is
  separated if the system is.
* `RibbonGraphB.Diagram.TailSystem.IsTurn.cut_eventuallyEq_spinBand`,
  `RibbonGraphB.Diagram.TailSystem.IsTurn.cut_eventuallyEq_or`: the ribbons cut along the new
  system are the ribbons cut along the old one, with the lower end of the cable of `c` turned
  by `RibbonGraphB.spinBand`.
* `RibbonGraphB.Diagram.TailSystem.IsTurn.cutsSameVal_turn`: the two systems have cuts of the
  same value with plugs, for a diagram without annular ribbons.
* `RibbonGraphB.Diagram.TailSystem.exists_cutsSameVal_turn`: the lower end of a ruled tail of
  a separated system of descending tails can be turned by any number of full turns, below any
  given height, without changing the value of the cuts.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

/-- The squares of the coupons of a diagram lie above its collar. -/
theorem IsCollar.lt_plaque {m : ℝ} (h : D.IsCollar m) (d : Fin D.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : m < (D.plaque d q).2.2 ∧ (D.plaque d q).2.2 < 1 - m := by
  have hw : (unitSquare.domRestrict (D.plaque d), Arrow.mk (D.colouring.coupon d)) ∈
      D.figure.2 := ⟨d, rfl⟩
  exact h.coupon _ hw ⟨q, hq⟩

namespace TailSystem

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} {t₁ : ℝ} {K w : ℝ → ℝ × ℝ} {φ : ℝ → ℝ}
  {a b m δ : ℝ} {k : ℤ}

/-! ### The cut ribbons beyond a base -/

/-- The prolongation of a ribbon beyond a base attached at a leg is the spliced curve of the
leg, at the time after the base. -/
theorem cutPath_eq_splice_time (τ : D.TailSystem) (hδ : 0 < δ) (ℓ : D.graph.Leg) {u : ℝ}
    (hu : -1 ≤ outward (D.graph.legEnd ℓ).2 * (u - level (D.graph.legEnd ℓ).2)) :
    τ.cutPath δ (D.graph.legEnd ℓ).1 u =
      τ.splice δ ℓ (outward (D.graph.legEnd ℓ).2 * (u - level (D.graph.legEnd ℓ).2)) := by
  have ho := outward_mul_self (D.graph.legEnd ℓ).2
  rw [← τ.cutPath_eq_splice hδ ℓ hu]
  congr 1
  linear_combination (level (D.graph.legEnd ℓ).2 - u) * ho

/-- The time after the base of a leg at a parameter of the cut ribbon of the leg, as a function
of the parameter: it is continuous. -/
theorem continuous_legClock (τ : D.TailSystem) (ℓ : D.graph.Leg) :
    Continuous fun s : ℝ => outward (D.graph.legEnd ℓ).2 *
      (τ.cutParam (D.graph.legEnd ℓ).1 s - level (D.graph.legEnd ℓ).2) :=
  continuous_const.mul (((τ.contDiff_cutParam _).continuous).sub continuous_const)

/-- The time after the base of a leg at a parameter of its prolongation. -/
theorem legClock_eq (τ : D.TailSystem) (ℓ : D.graph.Leg) {s t : ℝ}
    (hut : τ.cutParam (D.graph.legEnd ℓ).1 s =
      level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t) :
    outward (D.graph.legEnd ℓ).2 *
      (τ.cutParam (D.graph.legEnd ℓ).1 s - level (D.graph.legEnd ℓ).2) = t := by
  have ho := outward_mul_self (D.graph.legEnd ℓ).2
  rw [hut]
  linear_combination t * ho

/-- At a parameter of the prolongation of a ribbon beyond a base attached at a leg, after the
splice, the cut ribbon is at the point of the continuation of the leg, with its framing. -/
theorem cutStrand_eq_cont (τ : D.TailSystem) (hδ : 0 < δ) (ℓ : D.graph.Leg) {s t : ℝ}
    (ht : 2 * δ ≤ t)
    (hut : τ.cutParam (D.graph.legEnd ℓ).1 s =
      level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t) :
    τ.cutStrand δ (D.graph.legEnd ℓ).1 s = τ.cont ℓ t ∧
      τ.cutFraming δ (D.graph.legEnd ℓ).1 s = τ.contFrame ℓ t := by
  constructor
  · rw [cutStrand, hut, τ.cutPath_eq_splice hδ ℓ (by linarith), τ.splice_of_ge hδ ℓ ht]
  · rw [cutFraming, hut, τ.cutFramePath_eq_spliceFrame hδ ℓ (by linarith),
      τ.spliceFrame_of_ge hδ ℓ ht]

/-- The lower end of the continuation of a leg: the point of the vertical line over the foot
of the leg, framed by the first coordinate direction. -/
theorem cont_of_lt_margin (τ : D.TailSystem) (ℓ : D.graph.Leg) {t : ℝ}
    (hgt : τ.legTime ℓ - (τ ℓ.coupon).depth < τ.legSpeed ℓ * t)
    (hlow : τ.legTime ℓ - τ.legSpeed ℓ * t < (τ ℓ.coupon).margin) :
    τ.cont ℓ t = (1 / 2, (τ ℓ.coupon).shift + τ.legColumn ℓ, τ.legTime ℓ - τ.legSpeed ℓ * t) ∧
      τ.contFrame ℓ t = (1, 0, 0) := by
  constructor
  · rw [cont, τ.legCurve_of_ge ℓ hgt.le, (τ ℓ.coupon).chart_foot _ (by simp only; linarith)]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only
    ring
  · rw [contFrame, τ.legCurve_of_ge ℓ hgt.le]
    exact (τ ℓ.coupon).chartNormal_foot (by simp only; linarith)

/-- **The low points of the cut ribbons, by their parameters.** Let `m₁` be a height below the
squares of the coupons such that the points of the bands that are not below `m₁` in the charts
are not below `m₁` in the cube. For every small splicing width, a parameter at which a cut
ribbon lies below the height `m₁` is a parameter of the ribbon of the diagram, or a parameter
of the prolongation beyond a base attached at a leg, after the splice, at which the
continuation of the leg runs down its column below the height `m₁` of the chart. -/
theorem exists_forall_low_time (τ : D.TailSystem) {m₁ : ℝ}
    (hpl : ∀ c, ∀ q ∈ unitSquare, m₁ < (D.plaque c q).2.2)
    (hband : ∀ c, ∀ q ∈ (τ c).band, m₁ ≤ q.2 + (τ c).depth → m₁ ≤ ((τ c).chart q).2.2) :
    ∃ δ₂ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₂, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (τ.cutStrand δ r s).2.2 < m₁ →
      τ.cutParam r s ∈ Icc (0 : ℝ) 1 ∨
      ∃ ℓ : D.graph.Leg, (D.graph.legEnd ℓ).1 = r ∧ ∃ t : ℝ, 2 * δ < t ∧
        τ.cutParam r s = level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t ∧
        τ.legTime ℓ - (τ ℓ.coupon).depth < τ.legSpeed ℓ * t ∧
        τ.legTime ℓ - τ.legSpeed ℓ * t < m₁ := by
  choose ε hε Hε using fun ℓ => τ.exists_lt_splice hpl ℓ
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ℓ, 2 * δ < ε ℓ := by
    refine eventually_all.2 fun ℓ => ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos (hε ℓ))] with δ hδ
    linarith [hδ.2]
  obtain ⟨δ₂, hδ₂, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨δ₂, hδ₂, fun δ hδ r s hs hlow => ?_⟩
  have hδε : ∀ ℓ, 2 * δ < ε ℓ := hsub hδ
  have hδ0 : 0 < δ := hδ.1
  rcases τ.cutPath_cases r (τ.cutParam_mem r hs) with hu | ⟨ℓ, rfl, t, ht, hut⟩
  · exact Or.inl hu
  · right
    have hsp : (τ.splice δ ℓ t).2.2 < m₁ := by
      rw [← τ.cutPath_eq_splice hδ0 ℓ (by linarith [ht.1]), ← hut]
      exact hlow
    have htε : ε ℓ ≤ t := by
      by_contra hlt
      exact absurd hsp (not_lt.2 (Hε ℓ δ t (by rw [abs_of_pos ht.1]; exact not_le.1 hlt)).le)
    have ht2 : 2 * δ < t := lt_of_lt_of_le (hδε ℓ) htε
    rw [τ.splice_of_ge hδ0 ℓ ht2.le] at hsp
    have hm := τ.legSpeed_mul_mem ℓ ⟨ht.1.le, ht.2⟩
    have hgt : τ.legTime ℓ - (τ ℓ.coupon).depth < τ.legSpeed ℓ * t := by
      by_contra hle
      have hq := τ.legCurve_mem_unitSquare ℓ hm.1 (not_lt.1 hle)
      rw [cont, (τ ℓ.coupon).chart_eq_plaque hq] at hsp
      exact absurd hsp (not_lt.2 (hpl _ _ hq).le)
    refine ⟨ℓ, rfl, t, ht2, hut, hgt, ?_⟩
    by_contra hle
    have hq := τ.legCurve_mem_band ℓ hgt.le hm.2
    have := hband _ _ hq (by
      rw [τ.legCurve_of_ge ℓ hgt.le]
      simp only
      linarith [not_lt.1 hle])
    exact absurd hsp (not_lt.2 this)

/-- **A cut diagram has the collar of the diagram.** Let the tails descend and let `m` be the
width of a collar of the diagram, below the margins of the tails. If the first pieces of the
spliced curves lie at heights strictly between `m` and `1 - m`, which they do for small
splicing widths, then `m` is the width of a collar of the cut diagram. -/
theorem isCollar_cutDiagram {η : ℝ} (hτ : τ.IsSeparated) (hf : τ.IsFine δ η) (A' : Boundary C)
    (hA' : A'.pts = A.pts ∪ τ.feet) (hm : ∀ c, (τ c).IsMonotone) (hcol : D.IsCollar m)
    (hmarg : ∀ c, m < (τ c).margin)
    (hlo : ∀ ℓ, ∀ t ∈ Ioc 0 (2 * δ), m < (τ.splice δ ℓ t).2.2)
    (hhi : ∀ ℓ, ∀ t ∈ Ioc 0 (2 * δ), (τ.splice δ ℓ t).2.2 < 1 - m) :
    (τ.cutDiagram hτ hf A' hA').IsCollar m where
  pos := hcol.pos
  lt := hcol.lt
  bot z u d hu hd := by
    have hz : (relevel u d z).1.2.2 ≤ m := by
      rw [relevel_height]
      exact hu
    have hD : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1.2.2 ≤ m →
        (z ∈ D.figure.1 ↔ z ∈ A.cylinder.1) := by
      intro z hz
      rw [hcol.mem_figure_iff_of_le hz, A.mem_cylinder_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, by linarith [hcol.lt]⟩, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.1, h2⟩⟩
    have hup : ∀ c, ∃ y₁ ∈ Icc (-(τ c).depth) 0,
        (∀ q : ℝ × ℝ, q.2 < y₁ →
          ((τ c).chart q).1 = 1 / 2 ∧ ((τ c).chart q).2.1 = (τ c).shift + q.1) ∧
        ∀ x ∈ Icc ((τ c).column - (τ c).halfWidth) ((τ c).column + (τ c).halfWidth),
          m < ((τ c).chart (x, y₁)).2.2 := by
      intro c
      have h1 := hmarg c
      have h2 := (τ c).margin_lt
      have h3 := hcol.pos
      refine ⟨(m + (τ c).margin) / 2 - (τ c).depth, ⟨by linarith, by linarith⟩,
        fun q hq => ?_, fun x _ => ?_⟩
      · rw [(τ c).chart_foot q (by linarith)]
        exact ⟨rfl, rfl⟩
      · rw [(τ c).chart_height_of_lt (by simp only; linarith)]
        simp only
        linarith
    rw [mem_figure_cutDiagram_iff_mem_cylinder hτ hf A' hA' hm (by linarith [hcol.lt]) hD hup
      (fun c _ hq => (hcol.lt_plaque c hq).1) hlo hz, A'.relevel_mem_cylinder_iff hd]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, by linarith [hcol.lt]⟩, h2⟩⟩
  top z u d hu hd := by
    have hz : 1 - m ≤ (relevel u d z).1.2.2 := by
      rw [relevel_height]
      exact hu
    rw [mem_figure_cutDiagram_iff_of_le_height hτ hf A' hA' hm
      (fun c _ hq => (hcol.lt_plaque c hq).2) hhi hz]
    exact hcol.top z hu hd
  coupon w hw q := by
    obtain ⟨d, -⟩ := hw
    exact d.elim0

/-- The lower end of the tail of the coupon `c` can be turned by the phase `φ` below the height
`m`: the tail is ruled, up to the height `m` at least, and the smooth phase vanishes up to the
height `a > 0` and is `k` full turns from the height `b < m` on; the bottom of the diagram is
centred and `m` is the width of a collar of the diagram in which its framing is the first
coordinate direction; `m` is below the margins of the tails, which descend; the feet of `c` lie
to the right of the points of the bottom, and the feet of every other coupon lie on one side of
them. -/
structure IsTurn (τ : D.TailSystem) (c : Fin D.graph.coupons) (t₁ : ℝ) (K w : ℝ → ℝ × ℝ)
    (φ : ℝ → ℝ) (a b : ℝ) (k : ℤ) (m : ℝ) : Prop where
  ruled : (τ c).IsRuled t₁ K w
  contDiff : ContDiff ℝ ∞ φ
  pos : 0 < a
  eq_zero : ∀ z ≤ a, φ z = 0
  eq_turns : ∀ z, b ≤ z → φ z = k * (2 * Real.pi)
  centred : A.IsCentred
  collar : D.IsCollar m
  flat : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (D.strand r t).2.2 ≤ m → D.framing r t = (1, 0, 0)
  lt_margin : ∀ d, m < (τ d).margin
  le_top : m ≤ t₁ + (τ c).depth
  lt : b < m
  mono : ∀ d, (τ d).IsMonotone
  right : ∀ p ∈ A.pts, p.1.2 < τ.footLeft c
  others : ∀ d, d ≠ c → τ.footRight d < τ.footLeft c ∨ τ.footRight c < τ.footLeft d

/-- The system of tails in which the lower end of the tail of `c` is turned. -/
def turn (h : τ.IsTurn c t₁ K w φ a b k m) : D.TailSystem :=
  Function.update τ c ((τ c).turn h.ruled h.contDiff h.pos (h.lt.trans (h.lt_margin c))
    (h.lt.trans_le h.le_top) h.eq_zero h.eq_turns)

namespace IsTurn

variable (h : τ.IsTurn c t₁ K w φ a b k m)

/-- The tail of `c` in the new system is the turned tail. -/
theorem turn_self : turn h c = (τ c).turn h.ruled h.contDiff h.pos
    (h.lt.trans (h.lt_margin c)) (h.lt.trans_le h.le_top) h.eq_zero h.eq_turns := by
  unfold turn
  exact Function.update_self ..

/-- The tails of the other coupons are not changed. -/
theorem turn_of_ne {d : Fin D.graph.coupons} (hd : d ≠ c) : turn h d = τ d := by
  unfold turn
  exact Function.update_of_ne hd ..

/-- The bands of the new system have the columns, the widths and the depths of the old ones. -/
theorem turn_band_eq (d : Fin D.graph.coupons) : (turn h d).column = (τ d).column ∧
    (turn h d).halfWidth = (τ d).halfWidth ∧ (turn h d).depth = (τ d).depth := by
  rcases eq_or_ne d c with rfl | hd
  · rw [h.turn_self]
    exact ⟨rfl, rfl, rfl⟩
  · rw [h.turn_of_ne hd]
    exact ⟨rfl, rfl, rfl⟩

/-- The feet of the tails are not moved. -/
theorem turn_shift (d : Fin D.graph.coupons) : (turn h d).shift = (τ d).shift := by
  rcases eq_or_ne d c with rfl | hd
  · rw [h.turn_self]
    rfl
  · rw [h.turn_of_ne hd]

/-- The new system has the columns of the legs of the old one. -/
theorem turn_legColumn : (turn h).legColumn = τ.legColumn :=
  (legCurve_eq_of_band_eq h.turn_band_eq).1

/-- The new system has the plane curves of the legs of the old one. -/
theorem turn_legCurve : (turn h).legCurve = τ.legCurve :=
  (legCurve_eq_of_band_eq h.turn_band_eq).2.1

/-- The continuations of the legs of the new system take the same times. -/
theorem turn_legTime : (turn h).legTime = τ.legTime :=
  (legCurve_eq_of_band_eq h.turn_band_eq).2.2.1

/-- The legs of the new system have the speeds of the old one. -/
theorem turn_legSpeed : (turn h).legSpeed = τ.legSpeed :=
  funext fun ℓ => legSpeed_congr _ _ ℓ

/-- The continuations of the legs of the new system take the same times to reach the bottom
face. -/
theorem turn_lead : (turn h).lead = τ.lead := by
  funext ℓ
  rw [lead, lead, h.turn_legTime, h.turn_legSpeed]

/-- The ribbons are prolonged by the same times in the two systems. -/
theorem turn_endLead : (turn h).endLead = τ.endLead := by
  funext b
  unfold endLead
  rw [h.turn_lead]

/-- The parameters of the cut ribbons are the same in the two systems. -/
theorem turn_cutParam : (turn h).cutParam = τ.cutParam := by
  funext r s
  rw [cutParam, cutParam, h.turn_endLead]

/-- The two systems have the same feet. -/
theorem turn_foot : (turn h).foot = τ.foot := by
  funext ℓ
  unfold foot
  rw [h.turn_shift, h.turn_legColumn]

/-- The two systems have the same feet. -/
theorem turn_feet : (turn h).feet = τ.feet := by
  unfold feet
  rw [h.turn_foot]

include h

/-- The height `m` of a turn is positive. -/
theorem pos_height : 0 < m := h.collar.pos

/-- Up to the height `m` the ribbons of the diagram lie to the left of the feet of `c`. -/
theorem strand_lt (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hle : (D.strand r s).2.2 ≤ m) : (D.strand r s).2.1 < τ.footLeft c := by
  obtain ⟨a₀, ha₀, x, -, -, -, e, -⟩ := h.collar.exists_point h.centred hs hle one_pos
  rw [e]
  exact h.right a₀ ha₀

/-- The points of the squares and of the bands that are not low in the charts are not low in
the cube. -/
theorem le_chart_height (d : Fin D.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ (τ d).region) {m' : ℝ}
    (hm0 : 0 ≤ m') (hm' : m' ≤ m) (hle : m' ≤ q.2 + (τ d).depth) :
    m' ≤ ((τ d).chart q).2.2 :=
  (τ d).le_chart_height_of_mem_region (h.mono d) hm0 (hm'.trans_lt (h.lt_margin d))
    (fun _ hq => hm'.trans (h.collar.lt_plaque d hq).1.le) hq hle

/-- **The system with the lower end of a tail turned is separated**, if the system is: below
the height `m` the turned cable stays within the width of the band of the axis through the foot
of its middle column, away from the vertical ribbons of the diagram and from the feet of the
other coupons. -/
theorem isSeparated_turn (hτ : τ.IsSeparated) : (turn h).IsSeparated := by
  unfold turn Tail.turn
  refine hτ.update_rule h.ruled _ _ _ _ _ _ _ _ ?_
  intro ℓ hℓ z hz
  subst hℓ
  have hzm : z < m := hz.2.trans h.lt
  have hb0 : 0 ≤ b := (h.pos.le.trans hz.1).trans hz.2.le
  have hzt : z ≤ t₁ + (τ ℓ.coupon).depth := hzm.le.trans h.le_top
  rw [h.ruled.turn_row_eq φ (hzm.trans (h.lt_margin _)) hzt,
    (h.ruled.foot (hzm.trans (h.lt_margin _)) hzt).1]
  have hcol := τ.legColumn_mem ℓ
  have hξ : |τ.legColumn ℓ - (τ ℓ.coupon).column| < (τ ℓ.coupon).halfWidth :=
    abs_lt.2 ⟨by linarith [hcol.1], by linarith [hcol.2]⟩
  have hc : |(τ.legColumn ℓ - (τ ℓ.coupon).column) * Real.cos (φ z)| <
      (τ ℓ.coupon).halfWidth := by
    rw [abs_mul]
    calc |τ.legColumn ℓ - (τ ℓ.coupon).column| * |Real.cos (φ z)|
        ≤ |τ.legColumn ℓ - (τ ℓ.coupon).column| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |τ.legColumn ℓ - (τ ℓ.coupon).column| := mul_one _
      _ < _ := hξ
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  obtain ⟨P, hP⟩ : ∃ P : ℝ × ℝ × ℝ, P = atHeight (((1 / 2 : ℝ), (τ ℓ.coupon).shift +
      (τ ℓ.coupon).column) + (τ.legColumn ℓ - (τ ℓ.coupon).column) •
        (-Real.sin (φ z), Real.cos (φ z))) z := ⟨_, rfl⟩
  rw [← hP]
  have hP1 : P.2.1 = (τ ℓ.coupon).shift + (τ ℓ.coupon).column +
      (τ.legColumn ℓ - (τ ℓ.coupon).column) * Real.cos (φ z) := by
    rw [hP]
    rfl
  have hP2 : P.2.2 = z := by
    rw [hP]
    rfl
  have hl : τ.footLeft ℓ.coupon < P.2.1 := by
    rw [hP1]
    unfold footLeft
    linarith
  have hr : P.2.1 < τ.footRight ℓ.coupon := by
    rw [hP1]
    unfold footRight
    linarith
  rintro ((hr' | hc') | hu)
  · -- a point of a ribbon of the diagram
    simp only [mem_iUnion] at hr'
    obtain ⟨r, s, hs, e⟩ := hr'
    have := h.strand_lt r hs (by rw [e, hP2]; exact hzm.le)
    rw [e] at this
    linarith
  · -- a point of the continuations of another coupon
    simp only [mem_iUnion] at hc'
    obtain ⟨d, hd, q', hq', e⟩ := hc'
    have hreg := τ.core_subset_region d hq'
    have hlow : q'.2 + (τ d).depth < m := by
      by_contra hcon
      have := h.le_chart_height d hreg h.pos_height.le le_rfl (not_lt.1 hcon)
      rw [e, hP2] at this
      linarith
    have hmarg := h.lt_margin d
    have hfst := (τ d).fst_mem_of_mem_region hreg (hlow.trans hmarg)
    rw [(τ d).chart_foot q' (by linarith)] at e
    have e1 : (τ d).shift + q'.1 = P.2.1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    rcases h.others d hd with ho | ho
    · unfold footRight at ho
      linarith [hfst.2]
    · unfold footLeft at ho
      linarith [hfst.1]
  · -- a point of the upper parts of the continuations of the coupon
    obtain ⟨q', ⟨hq', hb⟩, e⟩ := hu
    have := h.le_chart_height ℓ.coupon (τ.core_subset_region _ hq') hb0 h.lt.le hb
    rw [e, hP2] at this
    linarith [hz.2]

/-! ### The continuations of the legs -/

/-- The continuation of a leg of another coupon is not changed. -/
theorem turn_cont_of_ne {ℓ : D.graph.Leg} (hℓ : ℓ.coupon ≠ c) : (turn h).cont ℓ = τ.cont ℓ := by
  funext t
  rw [cont, cont, h.turn_legCurve, h.turn_legSpeed, h.turn_of_ne hℓ]

/-- The framing of the continuation of a leg of another coupon is not changed. -/
theorem turn_contFrame_of_ne {ℓ : D.graph.Leg} (hℓ : ℓ.coupon ≠ c) :
    (turn h).contFrame ℓ = τ.contFrame ℓ := by
  funext t
  rw [contFrame, contFrame, h.turn_legCurve, h.turn_legSpeed, h.turn_of_ne hℓ]

/-- **The lower end of the continuation of a leg of `c` is turned.** Near a time at which the
continuation of the leg runs down its column below the height `m`, the new continuation is the
old one turned about the axis through the foot of the middle column, and its framing vector is
the normal vector of the turned band. -/
theorem turn_cont_low {ℓ : D.graph.Leg} (hℓ : ℓ.coupon = c) {t : ℝ}
    (hgt : τ.legTime ℓ - (τ ℓ.coupon).depth < τ.legSpeed ℓ * t)
    (hlow : τ.legTime ℓ - τ.legSpeed ℓ * t < m) :
    (turn h).cont ℓ =ᶠ[𝓝 t]
        (fun x => spinBand ((τ c).shift + (τ c).column) φ (τ.cont ℓ x)) ∧
      (turn h).contFrame ℓ t = spinNormal ((τ c).shift + (τ c).column) φ (τ.cont ℓ t) := by
  subst hℓ
  have hmarg := h.lt_margin ℓ.coupon
  have hopen : IsOpen {x : ℝ | τ.legTime ℓ - (τ ℓ.coupon).depth < τ.legSpeed ℓ * x ∧
      τ.legTime ℓ - τ.legSpeed ℓ * x < m} :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
      (isOpen_lt (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const)
  have htop := h.le_top
  have key : ∀ x : ℝ, τ.legTime ℓ - (τ ℓ.coupon).depth < τ.legSpeed ℓ * x →
      τ.legTime ℓ - τ.legSpeed ℓ * x < m →
      (τ.legCurve ℓ (τ.legSpeed ℓ * x)).2 + (τ ℓ.coupon).depth < (τ ℓ.coupon).margin ∧
        (τ.legCurve ℓ (τ.legSpeed ℓ * x)).2 < t₁ := by
    intro x h1 h2
    rw [τ.legCurve_of_ge ℓ h1.le]
    simp only
    constructor <;> linarith
  constructor
  · filter_upwards [hopen.mem_nhds ⟨hgt, hlow⟩] with x hx
    rw [cont, cont, h.turn_legCurve, h.turn_legSpeed, h.turn_self]
    exact Tail.turn_chart_of_lt _ _ _ _ _ _ _ (key x hx.1 hx.2).1 (key x hx.1 hx.2).2.le
  · rw [contFrame, h.turn_legCurve, h.turn_legSpeed, h.turn_self, cont]
    exact Tail.chartNormal_turn_of_lt _ _ _ _ _ _ _ (key t hgt hlow).1 (key t hgt hlow).2

/-- **Above the turn the continuation of a leg of `c` is not changed.** -/
theorem turn_cont_high {ℓ : D.graph.Leg} (hℓ : ℓ.coupon = c) {t : ℝ}
    (hhigh : b < (τ.legCurve ℓ (τ.legSpeed ℓ * t)).2 + (τ ℓ.coupon).depth) :
    (turn h).cont ℓ =ᶠ[𝓝 t] τ.cont ℓ ∧ (turn h).contFrame ℓ t = τ.contFrame ℓ t := by
  subst hℓ
  have hc : ContinuousAt (fun x : ℝ => (τ.legCurve ℓ (τ.legSpeed ℓ * x)).2 +
      (τ ℓ.coupon).depth) t :=
    ((continuous_snd.comp ((τ.contDiff_legCurve ℓ).continuous.comp
      (continuous_const.mul continuous_id))).add continuous_const).continuousAt
  have ho : IsOpen {q : ℝ × ℝ | b < q.2 + (τ ℓ.coupon).depth} :=
    isOpen_lt continuous_const (continuous_snd.add continuous_const)
  have hev : (turn h ℓ.coupon).chart =ᶠ[𝓝 (τ.legCurve ℓ (τ.legSpeed ℓ * t))]
      (τ ℓ.coupon).chart := by
    filter_upwards [ho.mem_nhds hhigh] with q hq
    rw [h.turn_self]
    exact Tail.turn_chart_of_ge _ _ _ _ _ _ _ (le_of_lt hq)
  constructor
  · filter_upwards [hc.eventually (lt_mem_nhds hhigh)] with x hx
    rw [cont, cont, h.turn_legCurve, h.turn_legSpeed, h.turn_self]
    exact Tail.turn_chart_of_ge _ _ _ _ _ _ _ hx.le
  · rw [contFrame, contFrame, h.turn_legCurve, h.turn_legSpeed, chartNormal, chartNormal,
      hev.fderiv_eq]

/-! ### The cut ribbons of the two systems -/

/-- A relation between the spliced curves of a leg in the two systems, near a time after the
base, passes to the cut ribbons near the parameter of that time. -/
theorem cut_eventuallyEq_of_splice (hδ : 0 < δ) (ℓ : D.graph.Leg) {s t : ℝ} (ht : -1 < t)
    (hut : τ.cutParam (D.graph.legEnd ℓ).1 s =
      level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t)
    {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : (turn h).splice δ ℓ =ᶠ[𝓝 t] fun x => G (τ.splice δ ℓ x)) :
    (turn h).cutStrand δ (D.graph.legEnd ℓ).1 =ᶠ[𝓝 s]
      fun s' => G (τ.cutStrand δ (D.graph.legEnd ℓ).1 s') := by
  have hc := (τ.continuous_legClock ℓ).continuousAt (x := s)
  have hts := τ.legClock_eq ℓ hut
  have h1 : ∀ᶠ s' in 𝓝 s, -1 < outward (D.graph.legEnd ℓ).2 *
      (τ.cutParam (D.graph.legEnd ℓ).1 s' - level (D.graph.legEnd ℓ).2) :=
    hc.eventually (lt_mem_nhds (by beta_reduce; rw [hts]; exact ht))
  have h2 : ∀ᶠ s' in 𝓝 s, (turn h).splice δ ℓ (outward (D.graph.legEnd ℓ).2 *
      (τ.cutParam (D.graph.legEnd ℓ).1 s' - level (D.graph.legEnd ℓ).2)) =
      G (τ.splice δ ℓ (outward (D.graph.legEnd ℓ).2 *
        (τ.cutParam (D.graph.legEnd ℓ).1 s' - level (D.graph.legEnd ℓ).2))) := by
    have : ∀ᶠ x in 𝓝 (outward (D.graph.legEnd ℓ).2 *
        (τ.cutParam (D.graph.legEnd ℓ).1 s - level (D.graph.legEnd ℓ).2)),
        (turn h).splice δ ℓ x = G (τ.splice δ ℓ x) := by
      rw [hts]
      exact hG
    exact hc.eventually this
  filter_upwards [h1, h2] with s' g1 g2
  rw [cutStrand, cutStrand, h.turn_cutParam, (turn h).cutPath_eq_splice_time hδ ℓ g1.le,
    τ.cutPath_eq_splice_time hδ ℓ g1.le, g2]

/-- **The lower end of the cable of `c` is turned.** Near a parameter at which the cut ribbon
of a leg of `c` runs down its column below the height `m`, the ribbon cut along the new system
is the ribbon cut along the old one turned about the axis through the foot of the middle
column, and its framing vector is the normal vector of the turned band. -/
theorem cut_eventuallyEq_spinBand (hδ : 0 < δ) {ℓ : D.graph.Leg} (hℓ : ℓ.coupon = c)
    {s t : ℝ} (ht2 : 2 * δ < t)
    (hut : τ.cutParam (D.graph.legEnd ℓ).1 s =
      level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t)
    (hgt : τ.legTime ℓ - (τ ℓ.coupon).depth < τ.legSpeed ℓ * t)
    (hlow : τ.legTime ℓ - τ.legSpeed ℓ * t < m) :
    (turn h).cutStrand δ (D.graph.legEnd ℓ).1 =ᶠ[𝓝 s] (fun s' =>
        spinBand ((τ c).shift + (τ c).column) φ (τ.cutStrand δ (D.graph.legEnd ℓ).1 s')) ∧
      (turn h).cutFraming δ (D.graph.legEnd ℓ).1 s =
        spinNormal ((τ c).shift + (τ c).column) φ (τ.cutStrand δ (D.graph.legEnd ℓ).1 s) := by
  obtain ⟨e1, e2⟩ := h.turn_cont_low hℓ hgt hlow
  have hut' : (turn h).cutParam (D.graph.legEnd ℓ).1 s =
      level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t := by
    rw [h.turn_cutParam]
    exact hut
  constructor
  · refine h.cut_eventuallyEq_of_splice hδ ℓ (by linarith) hut ?_
    filter_upwards [e1, Ioi_mem_nhds ht2] with x hx hx2
    rw [(turn h).splice_of_ge hδ ℓ (le_of_lt hx2), τ.splice_of_ge hδ ℓ (le_of_lt hx2), hx]
  · rw [((turn h).cutStrand_eq_cont hδ ℓ ht2.le hut').2, (τ.cutStrand_eq_cont hδ ℓ ht2.le hut).1,
      e2]

/-- **Away from the lower end of the cable of `c` the cut ribbons are not changed.** For a
small splicing width, near every parameter the ribbons cut along the two systems are the same
curve, with the same framing vector at the parameter, unless the parameter is one at which the
cut ribbon of a leg of `c` runs down its column up to the height `b`. -/
theorem cut_eventuallyEq_or (hδ : 0 < δ)
    (hturn : ∀ ℓ : D.graph.Leg, τ.legSpeed ℓ * (2 * δ) < (τ ℓ.coupon).turnSize)
    (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((turn h).cutStrand δ r =ᶠ[𝓝 s] τ.cutStrand δ r ∧
        (turn h).cutFraming δ r s = τ.cutFraming δ r s) ∨
      ∃ ℓ : D.graph.Leg, ℓ.coupon = c ∧ (D.graph.legEnd ℓ).1 = r ∧ ∃ t : ℝ, 2 * δ < t ∧
        τ.cutParam r s = level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t ∧
        τ.legTime ℓ - (τ ℓ.coupon).depth < τ.legSpeed ℓ * t ∧
        τ.legTime ℓ - τ.legSpeed ℓ * t ≤ b := by
  rcases τ.cutPath_cases r (τ.cutParam_mem r hs) with hu | ⟨ℓ, rfl, t, ht, hut⟩
  · -- on the ribbon of the diagram
    left
    have hcont : ContinuousAt (τ.cutParam r) s := (τ.contDiff_cutParam r).continuous.continuousAt
    constructor
    · filter_upwards [hcont.eventually (Ioo_mem_nhds
        (show -δ < τ.cutParam r s by linarith [hu.1])
        (show τ.cutParam r s < 1 + δ by linarith [hu.2]))] with s' hs'
      rw [cutStrand, cutStrand, h.turn_cutParam, (turn h).cutPath_eq_strand hδ _ hs'.1.le hs'.2.le,
        τ.cutPath_eq_strand hδ _ hs'.1.le hs'.2.le]
    · rw [cutFraming, cutFraming, h.turn_cutParam,
        (turn h).cutFramePath_eq_framing hδ r (by linarith [hu.1]) (by linarith [hu.2]),
        τ.cutFramePath_eq_framing hδ r (by linarith [hu.1]) (by linarith [hu.2])]
  · -- on the spliced curve of a leg
    have hut' : (turn h).cutParam (D.graph.legEnd ℓ).1 s =
        level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t := by
      rw [h.turn_cutParam]
      exact hut
    have hfr : (turn h).cutFraming δ (D.graph.legEnd ℓ).1 s = (turn h).spliceFrame δ ℓ t := by
      rw [cutFraming, hut', (turn h).cutFramePath_eq_spliceFrame hδ ℓ (by linarith [ht.1])]
    have hfr' : τ.cutFraming δ (D.graph.legEnd ℓ).1 s = τ.spliceFrame δ ℓ t := by
      rw [cutFraming, hut, τ.cutFramePath_eq_spliceFrame hδ ℓ (by linarith [ht.1])]
    -- it is enough to compare the spliced curves near the time `t`
    have key : ((turn h).splice δ ℓ =ᶠ[𝓝 t] τ.splice δ ℓ ∧
        (turn h).spliceFrame δ ℓ t = τ.spliceFrame δ ℓ t) →
        ((turn h).cutStrand δ (D.graph.legEnd ℓ).1 =ᶠ[𝓝 s] τ.cutStrand δ (D.graph.legEnd ℓ).1 ∧
          (turn h).cutFraming δ (D.graph.legEnd ℓ).1 s =
            τ.cutFraming δ (D.graph.legEnd ℓ).1 s) := by
      rintro ⟨k1, k2⟩
      exact ⟨h.cut_eventuallyEq_of_splice hδ ℓ (by linarith [ht.1]) hut (G := fun p => p) k1,
        by rw [hfr, hfr', k2]⟩
    rcases lt_or_ge (τ.legSpeed ℓ * t) (τ ℓ.coupon).turnSize with hlt | hge
    · -- the straight start of the continuation
      left
      apply key
      refine ⟨?_, (τ.spliceFrame_congr (turn h) hδ ℓ hlt).symm⟩
      have hopen : IsOpen {x : ℝ | τ.legSpeed ℓ * x < (τ ℓ.coupon).turnSize} :=
        isOpen_lt (continuous_const.mul continuous_id) continuous_const
      filter_upwards [hopen.mem_nhds hlt] with x hx
      exact (τ.splice_congr (turn h) hδ ℓ hx).symm
    · -- on the continuation of the leg
      have ht2 : 2 * δ < t := by
        have := lt_of_lt_of_le (hturn ℓ) hge
        exact lt_of_mul_lt_mul_left this (τ.legSpeed_pos ℓ).le
      have hsplice : ∀ᶠ x in 𝓝 t, τ.splice δ ℓ x = τ.cont ℓ x ∧
          (turn h).splice δ ℓ x = (turn h).cont ℓ x := by
        filter_upwards [Ioi_mem_nhds ht2] with x hx
        exact ⟨τ.splice_of_ge hδ ℓ (le_of_lt hx), (turn h).splice_of_ge hδ ℓ (le_of_lt hx)⟩
      have key' : ((turn h).cont ℓ =ᶠ[𝓝 t] τ.cont ℓ ∧
          (turn h).contFrame ℓ t = τ.contFrame ℓ t) →
          ((turn h).cutStrand δ (D.graph.legEnd ℓ).1 =ᶠ[𝓝 s]
              τ.cutStrand δ (D.graph.legEnd ℓ).1 ∧
            (turn h).cutFraming δ (D.graph.legEnd ℓ).1 s =
              τ.cutFraming δ (D.graph.legEnd ℓ).1 s) := by
        rintro ⟨k1, k2⟩
        apply key
        refine ⟨?_, by rw [(turn h).spliceFrame_of_ge hδ ℓ ht2.le,
          τ.spliceFrame_of_ge hδ ℓ ht2.le, k2]⟩
        filter_upwards [hsplice, k1] with x hx hx'
        rw [hx.2, hx.1, hx']
      by_cases hℓ : ℓ.coupon = c
      · by_cases hb : b < (τ.legCurve ℓ (τ.legSpeed ℓ * t)).2 + (τ ℓ.coupon).depth
        · exact Or.inl (key' (h.turn_cont_high hℓ hb))
        · right
          have hm := τ.legSpeed_mul_mem ℓ ⟨ht.1.le, ht.2⟩
          have hgt : τ.legTime ℓ - (τ ℓ.coupon).depth < τ.legSpeed ℓ * t := by
            by_contra hle
            have hq := τ.legCurve_mem_unitSquare ℓ hm.1 (not_lt.1 hle)
            have h0 : 0 ≤ (τ.legCurve ℓ (τ.legSpeed ℓ * t)).2 := hq.2.1
            have h1 := h.lt_margin ℓ.coupon
            have h2 := (τ ℓ.coupon).margin_lt
            exact hb (by linarith [h.lt])
          refine ⟨ℓ, hℓ, rfl, t, ht2, hut, hgt, ?_⟩
          rw [τ.legCurve_of_ge ℓ hgt.le] at hb
          simp only at hb
          linarith [not_lt.1 hb]
      · exact Or.inl (key' ⟨by rw [h.turn_cont_of_ne hℓ], by rw [h.turn_contFrame_of_ne hℓ]⟩)

/-- **Away from the lower end of the cable of `c` the cut ribbons are not changed**: near a
parameter at which the ribbon cut along the old system does not lie, at most at the height `b`,
within the width of the band of the axis through the foot of the middle column of `c`. -/
theorem cut_eventuallyEq_of_not (hδ : 0 < δ)
    (hturn : ∀ ℓ : D.graph.Leg, τ.legSpeed ℓ * (2 * δ) < (τ ℓ.coupon).turnSize)
    (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hnot : ¬((τ.cutStrand δ r s).2.2 ≤ b ∧
      |(τ.cutStrand δ r s).2.1 - ((τ c).shift + (τ c).column)| ≤ (τ c).halfWidth)) :
    (turn h).cutStrand δ r =ᶠ[𝓝 s] τ.cutStrand δ r ∧
      (turn h).cutFraming δ r s = τ.cutFraming δ r s := by
  rcases h.cut_eventuallyEq_or hδ hturn r hs with hU | ⟨ℓ, hℓ, rfl, t, ht2, hut, hgt, hle⟩
  · exact hU
  · exfalso
    apply hnot
    subst hℓ
    have hmarg := h.lt_margin ℓ.coupon
    rw [(τ.cutStrand_eq_cont hδ ℓ ht2.le hut).1,
      (τ.cont_of_lt_margin ℓ hgt (by linarith [h.lt])).1]
    have hcol := τ.legColumn_mem ℓ
    refine ⟨hle, ?_⟩
    rw [abs_le]
    constructor
    · show -(τ ℓ.coupon).halfWidth ≤ (τ ℓ.coupon).shift + τ.legColumn ℓ -
        ((τ ℓ.coupon).shift + (τ ℓ.coupon).column)
      linarith [hcol.1]
    · show (τ ℓ.coupon).shift + τ.legColumn ℓ -
        ((τ ℓ.coupon).shift + (τ ℓ.coupon).column) ≤ (τ ℓ.coupon).halfWidth
      linarith [hcol.2]

/-- The heights below `m` of the charts of the bands are heights below `m` of the cube, and
the squares of the coupons lie above `m`: the hypotheses on the low points of the cut
ribbons. -/
theorem exists_forall_low_time : ∃ δ₂ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₂, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    (τ.cutStrand δ r s).2.2 < m →
      τ.cutParam r s ∈ Icc (0 : ℝ) 1 ∨
      ∃ ℓ : D.graph.Leg, (D.graph.legEnd ℓ).1 = r ∧ ∃ t : ℝ, 2 * δ < t ∧
        τ.cutParam r s = level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t ∧
        τ.legTime ℓ - (τ ℓ.coupon).depth < τ.legSpeed ℓ * t ∧
        τ.legTime ℓ - τ.legSpeed ℓ * t < m :=
  τ.exists_forall_low_time (m₁ := m) (fun d _ hq => (h.collar.lt_plaque d hq).1)
    (fun d _ hq hle =>
      h.le_chart_height d ((τ d).subset_region_right hq) h.pos_height.le le_rfl hle)

/-- **Below the height `m` the ribbons cut along the old system are framed by the first
coordinate direction**, for every small splicing width. -/
theorem exists_forall_flat : ∃ δ₂ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₂, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    (τ.cutStrand δ r s).2.2 < m → τ.cutFraming δ r s = (1, 0, 0) := by
  obtain ⟨δ₂, hδ₂, H⟩ := h.exists_forall_low_time
  refine ⟨δ₂, hδ₂, fun δ hδ r s hs hlow => ?_⟩
  rcases H δ hδ r s hs hlow with hu | ⟨ℓ, rfl, t, ht2, hut, hgt, hz⟩
  · have e : τ.cutStrand δ r s = D.strand r (τ.cutParam r s) := by
      rw [cutStrand, τ.cutPath_eq_strand hδ.1 r (by linarith [hu.1, hδ.1])
        (by linarith [hu.2, hδ.1])]
    rw [cutFraming, τ.cutFramePath_eq_framing hδ.1 r (by linarith [hu.1, hδ.1])
      (by linarith [hu.2, hδ.1])]
    exact h.flat r _ hu (by rw [← e]; exact hlow.le)
  · exact (τ.cutStrand_eq_cont hδ.1 ℓ ht2.le hut).2.trans
      (τ.cont_of_lt_margin ℓ hgt (hz.trans (h.lt_margin _))).2

/-- **Below the height `m` the cable of `c` is turned**, for every small splicing width: near
a parameter at which the ribbon cut along the old system lies below `m`, within the width of
the band of the axis through the foot of the middle column of `c`, the ribbon cut along the new
system is the old one turned about the axis, framed by the normal vector of the turned band. -/
theorem exists_forall_spin : ∃ δ₂ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₂, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    (τ.cutStrand δ r s).2.2 < m →
    |(τ.cutStrand δ r s).2.1 - ((τ c).shift + (τ c).column)| ≤ (τ c).halfWidth →
      (turn h).cutStrand δ r =ᶠ[𝓝 s]
          (fun s' => spinBand ((τ c).shift + (τ c).column) φ (τ.cutStrand δ r s')) ∧
        (turn h).cutFraming δ r s =
          spinNormal ((τ c).shift + (τ c).column) φ (τ.cutStrand δ r s) := by
  obtain ⟨δ₂, hδ₂, H⟩ := h.exists_forall_low_time
  refine ⟨δ₂, hδ₂, fun δ hδ r s hs hlow hnear => ?_⟩
  obtain ⟨hn1, hn2⟩ := abs_le.1 hnear
  rcases H δ hδ r s hs hlow with hu | ⟨ℓ, rfl, t, ht2, hut, hgt, hz⟩
  · -- a point of a ribbon of the diagram lies to the left of the feet of `c`
    exfalso
    have e : τ.cutStrand δ r s = D.strand r (τ.cutParam r s) := by
      rw [cutStrand, τ.cutPath_eq_strand hδ.1 r (by linarith [hu.1, hδ.1])
        (by linarith [hu.2, hδ.1])]
    have := h.strand_lt r hu (by rw [← e]; exact hlow.le)
    rw [← e] at this
    unfold footLeft at this
    linarith
  · by_cases hℓ : ℓ.coupon = c
    · exact h.cut_eventuallyEq_spinBand hδ.1 hℓ ht2 hut hgt hz
    · -- a foot of another coupon lies outside the band of `c`
      exfalso
      have e := (τ.cutStrand_eq_cont hδ.1 ℓ ht2.le hut).1
      rw [(τ.cont_of_lt_margin ℓ hgt (hz.trans (h.lt_margin _))).1] at e
      rw [e] at hn1 hn2
      have hcol := τ.legColumn_mem ℓ
      rcases h.others ℓ.coupon hℓ with ho | ho
      · unfold footRight footLeft at ho
        simp only at hn1
        linarith [hcol.2]
      · unfold footRight footLeft at ho
        simp only at hn2
        linarith [hcol.1]

end IsTurn

end TailSystem

end Diagram

section Value

open Autonomous TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

namespace TailSystem

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} {t₁ : ℝ} {K w : ℝ → ℝ × ℝ} {φ : ℝ → ℝ}
  {a b m : ℝ} {k : ℤ}

/-- **Turning the lower end of a tail does not change the value of the cuts.** Let the lower
end of the tail of the coupon `c` of a separated system of tails of a diagram without annular
ribbons be turned by a phase that vanishes up to a height `a ≤ b`, and let the feet of the
coupons stand to the right of the points of the bottom, in the order `σ`. Then the diagrams cut
along the system and along the system with the tail turned have the same value with plugs: the
cable of `c` is turned by whole turns in the bottom collar of the cut diagram, and the plug of
`c` absorbs the turns. -/
theorem IsTurn.cutsSameVal_turn (h : τ.IsTurn c t₁ K w φ a b k m) (hab : a ≤ b)
    (hann : ∀ r, D.graph.annular r = false) (hsep : τ.IsSeparated)
    (hsep' : (turn h).IsSeparated) (hr : τ.IsRightFooted) {σ : List (Fin D.graph.coupons)}
    (hσ : τ.IsFootOrder σ) (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) :
    CutsSameVal hθ p σ τ (turn h) (τ.bottom hsep) ((turn h).bottom hsep') := by
  have hbot : (turn h).bottom hsep' = τ.bottom hsep :=
    Boundary.eq_of_pts_eq (by rw [bottom_pts, bottom_pts, h.turn_feet])
  obtain ⟨δa, hδa, hcut⟩ := hsep.exists_forall_cut
  obtain ⟨δb, hδb, hcut'⟩ := hsep'.exists_forall_cut
  generalize (turn h).bottom hsep' = A₂ at hcut' hbot ⊢
  subst hbot
  obtain ⟨η, -, hfine⟩ := exists_isFine hsep
  obtain ⟨δc, hδc, hflat⟩ := h.exists_forall_flat
  obtain ⟨δd, hδd, hspin⟩ := h.exists_forall_spin
  have hlo := τ.eventually_lt_height_splice (H := m)
    fun d _ hq => (h.collar.lt_plaque d hq).1
  have hhi := τ.eventually_height_splice_lt (h := 1 - m)
    fun d _ hq => (h.collar.lt_plaque d hq).2
  have hturn : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ℓ : D.graph.Leg,
      τ.legSpeed ℓ * (2 * δ) < (τ ℓ.coupon).turnSize := by
    refine eventually_all.2 fun ℓ => ?_
    have hpos : 0 < (τ ℓ.coupon).turnSize / (2 * τ.legSpeed ℓ) :=
      div_pos (τ ℓ.coupon).turnSize_pos (mul_pos two_pos (τ.legSpeed_pos ℓ))
    filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
    have := (lt_div_iff₀ (mul_pos two_pos (τ.legSpeed_pos ℓ))).1 hδ.2
    linarith
  have hab' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (min δa δb) := Ioo_mem_nhdsGT (lt_min hδa hδb)
  have hc' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 δc := Ioo_mem_nhdsGT hδc
  have hd' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 δd := Ioo_mem_nhdsGT hδd
  obtain ⟨δ, hf, hlo, hhi, hturn, hδab, hδc', hδd'⟩ :=
    (hfine.and (hlo.and (hhi.and (hturn.and (hab'.and (hc'.and hd')))))).exists
  have hδ0 : 0 < δ := hδab.1
  have hE := hasStrands_cutDiagram hsep hf (τ.bottom hsep) rfl
  have hcolE := isCollar_cutDiagram hsep hf (τ.bottom hsep) rfl h.mono h.collar h.lt_margin
    hlo hhi
  obtain ⟨F, hF⟩ := hcut' δ ⟨hδ0, lt_of_lt_of_le hδab.2 (min_le_right _ _)⟩
  refine CutsSameVal.of_plugVal_eq (lt_min hδa hδb)
    (fun δ' hδ' => hcut δ' ⟨hδ'.1, lt_of_lt_of_le hδ'.2 (min_le_left _ _)⟩)
    (fun δ' hδ' => hcut' δ' ⟨hδ'.1, lt_of_lt_of_le hδ'.2 (min_le_right _ _)⟩) hδab hδab hE hF ?_
  intro h₁ h₂ hA₁ hA₂ hB hw₁ hw₂
  obtain ⟨σ₁, σ₂, rfl⟩ := List.append_of_mem (hσ.1 c)
  have hfoot : ∀ (σ' : List (Fin D.graph.coupons)) a, a ∈ σ'.flatMap τ.footList →
      ∃ c' ∈ σ', τ.footLeft c' < a.1.2 ∧ a.1.2 < τ.footRight c' := by
    intro σ' a ha
    obtain ⟨c', hc', hac'⟩ := List.mem_flatMap.1 ha
    obtain ⟨ℓ, rfl, rfl⟩ := τ.mem_footList.1 hac'
    exact ⟨_, hc', τ.footLeft_lt_foot ℓ, τ.foot_lt_footRight ℓ⟩
  have hlen : ∀ σ' : List (Fin D.graph.coupons),
      (σ'.flatMap τ.footList).length = (D.footWords σ').length := by
    intro σ'
    induction σ' with
    | nil => rfl
    | cons c' σ' ih =>
      rw [List.flatMap_cons, List.length_append, ih, footWords, List.length_append,
        ← τ.map_footList c', List.length_map]
  have hpw := hσ.2
  rw [List.pairwise_append, List.pairwise_cons] at hpw
  obtain ⟨-, ⟨hc₂, -⟩, hc₁⟩ := hpw
  have hc₀ : b < (b + m) / 2 ∧ (b + m) / 2 < m := ⟨by linarith [h.lt], by linarith [h.lt]⟩
  refine plugVal_eq_of_spinBand hθ p h₁ h₂ (fun r => hann r) hA₁ hB hw₁ hF
    (c₀ := (b + m) / 2) (hcolE.mono (by linarith [h.pos]) hc₀.2.le)
    (fun r t ht hle => hflat δ hδc' r t ht (lt_of_le_of_lt hle hc₀.2))
    (τ c).halfWidth_pos (by linarith [(τ c).foot_pos]) (by linarith [(τ c).foot_lt])
    h.contDiff h.pos hab hc₀.1 h.eq_zero h.eq_turns
    (fun r t ht hlow hnear => hspin δ hδd' r t ht (hlow.trans hc₀.2) hnear)
    (fun r t ht hnot => h.cut_eventuallyEq_of_not hδ0 hturn r ht
      fun hh => hnot ⟨lt_of_le_of_lt hh.1 hc₀.1, hh.2⟩)
    (P₁ := A.pointList ++ σ₁.flatMap τ.footList) (P₂ := τ.footList c)
    (P₃ := σ₂.flatMap τ.footList) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [τ.pointList_eq hσ hr (bottom_pts hsep), List.flatMap_append, List.flatMap_cons,
      List.append_assoc]
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · have := hr a (A.mem_pointList.1 ha) c
      unfold footLeft at this
      linarith
    · obtain ⟨c', hc', -, h2⟩ := hfoot σ₁ a ha
      have := hc₁ c' hc' c (by simp)
      unfold footLeft at this
      linarith
  · intro a ha
    obtain ⟨ℓ, rfl, rfl⟩ := τ.mem_footList.1 ha
    have h1 := τ.footLeft_lt_foot ℓ
    have h2 := τ.foot_lt_footRight ℓ
    unfold footLeft at h1
    unfold footRight at h2
    rw [abs_lt]
    constructor <;> linarith
  · intro a ha
    obtain ⟨c', hc', h1, -⟩ := hfoot σ₂ a ha
    have := hc₂ c' hc'
    unfold footRight at this
    linarith
  · rw [List.length_append, List.length_append, hlen, Boundary.colWord, List.length_map]
  · rw [← τ.map_footList c, List.length_map]

/-- **The lower end of a ruled tail can be turned by any number of full turns without changing
the value of the cuts.** Let `τ` be a separated system of descending tails of a diagram without
annular ribbons over a centred bottom, with the feet of the coupons to the right of the points
of the bottom, in the order `σ`, and let the tail of the coupon `c` be ruled. For every whole
number `k` and every bound `b₀ > 0` there are a smooth phase `φ` and heights `0 < a < b < b₀`
such that `φ` vanishes up to the height `a` and is `k` full turns from the height `b` on, and
such that the system in which the lower end of the tail of `c` is turned by `φ`
(`RibbonGraphB.Diagram.Tail.turn`) is separated and has cuts of the same value as `τ`. -/
theorem exists_cutsSameVal_turn (hann : ∀ r, D.graph.annular r = false) (hsep : τ.IsSeparated)
    (hmono : ∀ d, (τ d).IsMonotone) (hr : τ.IsRightFooted) {σ : List (Fin D.graph.coupons)}
    (hσ : τ.IsFootOrder σ) (hA : A.IsCentred) (h : (τ c).IsRuled t₁ K w) (k : ℤ) {b₀ : ℝ}
    (hb₀ : 0 < b₀) :
    ∃ (φ : ℝ → ℝ) (a b : ℝ) (hφ : ContDiff ℝ ∞ φ) (ha : 0 < a) (hbm : b < (τ c).margin)
      (hbt : b < t₁ + (τ c).depth) (hφ0 : ∀ z ≤ a, φ z = 0)
      (hφ1 : ∀ z, b ≤ z → φ z = k * (2 * Real.pi))
      (hsep' : TailSystem.IsSeparated
        (Function.update τ c ((τ c).turn h hφ ha hbm hbt hφ0 hφ1))),
      a < b ∧ b < b₀ ∧ ∀ p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c),
        CutsSameVal hθ p σ τ (Function.update τ c ((τ c).turn h hφ ha hbm hbt hφ0 hφ1))
          (τ.bottom hsep) (TailSystem.bottom _ hsep') := by
  obtain ⟨m₀, hcol₀, hflat₀⟩ := D.exists_flat_collar hA
  -- a height below the margins of the tails
  obtain ⟨m₁, hm₁, hmarg⟩ : ∃ m₁ > 0, ∀ d, m₁ < (τ d).margin := by
    rcases isEmpty_or_nonempty (Fin D.graph.coupons) with hE | hN
    · exact ⟨1, one_pos, fun d => isEmptyElim d⟩
    · obtain ⟨d₀, hd₀⟩ := Finite.exists_min fun d => (τ d).margin
      exact ⟨(τ d₀).margin / 2, half_pos (τ d₀).margin_pos, fun d =>
        lt_of_lt_of_le (half_lt_self (τ d₀).margin_pos) (hd₀ d)⟩
  have htop0 : 0 < t₁ + (τ c).depth := by linarith [h.neg_depth_lt]
  -- the height of the collar in which the tail is turned
  obtain ⟨m, hm⟩ : ∃ m, m = min (min m₀ m₁) (t₁ + (τ c).depth) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min (lt_min hcol₀.pos hm₁) htop0
  have hmm₀ : m ≤ m₀ := by
    rw [hm]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hmm₁ : m ≤ m₁ := by
    rw [hm]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hmt : m ≤ t₁ + (τ c).depth := by
    rw [hm]
    exact min_le_right _ _
  -- the heights of the turn
  obtain ⟨b, hb⟩ : ∃ b, b = min m b₀ / 2 := ⟨_, rfl⟩
  have hmin : 0 < min m b₀ := lt_min hm0 hb₀
  have hbpos : 0 < b := by
    rw [hb]
    exact half_pos hmin
  have hblt : b < min m b₀ := by
    rw [hb]
    exact half_lt_self hmin
  have hbm : b < m := hblt.trans_le (min_le_left _ _)
  have hbb₀ : b < b₀ := hblt.trans_le (min_le_right _ _)
  have hab : b / 2 < b := half_lt_self hbpos
  have hoth : ∀ d, d ≠ c → τ.footRight d < τ.footLeft c ∨ τ.footRight c < τ.footLeft d := by
    intro d hd
    have : Std.Symm fun d d' : Fin D.graph.coupons =>
        τ.footRight d < τ.footLeft d' ∨ τ.footRight d' < τ.footLeft d :=
      ⟨fun _ _ hdd => hdd.symm⟩
    exact (hσ.2.imp (S := fun d d' : Fin D.graph.coupons =>
      τ.footRight d < τ.footLeft d' ∨ τ.footRight d' < τ.footLeft d)
        fun hdd => Or.inl hdd).forall (hσ.1 d) (hσ.1 c) hd
  have hturn : τ.IsTurn c t₁ K w
      (fun z => (k : ℝ) * (2 * Real.pi) * smoothStep (b / 2) b z) (b / 2) b k m :=
    { ruled := h
      contDiff := contDiff_const.mul (contDiff_smoothStep _ _)
      pos := half_pos hbpos
      eq_zero := fun z hz => by
        show (k : ℝ) * (2 * Real.pi) * smoothStep (b / 2) b z = 0
        rw [smoothStep_of_le hab hz, mul_zero]
      eq_turns := fun z hz => by
        show (k : ℝ) * (2 * Real.pi) * smoothStep (b / 2) b z = k * (2 * Real.pi)
        rw [smoothStep_of_ge hab hz, mul_one]
      centred := hA
      collar := hcol₀.mono hm0 hmm₀
      flat := fun r t ht hle => hflat₀ r t ht (hle.trans hmm₀)
      lt_margin := fun d => lt_of_le_of_lt hmm₁ (hmarg d)
      le_top := hmt
      lt := hbm
      mono := hmono
      right := fun p hp => hr p hp c
      others := hoth }
  exact ⟨_, b / 2, b, hturn.contDiff, hturn.pos, hturn.lt.trans (hturn.lt_margin c),
    hturn.lt.trans_le hturn.le_top, hturn.eq_zero, hturn.eq_turns, hturn.isSeparated_turn hsep,
    hab, hbb₀, fun p => hturn.cutsSameVal_turn hθ hab.le hann hsep (hturn.isSeparated_turn hsep)
      hr hσ p⟩

end TailSystem

end Diagram

end Value

end RibbonGraphB

end
