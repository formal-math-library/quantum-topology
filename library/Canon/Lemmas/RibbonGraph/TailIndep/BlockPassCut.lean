/-
The ribbons of a diagram cut along a system of tails in which the lower end of one tail passes
in front of the feet of another coupon.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.BlockPass
import Canon.Lemmas.RibbonGraph.Tail.LowCut
import Canon.Lemmas.RibbonGraph.Tail.CutFigure
import Canon.Lemmas.RibbonGraph.Tail.Near
import Canon.Lemmas.RibbonGraph.TangleBridge.Param
import Canon.Lemmas.RibbonGraph.TailIndep.LowDipOfDiagram
import Canon.Lemmas.RibbonGraph.EvalLaws.FootWord

/-!
# The cut ribbons of a passed system of tails

Let `τ` be a system of tails of a ribbon diagram and let `τ.pass h` be the system in which the
lower end of the tail of the coupon `c'` is passed to the left, below the height `m`, in front
of the feet of the coupon `c` (`RibbonGraphB.Diagram.TailSystem.IsPass`). The ribbons of the
diagram cut along the two systems are compared, for small splicing widths:

* they agree near every parameter at which one of them lies at the height `3 * m / 4` or above
  it (`RibbonGraphB.Diagram.TailSystem.IsPass.exists_forall_agree`);
* below the height `m` the ribbons cut along `τ` are vertical lines of the plane `x = 1 / 2`
  framed by the first coordinate direction
  (`RibbonGraphB.Diagram.TailSystem.IsPass.exists_forall_vertical`);
* below the height `m` the ribbons cut along `τ.pass h` are monotone, with a framing that is
  orthogonal to them and has a positive first coordinate
  (`RibbonGraphB.Diagram.TailSystem.IsPass.exists_forall_monotone`);
* the points of the ribbons cut along `τ.pass h` up to the height `m` are the points of the
  vertical lines over the points of the bottom of the diagram and over the feet of the other
  coupons, and the points of the cable of the passed tail
  (`RibbonGraphB.Diagram.TailSystem.IsPass.exists_forall_points`).
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

variable {τ : D.TailSystem} {c c' : Fin D.graph.coupons} {m Δ δ : ℝ}

/-! ### The cut ribbons near a parameter -/

/-- Near a parameter of the ribbon of the diagram, a cut ribbon is the ribbon of the diagram. -/
theorem cutStrand_eventuallyEq_strand (τ : D.TailSystem) (hδ : 0 < δ) (r : Fin D.graph.ribbons)
    {s : ℝ} (hu : τ.cutParam r s ∈ Icc (0 : ℝ) 1) :
    τ.cutStrand δ r =ᶠ[𝓝 s] fun s' => D.strand r (τ.cutParam r s') := by
  have hcont : ContinuousAt (τ.cutParam r) s := (τ.contDiff_cutParam r).continuous.continuousAt
  filter_upwards [hcont.eventually (Ioo_mem_nhds (show -δ < τ.cutParam r s by linarith [hu.1])
    (show τ.cutParam r s < 1 + δ by linarith [hu.2]))] with s' hs'
  exact τ.cutPath_eq_strand hδ _ hs'.1.le hs'.2.le

/-- Near a parameter of the prolongation of a ribbon beyond a base attached at a leg, the cut
ribbon is the spliced curve of the leg, run at the rate of the cut ribbon. -/
theorem cutStrand_eventuallyEq_splice (τ : D.TailSystem) (hδ : 0 < δ) (ℓ : D.graph.Leg)
    {s t : ℝ} (ht : -1 < t)
    (hu : τ.cutParam (D.graph.legEnd ℓ).1 s =
      level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t) :
    τ.cutStrand δ (D.graph.legEnd ℓ).1 =ᶠ[𝓝 s] fun s' => τ.splice δ ℓ
      (t + outward (D.graph.legEnd ℓ).2 * τ.cutScale (D.graph.legEnd ℓ).1 * (s' - s)) := by
  have hsp := fun {x : ℝ} => τ.cutPath_eq_splice hδ ℓ (t := x)
  generalize (D.graph.legEnd ℓ).1 = r at hsp hu ⊢
  generalize (D.graph.legEnd ℓ).2 = e at hsp hu ⊢
  have ho := outward_mul_self e
  have htime : ∀ s' : ℝ, outward e * (τ.cutParam r s' - level e) =
      t + outward e * τ.cutScale r * (s' - s) := by
    intro s'
    have e1 : τ.cutParam r s' = τ.cutParam r s + τ.cutScale r * (s' - s) := by
      rw [τ.cutParam_eq r false s', τ.cutParam_eq r false s]
      ring
    rw [e1, hu]
    linear_combination t * ho
  have hpar : ∀ s' : ℝ, τ.cutParam r s' =
      level e + outward e * (outward e * (τ.cutParam r s' - level e)) := by
    intro s'
    linear_combination (level e - τ.cutParam r s') * ho
  have hcont : ContinuousAt (fun s' : ℝ => t + outward e * τ.cutScale r * (s' - s)) s := by
    fun_prop
  have hmem : t + outward e * τ.cutScale r * (s - s) ∈ Ioi (-1 : ℝ) := by
    rw [sub_self, mul_zero, add_zero]
    exact ht
  filter_upwards [hcont.eventually (isOpen_Ioi.mem_nhds hmem)] with s' hs'
  rw [cutStrand, hpar s', htime s']
  exact hsp (le_of_lt hs')

/-- At a parameter of the prolongation of a ribbon beyond a base attached at a leg, the framing
of the cut ribbon is the spliced framing of the leg. -/
theorem cutFraming_eq_spliceFrame (τ : D.TailSystem) (hδ : 0 < δ) (ℓ : D.graph.Leg)
    {s t : ℝ} (ht : -1 ≤ t)
    (hu : τ.cutParam (D.graph.legEnd ℓ).1 s =
      level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t) :
    τ.cutFraming δ (D.graph.legEnd ℓ).1 s = τ.spliceFrame δ ℓ t := by
  rw [cutFraming, hu, τ.cutFramePath_eq_spliceFrame hδ ℓ ht]

/-- The velocity of the ribbon of the diagram in the parameter of the cut ribbon. -/
theorem hasDerivAt_strand_cutParam (τ : D.TailSystem) (r : Fin D.graph.ribbons) (s : ℝ) :
    HasDerivAt (fun s' => D.strand r (τ.cutParam r s'))
      (τ.cutScale r • deriv (D.strand r) (τ.cutParam r s)) s := by
  have h1 : HasDerivAt (D.strand r) (deriv (D.strand r) (τ.cutParam r s)) (τ.cutParam r s) :=
    ((D.strand_contDiff r).differentiable (by simp) _).hasDerivAt
  exact h1.scomp s (τ.hasDerivAt_cutParam r s)

/-- The velocity of a vertical line run at a constant speed. -/
theorem hasDerivAt_vertical (x y z k s : ℝ) :
    HasDerivAt (fun s' : ℝ => ((x, y, z + k * (s' - s)) : ℝ × ℝ × ℝ)) (0, 0, k) s := by
  refine (hasDerivAt_const s x).prodMk ((hasDerivAt_const s y).prodMk ?_)
  simpa using (((hasDerivAt_id s).sub_const s).const_mul k).const_add z

namespace IsPass

variable (h : τ.IsPass c c' m Δ)

include h in
/-- Below the height `m` the ribbons of the diagram are vertical lines over the centre line of
the bottom face, framed by the first coordinate direction, when the bottom is centred. -/
theorem strand_low (hA : A.IsCentred) (r : Fin D.graph.ribbons) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hlow : (D.strand r u).2.2 < m) :
    (D.strand r u).1 = 1 / 2 ∧ (deriv (D.strand r) u).1 = 0 ∧ (deriv (D.strand r) u).2.1 = 0 ∧
      (deriv (D.strand r) u).2.2 ≠ 0 ∧ D.framing r u = (1, 0, 0) := by
  obtain ⟨a, ha, e1, -, e3, e4⟩ := h.strand r hu hlow.le
  refine ⟨by rw [e1, (hA a ha).1], e3, e4, fun e5 => ?_, h.flat hA r u hu hlow.le⟩
  exact D.deriv_strand_ne_zero r hu (Prod.ext e3 (Prod.ext e4 e5))

/-- The legs of the new system have the speeds of the old one. -/
theorem pass_legSpeed : (pass h).legSpeed = τ.legSpeed :=
  funext fun ℓ => legSpeed_congr _ _ ℓ

/-- The continuations of the legs of the new system take the same times to reach the bottom
face. -/
theorem pass_lead : (pass h).lead = τ.lead := by
  funext ℓ
  rw [lead, lead, h.pass_legTime, h.pass_legSpeed]

/-- The ribbons are prolonged by the same times in the two systems. -/
theorem pass_endLead : (pass h).endLead = τ.endLead := by
  funext b
  unfold endLead
  rw [h.pass_lead]

/-- The parameters of the cut ribbons are the same in the two systems. -/
theorem pass_cutParam : (pass h).cutParam = τ.cutParam := by
  funext r s
  rw [cutParam, cutParam, h.pass_endLead]

/-- The cut ribbons are run at the same rates in the two systems. -/
theorem pass_cutScale : (pass h).cutScale = τ.cutScale := by
  funext r
  rw [cutScale, cutScale, h.pass_endLead]

/-- The continuation of a leg of another coupon is not changed. -/
theorem pass_cont_of_ne {ℓ : D.graph.Leg} (hℓ : ℓ.coupon ≠ c') : (pass h).cont ℓ = τ.cont ℓ := by
  funext t
  rw [cont, cont, h.pass_legCurve, h.pass_legSpeed, h.pass_of_ne hℓ]

/-- The framing of the continuation of a leg of another coupon is not changed. -/
theorem pass_contFrame_of_ne {ℓ : D.graph.Leg} (hℓ : ℓ.coupon ≠ c') :
    (pass h).contFrame ℓ = τ.contFrame ℓ := by
  funext t
  rw [contFrame, contFrame, h.pass_legCurve, h.pass_legSpeed, h.pass_of_ne hℓ]

/-- The chart of the tail of the coupon of a leg in the new system. -/
theorem pass_chart_leg {ℓ : D.graph.Leg} (hℓ : ℓ.coupon = c') :
    (pass h ℓ.coupon).chart = (τ ℓ.coupon).passChart m Δ := by
  subst hℓ
  exact h.pass_chart_self

/-- The continuation of a leg of the coupon `c'` in the new system. -/
theorem pass_cont_self {ℓ : D.graph.Leg} (hℓ : ℓ.coupon = c') (t : ℝ) :
    (pass h).cont ℓ t = (τ ℓ.coupon).passChart m Δ (τ.legCurve ℓ (τ.legSpeed ℓ * t)) := by
  rw [cont, h.pass_legCurve, h.pass_legSpeed, h.pass_chart_leg hℓ]

/-- The framing of the continuation of a leg of the coupon `c'` in the new system. -/
theorem pass_contFrame_self {ℓ : D.graph.Leg} (hℓ : ℓ.coupon = c') (t : ℝ) :
    (pass h).contFrame ℓ t =
      chartNormal ((τ ℓ.coupon).passChart m Δ) (τ.legCurve ℓ (τ.legSpeed ℓ * t)) := by
  rw [contFrame, h.pass_legCurve, h.pass_legSpeed, h.pass_chart_leg hℓ]

/-- The tails of the new system have the depths of the old ones. -/
theorem pass_depth (d : Fin D.graph.coupons) : (pass h d).depth = (τ d).depth :=
  (h.pass_band_eq d).2.2

/-- The charts of the new system keep the heights. -/
theorem pass_chart_height (d : Fin D.graph.coupons) (q : ℝ × ℝ) :
    ((pass h d).chart q).2.2 = ((τ d).chart q).2.2 := by
  rcases eq_or_ne d c' with rfl | hd
  · rw [h.pass_chart_self, Tail.passChart_height]
  · rw [h.pass_of_ne hd]

/-! ### Agreement above the pass -/

/-- **The cut ribbons of the two systems agree above the pass.** For every small splicing
width, near every parameter at which one of the two cut ribbons lies at the height
`3 * m / 4` or above it, the two cut ribbons are the same curve, with the same framing vector
at the parameter. -/
theorem exists_forall_agree : ∃ δ₂ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₂, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    3 * m / 4 ≤ (τ.cutStrand δ r s).2.2 ∨ 3 * m / 4 ≤ ((pass h).cutStrand δ r s).2.2 →
      τ.cutStrand δ r =ᶠ[𝓝 s] (pass h).cutStrand δ r ∧
        τ.cutFraming δ r s = (pass h).cutFraming δ r s := by
  have hm := h.pos
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ℓ : D.graph.Leg,
      τ.legSpeed ℓ * (2 * δ) < (τ ℓ.coupon).turnSize := by
    refine eventually_all.2 fun ℓ => ?_
    have hpos : 0 < (τ ℓ.coupon).turnSize / (2 * τ.legSpeed ℓ) :=
      div_pos (τ ℓ.coupon).turnSize_pos (mul_pos two_pos (τ.legSpeed_pos ℓ))
    filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
    have := (lt_div_iff₀ (mul_pos two_pos (τ.legSpeed_pos ℓ))).1 hδ.2
    linarith
  obtain ⟨δ₂, hδ₂, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨δ₂, hδ₂, fun δ hδ r s hs hhi => ?_⟩
  have hδ0 : 0 < δ := hδ.1
  have hturn : ∀ ℓ : D.graph.Leg, τ.legSpeed ℓ * (2 * δ) < (τ ℓ.coupon).turnSize := hsub hδ
  rcases τ.cutPath_cases r (τ.cutParam_mem r hs) with hu | ⟨ℓ, rfl, t, ht, hut⟩
  · -- on the ribbon of the diagram
    have hu' : (pass h).cutParam r s ∈ Icc (0 : ℝ) 1 := by rwa [h.pass_cutParam]
    have e1 := τ.cutStrand_eventuallyEq_strand hδ0 r hu
    have e2 := (pass h).cutStrand_eventuallyEq_strand hδ0 r hu'
    rw [h.pass_cutParam] at e2
    refine ⟨e1.trans e2.symm, ?_⟩
    rw [cutFraming, cutFraming, h.pass_cutParam,
      τ.cutFramePath_eq_framing hδ0 r (by linarith [hu.1]) (by linarith [hu.2]),
      (pass h).cutFramePath_eq_framing hδ0 r (by linarith [hu.1]) (by linarith [hu.2])]
  · -- on the spliced curve of a leg
    have hut' : (pass h).cutParam (D.graph.legEnd ℓ).1 s =
        level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t := by
      rw [h.pass_cutParam]
      exact hut
    have e1 := τ.cutStrand_eventuallyEq_splice hδ0 ℓ (by linarith [ht.1]) hut
    have e2 := (pass h).cutStrand_eventuallyEq_splice hδ0 ℓ (by linarith [ht.1]) hut'
    rw [h.pass_cutScale] at e2
    have f1 := τ.cutFraming_eq_spliceFrame hδ0 ℓ (by linarith [ht.1]) hut
    have f2 := (pass h).cutFraming_eq_spliceFrame hδ0 ℓ (by linarith [ht.1]) hut'
    rw [f1, f2]
    have hcont : ContinuousAt (fun s' : ℝ => t + outward (D.graph.legEnd ℓ).2 *
        τ.cutScale (D.graph.legEnd ℓ).1 * (s' - s)) s := by
      fun_prop
    have hat : t + outward (D.graph.legEnd ℓ).2 * τ.cutScale (D.graph.legEnd ℓ).1 * (s - s) =
        t := by ring
    -- it is enough to compare the spliced curves near the time `t`
    suffices key : (∀ᶠ x in 𝓝 t, τ.splice δ ℓ x = (pass h).splice δ ℓ x) ∧
        τ.spliceFrame δ ℓ t = (pass h).spliceFrame δ ℓ t by
      refine ⟨?_, key.2⟩
      have hk : ∀ᶠ s' in 𝓝 s, τ.splice δ ℓ (t + outward (D.graph.legEnd ℓ).2 *
          τ.cutScale (D.graph.legEnd ℓ).1 * (s' - s)) = (pass h).splice δ ℓ
            (t + outward (D.graph.legEnd ℓ).2 * τ.cutScale (D.graph.legEnd ℓ).1 * (s' - s)) := by
        have := key.1
        rw [← hat] at this
        exact hcont.eventually this
      filter_upwards [e1, e2, hk] with s' h1 h2 h3
      rw [h1, h2, h3]
    rcases lt_or_ge (τ.legSpeed ℓ * t) (τ ℓ.coupon).turnSize with hlt | hge
    · -- the straight start of the continuation
      refine ⟨?_, τ.spliceFrame_congr (pass h) hδ0 ℓ hlt⟩
      have hopen : IsOpen {x : ℝ | τ.legSpeed ℓ * x < (τ ℓ.coupon).turnSize} :=
        isOpen_lt (continuous_const.mul continuous_id) continuous_const
      filter_upwards [hopen.mem_nhds hlt] with x hx
      exact τ.splice_congr (pass h) hδ0 ℓ hx
    · -- on the continuation of the leg
      have ht2 : 2 * δ < t := by
        have := lt_of_lt_of_le (hturn ℓ) hge
        exact lt_of_mul_lt_mul_left this (τ.legSpeed_pos ℓ).le
      rw [τ.spliceFrame_of_ge hδ0 ℓ ht2.le, (pass h).spliceFrame_of_ge hδ0 ℓ ht2.le]
      have hsplice : ∀ᶠ x in 𝓝 t, τ.splice δ ℓ x = τ.cont ℓ x ∧
          (pass h).splice δ ℓ x = (pass h).cont ℓ x := by
        filter_upwards [Ioi_mem_nhds ht2] with x hx
        exact ⟨τ.splice_of_ge hδ0 ℓ (le_of_lt hx), (pass h).splice_of_ge hδ0 ℓ (le_of_lt hx)⟩
      rcases eq_or_ne ℓ.coupon c' with hℓ | hℓ
      · -- a leg of the passed tail: the point is above the pass
        have hhigh : 3 * m / 4 ≤ (τ.legCurve ℓ (τ.legSpeed ℓ * t)).2 + (τ ℓ.coupon).depth := by
          by_contra hlow
          have hlow' := not_le.1 hlow
          have hmarg : (τ.legCurve ℓ (τ.legSpeed ℓ * t)).2 + (τ ℓ.coupon).depth <
              (τ ℓ.coupon).margin := by
            linarith [h.lt_margin ℓ.coupon]
          have hheight : (τ.cont ℓ t).2.2 < 3 * m / 4 := by
            rw [cont, (τ ℓ.coupon).chart_height_of_lt hmarg]
            exact hlow'
          have hheight' : ((pass h).cont ℓ t).2.2 < 3 * m / 4 := by
            rw [h.pass_cont_self hℓ, Tail.passChart_height]
            exact hheight
          have g1 : τ.cutStrand δ (D.graph.legEnd ℓ).1 s = τ.cont ℓ t := by
            rw [cutStrand, hut, τ.cutPath_eq_splice hδ0 ℓ (by linarith [ht.1]),
              τ.splice_of_ge hδ0 ℓ ht2.le]
          have g2 : (pass h).cutStrand δ (D.graph.legEnd ℓ).1 s = (pass h).cont ℓ t := by
            rw [cutStrand, hut', (pass h).cutPath_eq_splice hδ0 ℓ (by linarith [ht.1]),
              (pass h).splice_of_ge hδ0 ℓ ht2.le]
          rw [g1, g2] at hhi
          rcases hhi with hhi | hhi <;> linarith
        have hgt : 2 * m / 3 < (τ.legCurve ℓ (τ.legSpeed ℓ * t)).2 + (τ ℓ.coupon).depth := by
          linarith
        constructor
        · have hc : ContinuousAt (fun x : ℝ => (τ.legCurve ℓ (τ.legSpeed ℓ * x)).2 +
              (τ ℓ.coupon).depth) t :=
            ((continuous_snd.comp ((τ.contDiff_legCurve ℓ).continuous.comp
              (continuous_const.mul continuous_id))).add continuous_const).continuousAt
          filter_upwards [hsplice, hc.eventually (lt_mem_nhds hgt)] with x hx hx'
          rw [hx.1, hx.2, h.pass_cont_self hℓ, (τ ℓ.coupon).passChart_of_ge hm (le_of_lt hx'),
            cont]
        · rw [h.pass_contFrame_self hℓ, contFrame, chartNormal, chartNormal,
            ((τ ℓ.coupon).passChart_eventuallyEq hm hgt).fderiv_eq]
      · -- a leg of another coupon
        constructor
        · filter_upwards [hsplice] with x hx
          rw [hx.1, hx.2, h.pass_cont_of_ne hℓ]
        · rw [h.pass_contFrame_of_ne hℓ]

/-! ### The cut ribbons below the pass -/

include h in
/-- The points of the bands that are not low in the charts are not low in the cube. -/
theorem le_chart_height (hmono : ∀ d, (τ d).IsMonotone) (d : Fin D.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ (τ d).band) (hle : m ≤ q.2 + (τ d).depth) : m ≤ ((τ d).chart q).2.2 :=
  (τ d).le_chart_height (hmono d) h.pos.le (h.lt_margin d) hq hle

include h in
/-- **Below the pass the ribbons cut along the old system are vertical.** For every small
splicing width, a point of a cut ribbon below the height `m` lies in the plane `x = 1 / 2`, the
cut ribbon is vertical there, and its framing vector is the first coordinate direction. -/
theorem exists_forall_vertical (hmono : ∀ d, (τ d).IsMonotone) (hA : A.IsCentred) :
    ∃ δ₂ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₂, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (τ.cutStrand δ r s).2.2 < m →
      (τ.cutStrand δ r s).1 = 1 / 2 ∧ (deriv (τ.cutStrand δ r) s).1 = 0 ∧
        (deriv (τ.cutStrand δ r) s).2.1 = 0 ∧ τ.cutFraming δ r s = (1, 0, 0) := by
  obtain ⟨δ₂, hδ₂, H⟩ := τ.exists_forall_low (m₁ := m) (fun d q hq => h.plaque d hq)
    (fun d q hq hle => h.le_chart_height hmono d hq hle)
  refine ⟨δ₂, hδ₂, fun δ hδ r s hs hlow => ?_⟩
  rcases H δ hδ r s hs hlow with ⟨hu, e1, f1⟩ | ⟨ℓ, -, z, k, hz0, hzm, hk, e1, f1⟩
  · rw [e1.self_of_nhds] at hlow
    obtain ⟨g1, g2, g3, -, g5⟩ := h.strand_low hA r hu hlow
    rw [e1.deriv_eq, (τ.hasDerivAt_strand_cutParam r s).deriv, e1.self_of_nhds, f1]
    refine ⟨g1, ?_, ?_, g5⟩
    · show τ.cutScale r * (deriv (D.strand r) (τ.cutParam r s)).1 = 0
      rw [g2, mul_zero]
    · show τ.cutScale r * (deriv (D.strand r) (τ.cutParam r s)).2.1 = 0
      rw [g3, mul_zero]
  · have hmarg := h.lt_margin ℓ.coupon
    have hcont : ContinuousAt (fun s' : ℝ => z + k * (s' - s)) s := by fun_prop
    have hat : z + k * (s - s) < (τ ℓ.coupon).margin := by
      rw [sub_self, mul_zero, add_zero]
      linarith
    have e2 : τ.cutStrand δ r =ᶠ[𝓝 s] fun s' : ℝ =>
        (((1 / 2 : ℝ), (τ ℓ.coupon).shift + τ.legColumn ℓ, z + k * (s' - s)) : ℝ × ℝ × ℝ) := by
      filter_upwards [e1, hcont.eventually (gt_mem_nhds hat)] with s' h1 h2
      rw [h1, (τ ℓ.coupon).chart_foot _ (by simp only; linarith)]
      simp
    have hd := hasDerivAt_vertical (1 / 2) ((τ ℓ.coupon).shift + τ.legColumn ℓ) z k s
    rw [e2.deriv_eq, hd.deriv, e2.self_of_nhds, f1]
    exact ⟨rfl, rfl, rfl, (τ ℓ.coupon).chartNormal_foot (by simp only; linarith)⟩

/-- The bands of the new system: the points that are not low in the charts are not low in the
cube. -/
theorem pass_le_chart_height (hmono : ∀ d, (τ d).IsMonotone) (d : Fin D.graph.coupons)
    {q : ℝ × ℝ} (hq : q ∈ (pass h d).band) (hle : m ≤ q.2 + (pass h d).depth) :
    m ≤ ((pass h d).chart q).2.2 := by
  rw [h.pass_band] at hq
  rw [h.pass_depth] at hle
  rw [h.pass_chart_height]
  exact h.le_chart_height hmono d hq hle

/-- The chart of the tail of another coupon in the new system. -/
theorem pass_chart_of_ne {d : Fin D.graph.coupons} (hd : d ≠ c') :
    (pass h d).chart = (τ d).chart := by
  rw [h.pass_of_ne hd]

/-- The velocity of the passing cable at a constant vertical speed. -/
theorem hasDerivAt_passCable (x y z k s : ℝ) :
    HasDerivAt (fun s' : ℝ => ((x + passBump m (z + k * (s' - s)),
        y - Δ * slideWeight m (z + k * (s' - s)), z + k * (s' - s)) : ℝ × ℝ × ℝ))
      (deriv (passBump m) z * k, -(Δ * (deriv (slideWeight m) z * k)), k) s := by
  have hz : HasDerivAt (fun s' : ℝ => z + k * (s' - s)) k s := by
    simpa using (((hasDerivAt_id s).sub_const s).const_mul k).const_add z
  have hzs : z + k * (s - s) = z := by ring
  have hb : HasDerivAt (passBump m) (deriv (passBump m) z) (z + k * (s - s)) := by
    rw [hzs]
    exact ((contDiff_passBump m).differentiable (by simp) z).hasDerivAt
  have hw : HasDerivAt (slideWeight m) (deriv (slideWeight m) z) (z + k * (s - s)) := by
    rw [hzs]
    exact ((contDiff_slideWeight m).differentiable (by simp) z).hasDerivAt
  have hw' : HasDerivAt (fun s' : ℝ => slideWeight m (z + k * (s' - s)))
      (deriv (slideWeight m) z * k) s :=
    HasDerivAt.comp (h₂ := slideWeight m) (h := fun s' : ℝ => z + k * (s' - s)) s hw hz
  have hb' : HasDerivAt (fun s' : ℝ => passBump m (z + k * (s' - s)))
      (deriv (passBump m) z * k) s :=
    HasDerivAt.comp (h₂ := passBump m) (h := fun s' : ℝ => z + k * (s' - s)) s hb hz
  have hy : HasDerivAt (fun s' : ℝ => y - Δ * slideWeight m (z + k * (s' - s)))
      (-(Δ * (deriv (slideWeight m) z * k))) s :=
    (hw'.const_mul Δ).const_sub y
  exact (hb'.const_add x).prodMk (hy.prodMk hz)

/-- **Below the pass the ribbons cut along the new system are monotone.** For every small
splicing width, at a point of a cut ribbon below the height `m` the cut ribbon is not
horizontal, its framing vector has a positive first coordinate, and the framing vector is
orthogonal to the velocity. -/
theorem exists_forall_monotone (hmono : ∀ d, (τ d).IsMonotone) (hA : A.IsCentred) :
    ∃ δ₂ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₂, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      ((pass h).cutStrand δ r s).2.2 < m →
        (deriv ((pass h).cutStrand δ r) s).2.2 ≠ 0 ∧ 0 < ((pass h).cutFraming δ r s).1 ∧
          ((pass h).cutFraming δ r s).1 * (deriv ((pass h).cutStrand δ r) s).1 +
            ((pass h).cutFraming δ r s).2.1 * (deriv ((pass h).cutStrand δ r) s).2.1 +
            ((pass h).cutFraming δ r s).2.2 * (deriv ((pass h).cutStrand δ r) s).2.2 = 0 := by
  obtain ⟨δ₂, hδ₂, H⟩ := (pass h).exists_forall_low (m₁ := m) (fun d q hq => h.plaque d hq)
    (fun d q hq hle => h.pass_le_chart_height hmono d hq hle)
  refine ⟨δ₂, hδ₂, fun δ hδ r s hs hlow => ?_⟩
  rcases H δ hδ r s hs hlow with ⟨hu, e1, f1⟩ | ⟨ℓ, -, z, k, hz0, hzm, hk, e1, f1⟩
  · rw [e1.self_of_nhds] at hlow
    obtain ⟨-, g2, g3, g4, g5⟩ := h.strand_low hA r hu hlow
    rw [e1.deriv_eq, ((pass h).hasDerivAt_strand_cutParam r s).deriv, f1, g5]
    have hK := (pass h).cutScale_pos r
    refine ⟨?_, by norm_num, ?_⟩
    · show (pass h).cutScale r * (deriv (D.strand r) ((pass h).cutParam r s)).2.2 ≠ 0
      exact mul_ne_zero hK.ne' g4
    · show (1 : ℝ) * ((pass h).cutScale r * (deriv (D.strand r) ((pass h).cutParam r s)).1) +
        0 * _ + 0 * _ = 0
      rw [g2]
      ring
  · have hmarg := h.lt_margin ℓ.coupon
    have hcont : ContinuousAt (fun s' : ℝ => z + k * (s' - s)) s := by fun_prop
    have hat : z + k * (s - s) < (τ ℓ.coupon).margin := by
      rw [sub_self, mul_zero, add_zero]
      linarith
    rw [h.pass_legColumn, h.pass_depth] at e1 f1
    rcases eq_or_ne ℓ.coupon c' with hℓ | hℓ
    · -- a strand of the passing cable
      rw [h.pass_chart_leg hℓ] at e1 f1
      have e2 : (pass h).cutStrand δ r =ᶠ[𝓝 s] fun s' : ℝ =>
          (((1 / 2 : ℝ) + passBump m (z + k * (s' - s)),
            (τ ℓ.coupon).shift + τ.legColumn ℓ - Δ * slideWeight m (z + k * (s' - s)),
            z + k * (s' - s)) : ℝ × ℝ × ℝ) := by
        filter_upwards [e1, hcont.eventually (gt_mem_nhds hat)] with s' h1 h2
        rw [h1, (τ ℓ.coupon).passChart_of_lt (by simp only; linarith)]
        simp
      have hd := hasDerivAt_passCable (m := m) (Δ := Δ) (1 / 2)
        ((τ ℓ.coupon).shift + τ.legColumn ℓ) z k s
      have hq : ((τ.legColumn ℓ, z - (τ ℓ.coupon).depth) : ℝ × ℝ).2 + (τ ℓ.coupon).depth <
          (τ ℓ.coupon).margin := by
        simp only
        linarith
      have hn : chartNormal ((τ ℓ.coupon).passChart m Δ) (τ.legColumn ℓ, z - (τ ℓ.coupon).depth) =
          (1, 0, -deriv (passBump m) z) := by
        rw [chartNormal, (τ ℓ.coupon).fderiv_passChart_of_lt hq,
          (τ ℓ.coupon).fderiv_passChart_of_lt hq]
        simp [cross3]
      rw [e2.deriv_eq, hd.deriv, f1, hn]
      refine ⟨hk, by norm_num, ?_⟩
      simp only
      ring
    · -- a strand of another coupon
      rw [h.pass_chart_of_ne hℓ] at e1 f1
      have e2 : (pass h).cutStrand δ r =ᶠ[𝓝 s] fun s' : ℝ =>
          (((1 / 2 : ℝ), (τ ℓ.coupon).shift + τ.legColumn ℓ, z + k * (s' - s)) : ℝ × ℝ × ℝ) := by
        filter_upwards [e1, hcont.eventually (gt_mem_nhds hat)] with s' h1 h2
        rw [h1, (τ ℓ.coupon).chart_foot _ (by simp only; linarith)]
        simp
      have hd := hasDerivAt_vertical (1 / 2) ((τ ℓ.coupon).shift + τ.legColumn ℓ) z k s
      rw [e2.deriv_eq, hd.deriv, f1, (τ ℓ.coupon).chartNormal_foot (by simp only; linarith)]
      refine ⟨hk, by norm_num, ?_⟩
      simp

/-! ### The points of the cut ribbons below the pass -/

/-- **The points of the ribbons cut along the new system, below the pass.** For every small
splicing width, the points of the cut ribbons below the height `m` are the points of the
vertical lines over the points of the bottom of the diagram and over the feet of the coupons
other than `c'`, and the points of the cable of the passed tail: the vertical lines over the
feet of `c'`, moved to the left by `Δ * slideWeight m z` and towards the first coordinate
direction by `passBump m z` at the height `z`. -/
theorem exists_forall_points (hmono : ∀ d, (τ d).IsMonotone) (hA : A.IsCentred) :
    ∃ δ₂ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₂, ∀ P : ℝ × ℝ × ℝ, P.2.2 < m →
      ((∃ r, ∃ s ∈ Icc (0 : ℝ) 1, (pass h).cutStrand δ r s = P) ↔
        0 ≤ P.2.2 ∧ ((∃ a ∈ A.pts, P.1 = 1 / 2 ∧ P.2.1 = a.1.2) ∨
          (∃ ℓ : D.graph.Leg, ℓ.coupon ≠ c' ∧ P.1 = 1 / 2 ∧ P.2.1 = (τ.foot ℓ).1.2) ∨
          ∃ ℓ : D.graph.Leg, ℓ.coupon = c' ∧ P.1 = 1 / 2 + passBump m P.2.2 ∧
            P.2.1 = (τ.foot ℓ).1.2 - Δ * slideWeight m P.2.2)) := by
  obtain ⟨δ₁, hδ₁, H⟩ := (pass h).exists_forall_low (m₁ := m) (fun d q hq => h.plaque d hq)
    (fun d q hq hle => h.pass_le_chart_height hmono d hq hle)
  obtain ⟨δ₁', hδ₁', H'⟩ := (pass h).exists_forall_column (m₁ := m) (fun d => by
    rw [h.pass_depth]
    exact ((h.lt_margin d).trans (τ d).margin_lt).le)
  have hδ₁0 : (0 : ℝ) < δ₁ := hδ₁
  have hδ₁0' : (0 : ℝ) < δ₁' := hδ₁'
  refine ⟨min δ₁ δ₁', lt_min hδ₁0 hδ₁0', fun δ hδ P hP => ?_⟩
  have hδa : δ ∈ Ioo (0 : ℝ) δ₁ := ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩
  have hδb : δ ∈ Ioo (0 : ℝ) δ₁' := ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_right _ _)⟩
  have hδ0 : 0 < δ := hδ.1
  constructor
  · rintro ⟨r, s, hs, rfl⟩
    rcases H δ hδa r s hs hP with ⟨hu, e1, -⟩ | ⟨ℓ, -, z, k, hz0, hzm, -, e1, -⟩
    · have e := e1.self_of_nhds
      rw [e] at hP ⊢
      obtain ⟨a, ha, g1, g2, -, -⟩ := h.strand r hu hP.le
      exact ⟨(D.strand_height_mem r hu).1, Or.inl ⟨a, ha, by rw [g1, (hA a ha).1], g2⟩⟩
    · have hmarg := h.lt_margin ℓ.coupon
      have e : (pass h).cutStrand δ r s = (pass h ℓ.coupon).chart
          ((pass h).legColumn ℓ, z + k * (s - s) - (pass h ℓ.coupon).depth) := e1.self_of_nhds
      rw [sub_self, mul_zero, add_zero, h.pass_legColumn, h.pass_depth] at e
      have hq : ((τ.legColumn ℓ, z - (τ ℓ.coupon).depth) : ℝ × ℝ).2 + (τ ℓ.coupon).depth <
          (τ ℓ.coupon).margin := by
        simp only
        linarith
      rcases eq_or_ne ℓ.coupon c' with hℓ | hℓ
      · rw [h.pass_chart_leg hℓ, (τ ℓ.coupon).passChart_of_lt hq] at e
        rw [e]
        simp only [sub_add_cancel]
        exact ⟨hz0, Or.inr (Or.inr ⟨ℓ, hℓ, trivial, rfl⟩)⟩
      · rw [h.pass_chart_of_ne hℓ, (τ ℓ.coupon).chart_foot _ (by simp only; linarith)] at e
        rw [e]
        simp only [sub_add_cancel]
        exact ⟨hz0, Or.inr (Or.inl ⟨ℓ, hℓ, trivial, rfl⟩)⟩
  · rintro ⟨hP0, ⟨a, ha, g1, g2⟩ | ⟨ℓ, hℓ, g1, g2⟩ | ⟨ℓ, hℓ, g1, g2⟩⟩
    · -- a point of a vertical ribbon of the collar of the diagram
      have hz : (((a.1.1, a.1.2, P.2.2), (0, 0, outward a.2.2.2), (a.2.1.1, a.2.1.2, 0),
          a.2.2.1) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ D.figure.1 := by
        refine (h.collar.mem_figure_iff_of_le (show P.2.2 ≤ m from hP.le)).2 ⟨hP0, ?_⟩
        exact ⟨a, ha, 1, one_pos, 1, one_pos, rfl, rfl, rfl, rfl, (one_mul _).symm,
          (one_mul _).symm, (one_mul _).symm, rfl⟩
      obtain ⟨r, u, hu, x, -, y, -, w, hzeq⟩ := hz
      have hstr : D.strand r u = P := by
        have := congrArg Prod.fst hzeq
        simp only at this
        rw [← this]
        exact Prod.ext (by rw [g1, (hA a ha).1]) (Prod.ext g2.symm rfl)
      obtain ⟨s, hs, hsu⟩ := (pass h).exists_cutParam_eq r (u := u)
        ⟨by linarith [hu.1, (pass h).endLead_nonneg (r, false)],
          by linarith [hu.2, (pass h).endLead_nonneg (r, true)]⟩
      refine ⟨r, s, hs, ?_⟩
      rw [cutStrand, hsu, (pass h).cutPath_eq_strand hδ0 r (by linarith [hu.1])
        (by linarith [hu.2]), hstr]
    · -- a point of the vertical line over a foot of another coupon
      obtain ⟨s, hs, e⟩ := H' δ hδb ℓ P.2.2 ⟨hP0, hP.le⟩
      refine ⟨(D.graph.legEnd ℓ).1, s, hs, ?_⟩
      have hmarg := h.lt_margin ℓ.coupon
      rw [e, h.pass_legColumn, h.pass_depth, h.pass_chart_of_ne hℓ,
        (τ ℓ.coupon).chart_foot _ (by simp only; linarith)]
      simp only [sub_add_cancel]
      exact Prod.ext g1.symm (Prod.ext g2.symm rfl)
    · -- a point of the cable of the passed tail
      obtain ⟨s, hs, e⟩ := H' δ hδb ℓ P.2.2 ⟨hP0, hP.le⟩
      refine ⟨(D.graph.legEnd ℓ).1, s, hs, ?_⟩
      have hmarg := h.lt_margin ℓ.coupon
      rw [e, h.pass_legColumn, h.pass_depth, h.pass_chart_leg hℓ,
        (τ ℓ.coupon).passChart_of_lt (by simp only; linarith)]
      simp only [sub_add_cancel]
      exact Prod.ext g1.symm (Prod.ext g2.symm rfl)

end IsPass

end TailSystem

end Diagram

end RibbonGraphB

end
