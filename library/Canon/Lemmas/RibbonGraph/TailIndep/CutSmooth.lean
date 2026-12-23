/-
The ribbons of a diagram cut along its tails depend smoothly on the tails.
-/
import Canon.Lemmas.RibbonGraph.Tail.Near

/-!
# Smooth families of tail systems

The ribbons of a ribbon diagram cut along a system of tails are given by one formula in the
charts of the tails, the columns, widths and depths of the bands, and the splicing width. If
these depend smoothly on a parameter, so do the cut ribbons and their framings, jointly with the
parameter of the ribbon.

* `RibbonGraphB.Diagram.TailSystem.cutStrand_congr`: the cut ribbons depend only on the charts,
  columns, widths and depths of the tails.
* `RibbonGraphB.Diagram.TailSystem.IsSmoothOn`: a family of tail systems of one diagram whose
  charts, columns, widths and depths are smooth on a set of parameters.
* `RibbonGraphB.Diagram.TailSystem.IsSmoothOn.contDiffOn_cutStrand`, `contDiffOn_cutFraming`:
  the cut ribbons and their framings are jointly smooth.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

/-! ### The cut depends only on the charts, columns, widths and depths -/

section Congr

variable {τ τ' : D.TailSystem}

/-- Two systems of tails with the same charts, columns, widths and depths of the bands have the
same continuations of the legs, with the same framings, which take the same times. -/
theorem cont_eq_of_chart_eq (h : ∀ c, (τ c).chart = (τ' c).chart ∧ (τ c).column = (τ' c).column ∧
    (τ c).halfWidth = (τ' c).halfWidth ∧ (τ c).depth = (τ' c).depth) :
    τ.cont = τ'.cont ∧ τ.contFrame = τ'.contFrame ∧ τ.lead = τ'.lead := by
  have hcol : τ.legColumn = τ'.legColumn := by
    funext ℓ
    unfold legColumn Tail.cableColumn
    rw [(h ℓ.coupon).2.1, (h ℓ.coupon).2.2.1]
    rfl
  have hcurve : τ.legCurve = τ'.legCurve := by
    funext ℓ s
    unfold legCurve
    rw [hcol]
    rfl
  have htime : τ.legTime = τ'.legTime := by
    funext ℓ
    unfold legTime
    rw [(h ℓ.coupon).2.2.2]
    rfl
  have hspeed : τ.legSpeed = τ'.legSpeed := funext (legSpeed_congr τ τ')
  refine ⟨?_, ?_, ?_⟩
  · funext ℓ t
    unfold cont
    rw [hcurve, hspeed, (h ℓ.coupon).1]
  · funext ℓ t
    unfold contFrame
    rw [hcurve, hspeed, (h ℓ.coupon).1]
  · funext ℓ
    unfold lead
    rw [htime, hspeed]

/-- Two systems of tails with the same charts, columns, widths and depths of the bands give the
same cut ribbons, with the same framings. -/
theorem cutStrand_congr (h : ∀ c, (τ c).chart = (τ' c).chart ∧ (τ c).column = (τ' c).column ∧
    (τ c).halfWidth = (τ' c).halfWidth ∧ (τ c).depth = (τ' c).depth) (δ : ℝ) :
    τ.cutStrand δ = τ'.cutStrand δ ∧ τ.cutFraming δ = τ'.cutFraming δ := by
  obtain ⟨hcont, hframe, hlead⟩ := cont_eq_of_chart_eq h
  have hendLead : τ.endLead = τ'.endLead := by
    funext b
    unfold endLead
    rw [hlead]
  have hendCont : τ.endCont = τ'.endCont := by
    funext b
    unfold endCont
    rw [hcont]
  have hendFrame : τ.endFrame = τ'.endFrame := by
    funext b
    unfold endFrame
    rw [hframe]
  have hparam : τ.cutParam = τ'.cutParam := by
    funext r s
    unfold cutParam
    rw [hendLead]
  constructor
  · funext r s
    unfold cutStrand cutPath
    rw [hparam, hendCont]
    rfl
  · funext r s
    unfold cutFraming cutFramePath
    rw [hparam, hendFrame]
    rfl

end Congr

/-! ### Smooth families -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family of tail systems of one diagram is smooth on a set of parameters: the charts of the
tails are jointly smooth in the parameter and the point of the plane, and the columns, widths
and depths of the bands are smooth in the parameter. -/
structure IsSmoothOn (τ : E → D.TailSystem) (U : Set E) : Prop where
  chart : ∀ c, ContDiffOn ℝ ∞ (fun p : E × (ℝ × ℝ) => (τ p.1 c).chart p.2) (U ×ˢ univ)
  column : ∀ c, ContDiffOn ℝ ∞ (fun x => (τ x c).column) U
  halfWidth : ∀ c, ContDiffOn ℝ ∞ (fun x => (τ x c).halfWidth) U
  depth : ∀ c, ContDiffOn ℝ ∞ (fun x => (τ x c).depth) U

namespace IsSmoothOn

variable {τ : E → D.TailSystem} {U : Set E}

/-- The column of a leg is smooth in the parameter. -/
theorem contDiffOn_legColumn (h : IsSmoothOn τ U) (ℓ : D.graph.Leg) :
    ContDiffOn ℝ ∞ (fun x => (τ x).legColumn ℓ) U := by
  have e : ∀ x, (τ x).legColumn ℓ = (τ x ℓ.coupon).column + (τ x ℓ.coupon).halfWidth *
      ((2 * ((τ 0).legIndex ℓ : ℝ) + 1 - (τ 0 ℓ.coupon).numLegs) / (τ 0 ℓ.coupon).numLegs) :=
    fun x => rfl
  simp only [e]
  exact (h.column ℓ.coupon).add ((h.halfWidth ℓ.coupon).mul contDiffOn_const)

/-- The continuation of a leg in the chart is jointly smooth in the parameter and the time. -/
theorem contDiffOn_legCurve (h : IsSmoothOn τ U) (ℓ : D.graph.Leg) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ => (τ p.1).legCurve ℓ p.2) (U ×ˢ univ) := by
  have hcol : ContDiffOn ℝ ∞ (fun p : E × ℝ => (τ p.1).legColumn ℓ) (U ×ˢ univ) :=
    (h.contDiffOn_legColumn ℓ).comp contDiff_fst.contDiffOn fun p hp => hp.1
  have hpair : ContDiffOn ℝ ∞ (fun p : E × ℝ => ((τ p.1).legColumn ℓ, p.2)) (U ×ˢ univ) :=
    hcol.prodMk contDiff_snd.contDiffOn
  unfold legCurve
  by_cases htop : ℓ.top = true
  · simp only [htop, if_true]
    exact (contDiff_shiftCurve (E := ℝ × ℝ) (x := fun _ => D.legX ℓ) contDiff_const
      contDiff_fst contDiff_snd).comp_contDiffOn hpair
  · simp only [htop]
    have e : ∀ x, (τ x ℓ.coupon).turnSize = (τ 0 ℓ.coupon).turnSize := fun x => rfl
    have e' : ∀ x, (τ x).turnHeight ℓ = (τ 0).turnHeight ℓ := fun x => rfl
    simp only [e, e']
    exact (contDiff_turnCurve (E := ℝ × ℝ) ((τ 0 ℓ.coupon).turnSize) ((τ 0).turnHeight ℓ)
      (x := fun _ => D.legX ℓ) contDiff_const contDiff_fst contDiff_snd).comp_contDiffOn hpair

/-- The continuation of a leg in space is jointly smooth in the parameter and the time. -/
theorem contDiffOn_cont (h : IsSmoothOn τ U) (ℓ : D.graph.Leg) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ => (τ p.1).cont ℓ p.2) (U ×ˢ univ) := by
  have hv : ∀ x, (τ x).legSpeed ℓ = (τ 0).legSpeed ℓ := fun x => legSpeed_congr _ _ ℓ
  unfold cont
  simp only [hv]
  have h1 : ContDiffOn ℝ ∞ (fun p : E × ℝ => (p.1, (τ 0).legSpeed ℓ * p.2)) (U ×ˢ univ) :=
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
  have h2 : ContDiffOn ℝ ∞
      (fun p : E × ℝ => (p.1, (τ p.1).legCurve ℓ ((τ 0).legSpeed ℓ * p.2))) (U ×ˢ univ) :=
    contDiff_fst.contDiffOn.prodMk
      ((h.contDiffOn_legCurve ℓ).comp h1 fun p hp => ⟨hp.1, mem_univ _⟩)
  exact (h.chart ℓ.coupon).comp h2 fun p hp => ⟨hp.1, mem_univ _⟩

/-- The normal vectors of the charts are jointly smooth in the parameter and the point of the
plane. -/
theorem contDiffOn_chartNormal (h : IsSmoothOn τ U) (hU : IsOpen U) (c : Fin D.graph.coupons) :
    ContDiffOn ℝ ∞ (fun p : E × (ℝ × ℝ) => chartNormal (τ p.1 c).chart p.2) (U ×ˢ univ) := by
  have ho : IsOpen (U ×ˢ (univ : Set (ℝ × ℝ))) := hU.prod isOpen_univ
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ fun p : E × (ℝ × ℝ) => (τ p.1 c).chart p.2) (U ×ˢ univ) :=
    (h.chart c).fderiv_of_isOpen ho (by simp)
  have key : ∀ w : ℝ × ℝ, ContDiffOn ℝ ∞
      (fun p : E × (ℝ × ℝ) => fderiv ℝ (τ p.1 c).chart p.2 w) (U ×ˢ univ) := by
    intro w
    have h1 : ContDiffOn ℝ ∞ (fun p : E × (ℝ × ℝ) =>
        fderiv ℝ (fun p : E × (ℝ × ℝ) => (τ p.1 c).chart p.2) p ((0 : E), w)) (U ×ˢ univ) :=
      hd.clm_apply contDiffOn_const
    refine h1.congr fun p hp => ?_
    have hdiff : DifferentiableAt ℝ (fun p : E × (ℝ × ℝ) => (τ p.1 c).chart p.2) (p.1, p.2) :=
      ((h.chart c).contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
    have hcomp := hdiff.hasFDerivAt.comp p.2
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
    have e := hcomp.fderiv
    have e' : ((fun p : E × (ℝ × ℝ) => (τ p.1 c).chart p.2) ∘ fun q : ℝ × ℝ => (p.1, q)) =
        (τ p.1 c).chart := rfl
    rw [e'] at e
    rw [e]
    rfl
  have hpair : ContDiffOn ℝ ∞ (fun p : E × (ℝ × ℝ) =>
      (fderiv ℝ (τ p.1 c).chart p.2 (1, 0), fderiv ℝ (τ p.1 c).chart p.2 (0, 1))) (U ×ˢ univ) :=
    (key (1, 0)).prodMk (key (0, 1))
  exact (ContDiff.cross3 contDiff_fst contDiff_snd).comp_contDiffOn hpair

/-- The framing along the continuation of a leg is jointly smooth in the parameter and the
time. -/
theorem contDiffOn_contFrame (h : IsSmoothOn τ U) (hU : IsOpen U) (ℓ : D.graph.Leg) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ => (τ p.1).contFrame ℓ p.2) (U ×ˢ univ) := by
  have hv : ∀ x, (τ x).legSpeed ℓ = (τ 0).legSpeed ℓ := fun x => legSpeed_congr _ _ ℓ
  unfold contFrame
  simp only [hv]
  have h1 : ContDiffOn ℝ ∞ (fun p : E × ℝ => (p.1, (τ 0).legSpeed ℓ * p.2)) (U ×ˢ univ) :=
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
  have h2 : ContDiffOn ℝ ∞
      (fun p : E × ℝ => (p.1, (τ p.1).legCurve ℓ ((τ 0).legSpeed ℓ * p.2))) (U ×ˢ univ) :=
    contDiff_fst.contDiffOn.prodMk
      ((h.contDiffOn_legCurve ℓ).comp h1 fun p hp => ⟨hp.1, mem_univ _⟩)
  exact (h.contDiffOn_chartNormal hU ℓ.coupon).comp h2 fun p hp => ⟨hp.1, mem_univ _⟩

/-- The time that the continuation of a leg takes is smooth in the parameter. -/
theorem contDiffOn_lead (h : IsSmoothOn τ U) (ℓ : D.graph.Leg) :
    ContDiffOn ℝ ∞ (fun x => (τ x).lead ℓ) U := by
  have hv : ∀ x, (τ x).legSpeed ℓ = (τ 0).legSpeed ℓ := fun x => legSpeed_congr _ _ ℓ
  have e' : ∀ x, (τ x).turnHeight ℓ = (τ 0).turnHeight ℓ := fun x => rfl
  unfold lead legTime
  simp only [hv, e']
  refine ContDiffOn.div_const ?_ _
  split
  · exact contDiffOn_const.add (h.depth ℓ.coupon)
  · exact contDiffOn_const.add (h.depth ℓ.coupon)

/-- The time by which a ribbon is prolonged beyond a base is smooth in the parameter. -/
theorem contDiffOn_endLead (h : IsSmoothOn τ U) (b : Fin D.graph.ribbons × Bool) :
    ContDiffOn ℝ ∞ (fun x => (τ x).endLead b) U := by
  unfold endLead
  cases D.graph.legOf b with
  | none => exact contDiffOn_const
  | some ℓ => exact h.contDiffOn_lead ℓ

/-- The continuation of a ribbon beyond a base is jointly smooth in the parameter and the
time. -/
theorem contDiffOn_endCont (h : IsSmoothOn τ U) (b : Fin D.graph.ribbons × Bool) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ => (τ p.1).endCont b p.2) (U ×ˢ univ) := by
  unfold endCont
  cases D.graph.legOf b with
  | none => exact contDiffOn_const
  | some ℓ => exact h.contDiffOn_cont ℓ

/-- The framing of the continuation of a ribbon beyond a base is jointly smooth in the parameter
and the time. -/
theorem contDiffOn_endFrame (h : IsSmoothOn τ U) (hU : IsOpen U)
    (b : Fin D.graph.ribbons × Bool) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ => (τ p.1).endFrame b p.2) (U ×ˢ univ) := by
  unfold endFrame
  cases D.graph.legOf b with
  | none => exact contDiffOn_const
  | some ℓ => exact h.contDiffOn_contFrame hU ℓ

/-- The smooth step between the widths `δ` and `2 * δ` is jointly smooth in the width and the
time, where the width does not vanish. -/
theorem contDiffOn_smoothStep_width {δ : E → ℝ} {w : E × ℝ → ℝ} (hδ : ContDiffOn ℝ ∞ δ U)
    (hδ0 : ∀ x ∈ U, δ x ≠ 0) (hw : ContDiffOn ℝ ∞ w (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ => smoothStep (δ p.1) (2 * δ p.1) (w p)) (U ×ˢ univ) := by
  have hδ' : ContDiffOn ℝ ∞ (fun p : E × ℝ => δ p.1) (U ×ˢ univ) :=
    hδ.comp contDiff_fst.contDiffOn fun p hp => hp.1
  unfold smoothStep
  refine Real.smoothTransition.contDiff.comp_contDiffOn ((hw.sub hδ').div
    ((contDiffOn_const.mul hδ').sub hδ') fun p hp => ?_)
  have := hδ0 p.1 hp.1
  intro h0
  apply this
  linarith

/-- **The cut ribbons depend smoothly on the tails.** For a smooth family of tail systems and a
smooth nowhere vanishing family of splicing widths, the ribbons of the cut diagram, in the
parameter of the ribbons of the diagram, are jointly smooth in the parameter of the family and
the parameter of the ribbon. -/
theorem contDiffOn_cutPath (h : IsSmoothOn τ U) {δ : E → ℝ} (hδ : ContDiffOn ℝ ∞ δ U)
    (hδ0 : ∀ x ∈ U, δ x ≠ 0) (r : Fin D.graph.ribbons) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ => (τ p.1).cutPath (δ p.1) r p.2) (U ×ˢ univ) := by
  have hstr : ContDiffOn ℝ ∞ (fun p : E × ℝ => D.strand r p.2) (U ×ˢ univ) :=
    ((D.strand_contDiff r).comp contDiff_snd).contDiffOn
  have hup : ContDiffOn ℝ ∞ (fun p : E × ℝ => (p.1, p.2 - 1)) (U ×ˢ univ) :=
    (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
  have hdown : ContDiffOn ℝ ∞ (fun p : E × ℝ => (p.1, -p.2)) (U ×ˢ univ) :=
    (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn
  have hmaps : ∀ {f : E × ℝ → E × ℝ}, (∀ p, (f p).1 = p.1) → MapsTo f (U ×ˢ univ) (U ×ˢ univ) :=
    fun hf p hp => ⟨by rw [hf]; exact hp.1, mem_univ _⟩
  have e : ∀ x, (τ x).endOn = (τ 0).endOn := fun x => rfl
  unfold cutPath
  simp only [e]
  refine (hstr.add ((contDiffOn_const.mul (contDiffOn_smoothStep_width hδ hδ0
    (contDiff_snd.sub contDiff_const).contDiffOn)).smul
      (((h.contDiffOn_endCont (r, true)).comp hup (hmaps fun p => rfl)).sub hstr))).add
    ((contDiffOn_const.mul (contDiffOn_smoothStep_width hδ hδ0
      contDiff_snd.neg.contDiffOn)).smul
        (((h.contDiffOn_endCont (r, false)).comp hdown (hmaps fun p => rfl)).sub hstr))

/-- The framings of the cut ribbons, in the parameter of the ribbons of the diagram, are jointly
smooth in the parameter of a smooth family of tail systems and the parameter of the ribbon. -/
theorem contDiffOn_cutFramePath (h : IsSmoothOn τ U) (hU : IsOpen U) {δ : E → ℝ}
    (hδ : ContDiffOn ℝ ∞ δ U) (hδ0 : ∀ x ∈ U, δ x ≠ 0) (r : Fin D.graph.ribbons) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ => (τ p.1).cutFramePath (δ p.1) r p.2) (U ×ˢ univ) := by
  have hstr : ContDiffOn ℝ ∞ (fun p : E × ℝ => D.framing r p.2) (U ×ˢ univ) :=
    ((D.framing_contDiff r).comp contDiff_snd).contDiffOn
  have hup : ContDiffOn ℝ ∞ (fun p : E × ℝ => (p.1, p.2 - 1)) (U ×ˢ univ) :=
    (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
  have hdown : ContDiffOn ℝ ∞ (fun p : E × ℝ => (p.1, -p.2)) (U ×ˢ univ) :=
    (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn
  have hmaps : ∀ {f : E × ℝ → E × ℝ}, (∀ p, (f p).1 = p.1) → MapsTo f (U ×ˢ univ) (U ×ˢ univ) :=
    fun hf p hp => ⟨by rw [hf]; exact hp.1, mem_univ _⟩
  have e : ∀ x, (τ x).endOn = (τ 0).endOn := fun x => rfl
  unfold cutFramePath
  simp only [e]
  refine (hstr.add ((contDiffOn_const.mul (contDiffOn_smoothStep_width hδ hδ0
    (contDiff_snd.sub contDiff_const).contDiffOn)).smul
      (((h.contDiffOn_endFrame hU (r, true)).comp hup (hmaps fun p => rfl)).sub hstr))).add
    ((contDiffOn_const.mul (contDiffOn_smoothStep_width hδ hδ0
      contDiff_snd.neg.contDiffOn)).smul
        (((h.contDiffOn_endFrame hU (r, false)).comp hdown (hmaps fun p => rfl)).sub hstr))

/-- The change of parameter of a cut ribbon is jointly smooth. -/
theorem contDiffOn_cutParam (h : IsSmoothOn τ U) (r : Fin D.graph.ribbons) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ => (τ p.1).cutParam r p.2) (U ×ˢ univ) := by
  have hl : ∀ b, ContDiffOn ℝ ∞ (fun p : E × ℝ => (τ p.1).endLead b) (U ×ˢ univ) := fun b =>
    (h.contDiffOn_endLead b).comp contDiff_fst.contDiffOn fun p hp => hp.1
  unfold cutParam
  exact (hl (r, false)).neg.add (contDiff_snd.contDiffOn.mul
    ((contDiffOn_const.add (hl (r, false))).add (hl (r, true))))

/-- **The ribbons of the cut diagram are jointly smooth** in the parameter of a smooth family
of tail systems, with a smooth nowhere vanishing family of splicing widths, and the parameter of
the ribbon. -/
theorem contDiffOn_cutStrand (h : IsSmoothOn τ U) {δ : E → ℝ} (hδ : ContDiffOn ℝ ∞ δ U)
    (hδ0 : ∀ x ∈ U, δ x ≠ 0) (r : Fin D.graph.ribbons) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ => (τ p.1).cutStrand (δ p.1) r p.2) (U ×ˢ univ) :=
  (h.contDiffOn_cutPath hδ hδ0 r).comp
    (contDiff_fst.contDiffOn.prodMk (h.contDiffOn_cutParam r)) fun _ hp => ⟨hp.1, mem_univ _⟩

/-- **The framings of the cut diagram are jointly smooth** in the parameter of a smooth family
of tail systems on an open set, with a smooth nowhere vanishing family of splicing widths, and
the parameter of the ribbon. -/
theorem contDiffOn_cutFraming (h : IsSmoothOn τ U) (hU : IsOpen U) {δ : E → ℝ}
    (hδ : ContDiffOn ℝ ∞ δ U) (hδ0 : ∀ x ∈ U, δ x ≠ 0) (r : Fin D.graph.ribbons) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ => (τ p.1).cutFraming (δ p.1) r p.2) (U ×ˢ univ) :=
  (h.contDiffOn_cutFramePath hU hδ hδ0 r).comp
    (contDiff_fst.contDiffOn.prodMk (h.contDiffOn_cutParam r)) fun _ hp => ⟨hp.1, mem_univ _⟩

end IsSmoothOn

end TailSystem

end Diagram

end RibbonGraphB

end
