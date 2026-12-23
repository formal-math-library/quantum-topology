/-
The coupons of a diagram pushed down their tails to one height near the bottom face.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.PushNumbers
import Canon.Lemmas.RibbonGraph.Pushdown.LowTubes
import Canon.Lemmas.RibbonGraph.Pushdown.PushMotion
import Canon.Lemmas.RibbonGraph.Pushdown.StraightTube
import Canon.Lemmas.RibbonGraph.Pushdown.WindowModel
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Rows

/-!
# Pushing all coupons to one height

A setting for the push of all coupons of a diagram between rows consists of tails with one
margin, windows around the legs, the numbers of the push and the descents of the legs of the
bottom bases. The pushed diagram is deformable from the given one, and low in the cube the push
is given in tube coordinates.

## Main definitions

* `RibbonGraphB.Diagram.PushSetting`: the settings.
* `RibbonGraphB.Diagram.PushSetting.move`: the push as a map of space.

## Main results

* `RibbonGraphB.Diagram.PushSetting.exists_diagram`: the pushed diagram.
* `RibbonGraphB.Diagram.PushSetting.move_foot`: the push in tube coordinates.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

open Pushdown
open RibbonDiagramB (boundary ends rowY)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : FreeMonoidalCategory (C × Bool)}

namespace Diagram

/-- What is needed to push all coupons of a diagram between rows to one height: tails with one
margin, windows around the legs, the numbers, the size `ε` of the first squeezes and the
descents, such that the straightened legs are segments in the tubes, the tubes are translations
low in the cube, and there the diagram is vertical. -/
structure PushSetting (T : Diagram (boundary X) (boundary Y)) where
  /-- The tails. -/
  tails : T.TailSystem
  /-- The windows around the legs. -/
  windows : tails.LegWindows
  /-- The numbers of the push. -/
  numbers : tails.PushNumbers
  /-- The size of the first squeezes. -/
  ε : ℝ
  /-- The descents of the legs of the bottom bases. -/
  descent : T.graph.Leg → ℝ → ℝ
  radius : tails.IsTubeRadius numbers.η
  tube : ∀ c, ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
    (z ∈ (windows.straightened (right_mem_Icc.2 zero_le_one)).figure.1 ∧
        z.1 ∈ frontTube (tails c).chart '' tails.pushTube numbers.η c) ↔
      ∃ ℓ : T.graph.Leg, ℓ.coupon = c ∧
        z ∈ T.straightLegFigure (frontTube (tails c).chart) numbers.η ℓ
  foot_or_high : ∀ c, ∀ v ∈ tails.pushTube numbers.η c,
    v.2.2 < numbers.margin - (tails c).depth ∨
      7 * numbers.margin / 8 < (frontTube (tails c).chart v).2.2
  high : ∀ c, ∀ v ∈ Metric.thickening numbers.η (({0} : Set ℝ) ×ˢ unitSquare),
    numbers.margin < (frontTube (tails c).chart v).2.2
  low_figure : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1.2.2 ≤ numbers.margin →
    (z ∈ (windows.straightened (right_mem_Icc.2 zero_le_one)).figure.1 ↔
      z ∈ (boundary X).cylinder.1)
  ε_pos : 0 < ε
  ε_le : ε ≤ numbers.η / 8
  ε_le_radius : ∀ c, ε ≤ (numbers.sizes c).radius
  isDescent : ∀ ℓ : T.graph.Leg, ℓ.top = false →
    (numbers.sizes ℓ.coupon).IsDescent ε (T.legX ℓ) (descent ℓ)
  left_of_feet : ∀ (c : Fin T.graph.coupons) (j : Fin (ends X).length),
    rowY X j < (tails c).shift + (tails c).column - (tails c).halfWidth
  order : ∀ c c', c < c' → (tails c).shift + (tails c).column + (tails c).halfWidth <
    (tails c').shift + (tails c').column - (tails c').halfWidth

namespace PushSetting

variable {T : Diagram (boundary X) (boundary Y)} (S : PushSetting T)

/-- The straightened diagram. -/
abbrev straightened : Diagram (boundary X) (boundary Y) :=
  S.windows.straightened (right_mem_Icc.2 zero_le_one)

/-- The front tube along the tail of a coupon. -/
def chart (c : Fin T.graph.coupons) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  frontTube (S.tails c).chart

/-- The tube of a coupon. -/
def tubeSet (c : Fin T.graph.coupons) : Set (ℝ × ℝ × ℝ) :=
  S.tails.pushTube S.numbers.η c

/-- The push of a coupon in tube coordinates. -/
def push (c : Fin T.graph.coupons) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  (S.numbers.sizes c).pushMap S.ε 1

/-- The translation that the front tube of a coupon is low in the cube. -/
def footPoint (c : Fin T.graph.coupons) : ℝ × ℝ × ℝ :=
  (1 / 2, (S.tails c).shift, (S.tails c).depth)

/-- The push of all coupons as a map of space. -/
def move : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  carryAll S.chart S.tubeSet S.push

/-- The supports of the pushes lie in the tubes. -/
theorem pushSupport_subset (c : Fin T.graph.coupons) :
    (S.numbers.sizes c).pushSupport S.ε ⊆ S.tubeSet c :=
  S.numbers.pushSupport_subset c S.ε_pos S.ε_le

/-- The images of the tubes are disjoint. -/
theorem disjoint (c c' : Fin T.graph.coupons) (h : c ≠ c') :
    Disjoint (S.chart c '' S.tubeSet c) (S.chart c' '' S.tubeSet c') :=
  S.radius.disjoint c c' h

/-- The front tubes are smooth. -/
theorem contDiff_chart (c : Fin T.graph.coupons) : ContDiff ℝ ∞ (S.chart c) :=
  contDiff_frontTube (S.tails c).chart_contDiff

/-- The push keeps the tubes. -/
theorem push_mem {c : Fin T.graph.coupons} {v : ℝ × ℝ × ℝ} (hv : v ∈ S.tubeSet c) :
    S.push c v ∈ S.tubeSet c :=
  (S.numbers.sizes c).mapsTo_pushMap S.ε_pos (right_mem_Icc.2 zero_le_one)
    (S.pushSupport_subset c) hv

/-- A point of the unit square lies in the tube. -/
theorem square_mem (c : Fin T.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ((0 : ℝ), q) ∈ S.tubeSet c :=
  TailSystem.mem_pushTube S.radius.pos (Or.inl hq)

/-- The images of the tubes are open. -/
theorem isOpen_image (c : Fin T.graph.coupons) : IsOpen (S.chart c '' S.tubeSet c) :=
  isOpen_iff_forall_mem_open.2 <| by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨O, inv, hO, hvO, -, -, hright⟩ :=
      exists_inverse_near (Ω := S.tubeSet c) Metric.isOpen_thickening (S.contDiff_chart c)
        (S.radius.det_pos c) hv
    exact ⟨O, fun y hy => ⟨inv y, hright y hy⟩, hO, hvO⟩

/-- **The pushed diagram** is deformable from the given one. -/
theorem exists_diagram : ∃ T' : Diagram (boundary X) (boundary Y),
    T.IsDeformableTo T' ∧ T'.figure = S.straightened.figure.map S.move := by
  obtain ⟨F, hF₀, hF₁⟩ := S.windows.exists_straightFamily
  have h1 : T.IsDeformableTo S.straightened := by
    have := F.isDeformableTo
    rwa [hF₀, hF₁ 1 (right_mem_Icc.2 zero_le_one)] at this
  obtain ⟨T', hiso, hfig⟩ := S.straightened.exists_pushed (Φ := S.chart) (Ω := S.tubeSet)
    (fun c => Metric.isOpen_thickening) S.contDiff_chart S.radius.injOn
    (fun c v hv => S.radius.mem_openCube c v hv) S.radius.det_pos S.radius.upward S.disjoint
    (fun c q hq => by
      filter_upwards [(S.tails c).chart_eventuallyEq hq] with p hp
      exact hp.symm.trans (frontTube_zero _ p).symm)
    (fun c q hq => S.square_mem c hq) S.numbers.sizes S.ε_pos S.pushSupport_subset
  exact ⟨T', h1.trans (hiso.isDeformableTo (RibbonDiagramB.isCentred_boundary X)
    (RibbonDiagramB.isCentred_boundary Y)), hfig⟩

/-- In a tube the push is the push of the coupon. -/
theorem move_apply {c : Fin T.graph.coupons} {v : ℝ × ℝ × ℝ} (hv : v ∈ S.tubeSet c) :
    S.move (S.chart c v) = S.chart c (S.push c v) := by
  rw [move, carryAll_eq_carry S.disjoint (mem_image_of_mem _ hv)]
  exact carry_apply (S.radius.injOn c) hv

/-- In a tube the differential of the push is that of the push of the coupon. -/
theorem fderiv_move_apply {c : Fin T.graph.coupons} {v : ℝ × ℝ × ℝ} (hv : v ∈ S.tubeSet c)
    (w : ℝ × ℝ × ℝ) :
    fderiv ℝ S.move (S.chart c v) (fderiv ℝ (S.chart c) v w) =
      fderiv ℝ (S.chart c) (S.push c v) (fderiv ℝ (S.push c) v w) := by
  have hev : S.move =ᶠ[𝓝 (S.chart c v)] carry (S.chart c) (S.tubeSet c) (S.push c) :=
    Filter.eventually_of_mem ((S.isOpen_image c).mem_nhds (mem_image_of_mem _ hv)) fun p hp =>
      carryAll_eq_carry S.disjoint hp
  have hd : Differentiable ℝ (carry (S.chart c) (S.tubeSet c) (S.push c)) :=
    ((contDiff_carry (H := fun t => (S.numbers.sizes c).pushMap S.ε t) Metric.isOpen_thickening
      (S.contDiff_chart c) (S.radius.injOn c) (S.radius.det_pos c)
      ((S.numbers.sizes c).contDiff_pushMap S.ε) (S.numbers.sizes c).isCompact_pushSupport
      (fun t v _ h => (S.numbers.sizes c).pushMap_eq_self S.ε_pos h)
      (S.pushSupport_subset c)).comp
        (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((1 : ℝ), p))
      ).differentiable (by simp)
  rw [hev.fderiv_eq]
  exact fderiv_carry Metric.isOpen_thickening (S.contDiff_chart c) (S.radius.injOn c)
    ((S.numbers.sizes c).differentiable_pushMap S.ε) hv (hd _) w

/-- **Low in the cube** the push is read in tube coordinates, moved to the foot. -/
theorem move_foot {c : Fin T.graph.coupons} {v : ℝ × ℝ × ℝ} (hv : v ∈ S.tubeSet c)
    (hw : (S.push c v).2.2 < S.numbers.margin - (S.tails c).depth) :
    S.move (S.chart c v) = S.push c v + S.footPoint c ∧
      ∀ u, fderiv ℝ S.move (S.chart c v) (fderiv ℝ (S.chart c) v u) =
        fderiv ℝ (S.push c) v u := by
  rw [← S.numbers.margin_eq c] at hw
  refine ⟨(S.move_apply hv).trans ((S.tails c).frontTube_foot hw).self_of_nhds, fun u => ?_⟩
  rw [S.fderiv_move_apply hv]
  exact (S.tails c).fderiv_frontTube_foot hw _

/-- A pushed point that is low is at the foot. -/
theorem lt_of_height_le {c : Fin T.graph.coupons} {v : ℝ × ℝ × ℝ} (hv : v ∈ S.tubeSet c)
    (h : (S.move (S.chart c v)).2.2 ≤ 7 * S.numbers.margin / 8) :
    (S.push c v).2.2 < S.numbers.margin - (S.tails c).depth := by
  rw [S.move_apply hv] at h
  exact (S.foot_or_high c _ (S.push_mem hv)).resolve_right (not_lt.2 h)

/-- Outside the tubes the push is the identity, also nearby. -/
theorem move_outside {p : ℝ × ℝ × ℝ} (hp : ∀ c, p ∉ S.chart c '' S.tubeSet c) :
    S.move p = p ∧ ∀ u, fderiv ℝ S.move p u = u := by
  have hev : ∀ᶠ p' in 𝓝 p, S.move p' = p' := by
    rcases carryAll_eventually (L := fun c => (S.numbers.sizes c).pushSupport S.ε)
      (H := fun (_ : Unit) => S.push) S.isOpen_image S.disjoint
      (fun c => (S.numbers.sizes c).isCompact_pushSupport.image (S.contDiff_chart c).continuous)
      S.pushSupport_subset
      (fun _ c v _ h => (S.numbers.sizes c).pushMap_eq_self S.ε_pos h) p with ⟨c, hc, -⟩ | ⟨-, h⟩
    · exact absurd hc (hp c)
    · exact h.mono fun p' hp' => hp' ()
  refine ⟨hev.self_of_nhds, fun u => ?_⟩
  rw [Filter.EventuallyEq.fderiv_eq (hev : S.move =ᶠ[𝓝 p] fun p' => p'), fderiv_fun_id]
  rfl

end PushSetting

end Diagram

end RibbonGraphB

end
