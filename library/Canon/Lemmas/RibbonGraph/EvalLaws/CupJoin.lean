/-
The curve of two ribbons joined by a cup near the bottom of a diagram.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CupCurve
import Canon.Lemmas.RibbonGraph.StackLaws

/-!
# Two ribbons joined by a cup

Let two ribbons of a diagram end on the bottom face at the points `(1 / 2, y₁)` and
`(1 / 2, y₂)`, where `y₁ < y₂`, and let them be vertical there, at the heights up to `z₁`, run
at the constant speeds `c₁` and `c₂`. The two ribbons are joined by a cup with its lowest point
at the height `z₀`: this file gives the joined curve and its framing as functions of the time
`θ` of the cup. Before the time `-d` the curve is the first ribbon, run towards its end; for
`|θ| ≤ z₁ - z₀` it is the cup; after the time `d` it is the second ribbon, run from its end.

## Main definitions

* `RibbonGraphB.Diagram.joinCurve`, `RibbonGraphB.Diagram.joinFrame`: the joined curve and its
  framing.
* `RibbonGraphB.Diagram.IsCupSite`: the conditions on the two ribbons.
* `RibbonGraphB.Diagram.IsCupJoin`: a diagram is the given one with the cup put in.

## Main results

* `RibbonGraphB.Diagram.IsCupSite.joinCurve_of_le`,
  `RibbonGraphB.Diagram.IsCupSite.joinCurve_of_abs_le`,
  `RibbonGraphB.Diagram.IsCupSite.joinCurve_of_ge`: the three parts of the joined curve.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The cup between the vertical lines `y = y₁` and `y = y₂` of the plane `x = 1 / 2`, with its
lowest point at the height `z₀`, at the time `θ`. -/
def cupPoint (y₁ y₂ z₀ d θ : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, (y₁ + y₂) / 2 + cupShift d ((y₂ - y₁) / 2) θ, z₀ + cupRise d θ)

/-- The cup is a smooth curve. -/
theorem contDiff_cupPoint (y₁ y₂ z₀ d : ℝ) : ContDiff ℝ ∞ (cupPoint y₁ y₂ z₀ d) :=
  contDiff_const.prodMk ((contDiff_const.add (contDiff_cupShift _ _)).prodMk
    (contDiff_const.add (contDiff_cupRise _)))

/-- Up to the time `-d` the cup runs down the vertical line `y = y₁`: at the time `θ` it is at the
height `z₀ - θ`. -/
theorem cupPoint_of_le {y₁ y₂ z₀ d θ : ℝ} (hd : 0 < d) (hθ : θ ≤ -d) :
    cupPoint y₁ y₂ z₀ d θ = (1 / 2, y₁, z₀ - θ) := by
  unfold cupPoint
  rw [cupShift_of_le hd hθ, cupRise_of_le hd hθ]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show (y₁ + y₂) / 2 + -((y₂ - y₁) / 2) = y₁
    ring
  · show z₀ + -θ = z₀ - θ
    ring

/-- From the time `d` the cup runs up the vertical line `y = y₂`: at the time `θ` it is at the
height `z₀ + θ`. -/
theorem cupPoint_of_ge {y₁ y₂ z₀ d θ : ℝ} (hd : 0 < d) (hθ : d ≤ θ) :
    cupPoint y₁ y₂ z₀ d θ = (1 / 2, y₂, z₀ + θ) := by
  unfold cupPoint
  rw [cupShift_of_ge hd hθ, cupRise_of_ge hd hθ]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show (y₁ + y₂) / 2 + (y₂ - y₁) / 2 = y₂
  ring

namespace Diagram

variable {A B : Boundary C}

/-- The ribbon `ρ`, run from its end `e` upwards so that its point at the height `z` of the
vertical part is reached at the time `z`, where `c` is the speed of the ribbon there. -/
def fromBottom (G : Diagram A B) (ρ : Fin G.graph.ribbons) (e : Bool) (c z : ℝ) : ℝ × ℝ × ℝ :=
  G.strand ρ (level e - outward e * (z / c))

/-- The framing of the ribbon `ρ` at the point `G.fromBottom ρ e c z`. -/
def frameFromBottom (G : Diagram A B) (ρ : Fin G.graph.ribbons) (e : Bool) (c z : ℝ) :
    ℝ × ℝ × ℝ :=
  G.framing ρ (level e - outward e * (z / c))

/-- A ribbon run from one of its ends upwards is a smooth curve. -/
theorem contDiff_fromBottom (G : Diagram A B) (ρ : Fin G.graph.ribbons) (e : Bool) (c : ℝ) :
    ContDiff ℝ ∞ (G.fromBottom ρ e c) :=
  (G.strand_contDiff ρ).comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.div_const c)))

/-- The framing of a ribbon run from one of its ends upwards is smooth. -/
theorem contDiff_frameFromBottom (G : Diagram A B) (ρ : Fin G.graph.ribbons) (e : Bool) (c : ℝ) :
    ContDiff ℝ ∞ (G.frameFromBottom ρ e c) :=
  (G.framing_contDiff ρ).comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.div_const c)))

/-- The curve of the ribbons `ρ₁` and `ρ₂` joined by a cup, at the time `θ` of the cup: the
ribbon `ρ₁` run down to the cup before the time `-d`, the cup with its lowest point at the
height `z₀` at the time `0`, and the ribbon `ρ₂` run up from the cup after the time `d`. -/
def joinCurve (G : Diagram A B) (ρ₁ ρ₂ : Fin G.graph.ribbons) (e₁ e₂ : Bool)
    (c₁ c₂ y₁ y₂ z₀ z₁ d θ : ℝ) : ℝ × ℝ × ℝ :=
  (1 - smoothStep (-(z₁ - z₀)) (-d) θ) • G.fromBottom ρ₁ e₁ c₁ (z₀ - θ) +
    (smoothStep (-(z₁ - z₀)) (-d) θ * (1 - smoothStep d (z₁ - z₀) θ)) • cupPoint y₁ y₂ z₀ d θ +
    smoothStep d (z₁ - z₀) θ • G.fromBottom ρ₂ e₂ c₂ (z₀ + θ)

/-- The framing of the ribbons `ρ₁` and `ρ₂` joined by a cup, at the time `θ` of the cup: the
first coordinate direction along the cup. -/
def joinFrame (G : Diagram A B) (ρ₁ ρ₂ : Fin G.graph.ribbons) (e₁ e₂ : Bool)
    (c₁ c₂ z₀ z₁ d θ : ℝ) : ℝ × ℝ × ℝ :=
  (1 - smoothStep (-(z₁ - z₀)) (-d) θ) • G.frameFromBottom ρ₁ e₁ c₁ (z₀ - θ) +
    (smoothStep (-(z₁ - z₀)) (-d) θ * (1 - smoothStep d (z₁ - z₀) θ)) •
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
    smoothStep d (z₁ - z₀) θ • G.frameFromBottom ρ₂ e₂ c₂ (z₀ + θ)

/-- The curve of two ribbons joined by a cup is smooth. -/
theorem contDiff_joinCurve (G : Diagram A B) (ρ₁ ρ₂ : Fin G.graph.ribbons) (e₁ e₂ : Bool)
    (c₁ c₂ y₁ y₂ z₀ z₁ d : ℝ) : ContDiff ℝ ∞ (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) := by
  have h1 : ContDiff ℝ ∞ fun θ : ℝ => smoothStep (-(z₁ - z₀)) (-d) θ := contDiff_smoothStep _ _
  have h2 : ContDiff ℝ ∞ fun θ : ℝ => smoothStep d (z₁ - z₀) θ := contDiff_smoothStep _ _
  unfold joinCurve
  exact (((contDiff_const.sub h1).smul
    ((G.contDiff_fromBottom ρ₁ e₁ c₁).comp (contDiff_const.sub contDiff_id))).add
    ((h1.mul (contDiff_const.sub h2)).smul (contDiff_cupPoint _ _ _ _))).add
    (h2.smul ((G.contDiff_fromBottom ρ₂ e₂ c₂).comp (contDiff_const.add contDiff_id)))

/-- The framing of two ribbons joined by a cup is smooth. -/
theorem contDiff_joinFrame (G : Diagram A B) (ρ₁ ρ₂ : Fin G.graph.ribbons) (e₁ e₂ : Bool)
    (c₁ c₂ z₀ z₁ d : ℝ) : ContDiff ℝ ∞ (G.joinFrame ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d) := by
  have h1 : ContDiff ℝ ∞ fun θ : ℝ => smoothStep (-(z₁ - z₀)) (-d) θ := contDiff_smoothStep _ _
  have h2 : ContDiff ℝ ∞ fun θ : ℝ => smoothStep d (z₁ - z₀) θ := contDiff_smoothStep _ _
  unfold joinFrame
  exact (((contDiff_const.sub h1).smul
    ((G.contDiff_frameFromBottom ρ₁ e₁ c₁).comp (contDiff_const.sub contDiff_id))).add
    ((h1.mul (contDiff_const.sub h2)).smul contDiff_const)).add
    (h2.smul ((G.contDiff_frameFromBottom ρ₂ e₂ c₂).comp (contDiff_const.add contDiff_id)))

/-- The ends `(ρ₁, e₁)` and `(ρ₂, e₂)` of two distinct ribbons of the diagram `G` form a site
for a cup: they lie on the bottom face at `(1 / 2, y₁)` and `(1 / 2, y₂)` with `y₁ < y₂`; up to
the height `z₁` the two ribbons are the vertical lines over these points, run at the constant
speeds `c₁` and `c₂` and framed by the first coordinate direction; the diagram has a collar
of width at least `z₁`; no point of the bottom lies on the segment between the two points; the
ribbons have the same colour, and one is directed towards its end and the other one away from
it. The cup has its lowest point at the height `z₀` and leaves the vertical lines below the
height `z₀ + d`, where `z₀ + d < z₁` and `d` is at most half the distance of the lines. -/
structure IsCupSite (G : Diagram A B) (ρ₁ ρ₂ : Fin G.graph.ribbons) (e₁ e₂ : Bool)
    (c₁ c₂ y₁ y₂ z₀ z₁ d : ℝ) : Prop where
  ne : ρ₁ ≠ ρ₂
  lt : y₁ < y₂
  d_pos : 0 < d
  d_le : d ≤ (y₂ - y₁) / 2
  z₀_pos : 0 < z₀
  lt_z₁ : z₀ + d < z₁
  lt_c₁ : z₁ < c₁
  lt_c₂ : z₁ < c₂
  collar : ∃ c₀, z₁ ≤ c₀ ∧ G.IsCollar c₀
  strand₁ : ∀ z ∈ Icc 0 z₁, G.fromBottom ρ₁ e₁ c₁ z = (1 / 2, y₁, z)
  strand₂ : ∀ z ∈ Icc 0 z₁, G.fromBottom ρ₂ e₂ c₂ z = (1 / 2, y₂, z)
  frame₁ : ∀ z ∈ Icc 0 z₁, G.frameFromBottom ρ₁ e₁ c₁ z = (1, 0, 0)
  frame₂ : ∀ z ∈ Icc 0 z₁, G.frameFromBottom ρ₂ e₂ c₂ z = (1, 0, 0)
  between : ∀ a ∈ A.pts, a.1.1 = 1 / 2 → a.1.2 ≤ y₁ ∨ y₂ ≤ a.1.2
  colour : G.colouring.ribbon ρ₁ = G.colouring.ribbon ρ₂
  dir : (G.graph.dir ρ₁ == e₁) = !(G.graph.dir ρ₂ == e₂)

namespace IsCupSite

variable {G : Diagram A B} {ρ₁ ρ₂ : Fin G.graph.ribbons} {e₁ e₂ : Bool}
  {c₁ c₂ y₁ y₂ z₀ z₁ d θ : ℝ}

/-- At a site for a cup the height `z₁` is positive. -/
theorem z₁_pos (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) : 0 < z₁ := by
  linarith [h.z₀_pos, h.d_pos, h.lt_z₁]

/-- Before the time `-d` the joined curve is the first ribbon. -/
theorem joinCurve_of_le (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) (hθ : θ ≤ -d) :
    G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ = G.fromBottom ρ₁ e₁ c₁ (z₀ - θ) := by
  have hd := h.d_pos
  have h2 : smoothStep d (z₁ - z₀) θ = 0 :=
    smoothStep_of_le (by linarith [h.lt_z₁]) (by linarith)
  unfold joinCurve
  rw [h2, zero_smul, add_zero, sub_zero, mul_one]
  rcases le_or_gt θ (-(z₁ - z₀)) with h1 | h1
  · rw [smoothStep_of_le (by linarith [h.lt_z₁]) h1, sub_zero, one_smul, zero_smul, add_zero]
  · rw [cupPoint_of_le hd hθ, ← h.strand₁ (z₀ - θ) ⟨by linarith [h.z₀_pos], by linarith⟩,
      ← add_smul, sub_add_cancel, one_smul]

/-- After the time `d` the joined curve is the second ribbon. -/
theorem joinCurve_of_ge (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) (hθ : d ≤ θ) :
    G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ = G.fromBottom ρ₂ e₂ c₂ (z₀ + θ) := by
  have hd := h.d_pos
  have h1 : smoothStep (-(z₁ - z₀)) (-d) θ = 1 :=
    smoothStep_of_ge (by linarith [h.lt_z₁]) (by linarith)
  unfold joinCurve
  rw [h1, sub_self, zero_smul, zero_add, one_mul]
  rcases le_or_gt (z₁ - z₀) θ with h2 | h2
  · rw [smoothStep_of_ge (by linarith [h.lt_z₁]) h2, sub_self, zero_smul, zero_add, one_smul]
  · rw [cupPoint_of_ge hd hθ, ← h.strand₂ (z₀ + θ) ⟨by linarith [h.z₀_pos], by linarith⟩,
      ← add_smul, sub_add_cancel, one_smul]

/-- For `|θ| ≤ z₁ - z₀` the joined curve is the cup. -/
theorem joinCurve_of_abs_le (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    (hθ : |θ| ≤ z₁ - z₀) :
    G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ = cupPoint y₁ y₂ z₀ d θ := by
  have hd := h.d_pos
  have hθ' := abs_le.1 hθ
  rcases le_or_gt θ (-d) with h1 | h1
  · rw [h.joinCurve_of_le h1, cupPoint_of_le hd h1]
    exact h.strand₁ _ ⟨by linarith [h.z₀_pos], by linarith⟩
  rcases le_or_gt d θ with h2 | h2
  · rw [h.joinCurve_of_ge h2, cupPoint_of_ge hd h2]
    exact h.strand₂ _ ⟨by linarith [h.z₀_pos], by linarith⟩
  · have e1 : smoothStep (-(z₁ - z₀)) (-d) θ = 1 :=
      smoothStep_of_ge (by linarith [h.lt_z₁]) h1.le
    have e2 : smoothStep d (z₁ - z₀) θ = 0 := smoothStep_of_le (by linarith [h.lt_z₁]) h2.le
    unfold joinCurve
    rw [e1, e2, sub_self, zero_smul, zero_smul, zero_add, add_zero, sub_zero, mul_one, one_smul]

/-- Before the time `-d` the framing of the joined curve is the framing of the first ribbon. -/
theorem joinFrame_of_le (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) (hθ : θ ≤ -d) :
    G.joinFrame ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d θ = G.frameFromBottom ρ₁ e₁ c₁ (z₀ - θ) := by
  have hd := h.d_pos
  have h2 : smoothStep d (z₁ - z₀) θ = 0 :=
    smoothStep_of_le (by linarith [h.lt_z₁]) (by linarith)
  unfold joinFrame
  rw [h2, zero_smul, add_zero, sub_zero, mul_one]
  rcases le_or_gt θ (-(z₁ - z₀)) with h1 | h1
  · rw [smoothStep_of_le (by linarith [h.lt_z₁]) h1, sub_zero, one_smul, zero_smul, add_zero]
  · rw [← h.frame₁ (z₀ - θ) ⟨by linarith [h.z₀_pos], by linarith⟩, ← add_smul, sub_add_cancel,
      one_smul]

/-- After the time `d` the framing of the joined curve is the framing of the second ribbon. -/
theorem joinFrame_of_ge (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) (hθ : d ≤ θ) :
    G.joinFrame ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d θ = G.frameFromBottom ρ₂ e₂ c₂ (z₀ + θ) := by
  have hd := h.d_pos
  have h1 : smoothStep (-(z₁ - z₀)) (-d) θ = 1 :=
    smoothStep_of_ge (by linarith [h.lt_z₁]) (by linarith)
  unfold joinFrame
  rw [h1, sub_self, zero_smul, zero_add, one_mul]
  rcases le_or_gt (z₁ - z₀) θ with h2 | h2
  · rw [smoothStep_of_ge (by linarith [h.lt_z₁]) h2, sub_self, zero_smul, zero_add, one_smul]
  · rw [← h.frame₂ (z₀ + θ) ⟨by linarith [h.z₀_pos], by linarith⟩, ← add_smul, sub_add_cancel,
      one_smul]

/-- For `|θ| ≤ z₁ - z₀` the framing of the joined curve is the first coordinate direction. -/
theorem joinFrame_of_abs_le (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    (hθ : |θ| ≤ z₁ - z₀) : G.joinFrame ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d θ = (1, 0, 0) := by
  have hd := h.d_pos
  have hθ' := abs_le.1 hθ
  rcases le_or_gt θ (-d) with h1 | h1
  · rw [h.joinFrame_of_le h1]
    exact h.frame₁ _ ⟨by linarith [h.z₀_pos], by linarith⟩
  rcases le_or_gt d θ with h2 | h2
  · rw [h.joinFrame_of_ge h2]
    exact h.frame₂ _ ⟨by linarith [h.z₀_pos], by linarith⟩
  · have e1 : smoothStep (-(z₁ - z₀)) (-d) θ = 1 :=
      smoothStep_of_ge (by linarith [h.lt_z₁]) h1.le
    have e2 : smoothStep d (z₁ - z₀) θ = 0 := smoothStep_of_le (by linarith [h.lt_z₁]) h2.le
    unfold joinFrame
    rw [e1, e2, sub_self, zero_smul, zero_smul, zero_add, add_zero, sub_zero, mul_one, one_smul]

end IsCupSite

variable {A' : Boundary C}

/-- The diagram `E` is the diagram `G` with a cup put in at a site: it has no coupons, the
points of its bottom are those of the bottom of `G` other than the two points of the site, one
of its ribbons is the curve `G.joinCurve`, framed by `G.joinFrame`, run from the far end of
`ρ₁`, at the time `z₀ - c₁`, to the far end of `ρ₂`, at the time `c₂ - z₀`, or backwards, and
its other ribbons are the ribbons of `G` other than `ρ₁` and `ρ₂`, each run forwards or
backwards, with their colours; the directions of the ribbons are reversed with the sense in
which they are run. -/
structure IsCupJoin (G : Diagram A B) (ρ₁ ρ₂ : Fin G.graph.ribbons) (e₁ e₂ : Bool)
    (c₁ c₂ y₁ y₂ z₀ z₁ d : ℝ) (E : Diagram A' B) : Prop where
  pts : ∀ a, a ∈ A'.pts ↔ a ∈ A.pts ∧ a.1 ≠ (1 / 2, y₁) ∧ a.1 ≠ (1 / 2, y₂)
  coupons : E.graph.coupons = 0
  exists_ribbons : ∃ (ρ₀ : Fin E.graph.ribbons)
      (ι : {r : Fin G.graph.ribbons // r ≠ ρ₁ ∧ r ≠ ρ₂} ≃ {r : Fin E.graph.ribbons // r ≠ ρ₀}),
    E.graph.annular ρ₀ = false ∧ E.colouring.ribbon ρ₀ = G.colouring.ribbon ρ₁ ∧
    (∃ rev : Bool, E.graph.dir ρ₀ = ((G.graph.dir ρ₁ == e₁) != rev) ∧ ∀ s : ℝ,
      E.strand ρ₀ s = G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d
        (z₀ - c₁ + (if rev then 1 - s else s) * (c₁ + c₂ - 2 * z₀)) ∧
      E.framing ρ₀ s = G.joinFrame ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d
        (z₀ - c₁ + (if rev then 1 - s else s) * (c₁ + c₂ - 2 * z₀))) ∧
    ∀ r : {r : Fin G.graph.ribbons // r ≠ ρ₁ ∧ r ≠ ρ₂},
      E.graph.annular (ι r) = G.graph.annular r ∧
      E.colouring.ribbon (ι r) = G.colouring.ribbon r ∧
      ∃ rev : Bool, E.graph.dir (ι r) = (G.graph.dir r != rev) ∧ ∀ s : ℝ,
        E.strand (ι r) s = G.strand r (if rev then 1 - s else s) ∧
        E.framing (ι r) s = G.framing r (if rev then 1 - s else s)

end Diagram

end RibbonGraphB
