/-
A ribbon diagram with another colouring, and its systems of tails.
-/
import Canon.Lemmas.RibbonGraph.Tail.FineWidth
import Canon.Lemmas.RibbonGraph.Tail.Narrow

/-!
# Recolouring a ribbon diagram

The colours of a ribbon diagram enter neither the curves of its ribbons nor the squares of its
coupons. So the same embedded graph with another colouring is a ribbon diagram again, between
the boundaries whose points are the points of the old boundaries with the new colours of the
ribbons that end at them (`RibbonGraphB.Diagram.recolour`). A system of tails of the diagram is
a system of tails of the recoloured diagram (`RibbonGraphB.Diagram.TailSystem.recolour`), with
the same cut ribbons, and it is clear, or fine for a splicing width, when the given system is.

* `RibbonGraphB.Boundary.recolour`: a boundary with new colours, given as a function of the
  position.
* `RibbonGraphB.Diagram.recolour`: a diagram with another colouring.
* `RibbonGraphB.Diagram.Tail.recolour`, `RibbonGraphB.Diagram.TailSystem.recolour`: the tails of
  a diagram as tails of the recoloured diagram.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The boundary with the points of `A`, each with the colour that `φ` gives to its position. -/
def Boundary.recolour (A : Boundary C) (φ : ℝ × ℝ → C) : Boundary C where
  pts := (fun a => (a.1, a.2.1, φ a.1, a.2.2.2)) '' A.pts
  finite := A.finite.image _
  mem_openSquare := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.mem_openSquare a ha
  framing_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.framing_ne_zero a ha
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    obtain rfl := A.position_injective a ha b hb h
    rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A centred boundary with new colours is centred. -/
theorem Boundary.IsCentred.recolour {A : Boundary C} (hA : A.IsCentred) (φ : ℝ × ℝ → C) :
    (A.recolour φ).IsCentred := by
  rintro _ ⟨a, ha, rfl⟩
  exact hA a ha

namespace Diagram

variable {A B A' B' : Boundary C}

/-- **A diagram with another colouring.** The graph of the diagram `D`, embedded as in `D`, with
the colouring `κ`, is a diagram between boundaries `A'` and `B'` whose points lie at the points
of the bottom and of the top of `D`, if every point of the bottom and of the top of `D`, with
the colour that `κ` gives to the ribbon that ends at it, is a point of `A'` or of `B'`. -/
abbrev recolour (D : Diagram A B) (κ : D.graph.Colouring C)
    (hcov : ∀ top : Bool, ∀ a ∈ (if top then B' else A').pts,
      ∃ a₀ ∈ (if top then B else A).pts, a₀.1 = a.1)
    (hfree : ∀ top : Bool, ∀ a₀ ∈ (if top then B else A).pts, ∀ b, D.graph.IsFree b →
      D.strand b.1 (level b.2) = (a₀.1.1, a₀.1.2, level top) →
      (a₀.1, a₀.2.1, κ.ribbon b.1, a₀.2.2.2) ∈ (if top then B' else A').pts) :
    Diagram A' B' where
  graph := D.graph
  colouring := κ
  strand := D.strand
  framing := D.framing
  plaque := D.plaque
  boundary_covered top a ha := by
    obtain ⟨a₀, ha₀, h⟩ := hcov top a ha
    obtain ⟨b, hb, hs⟩ := D.boundary_covered top a₀ ha₀
    exact ⟨b, hb, by rw [hs, h]⟩
  plaque_upward := D.plaque_upward
  strand_contDiff := D.strand_contDiff
  framing_contDiff := D.framing_contDiff
  plaque_contDiff := D.plaque_contDiff
  framing_independent := D.framing_independent
  plaque_immersion := D.plaque_immersion
  annular_periodic := D.annular_periodic
  strand_injective := D.strand_injective
  plaque_injective := D.plaque_injective
  strand_plaque := D.strand_plaque
  legs_attached := D.legs_attached
  strand_mem_openCube := D.strand_mem_openCube
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := by
    obtain ⟨top, a₀, ha₀, -, h2, h3⟩ := D.free_end b hb
    exact ⟨top, _, hfree top a₀ ha₀ b hb h3.1, rfl, h2, h3⟩

section

variable (D : Diagram A B) (κ : D.graph.Colouring C)
  (hcov : ∀ top : Bool, ∀ a ∈ (if top then B' else A').pts,
    ∃ a₀ ∈ (if top then B else A).pts, a₀.1 = a.1)
  (hfree : ∀ top : Bool, ∀ a₀ ∈ (if top then B else A).pts, ∀ b, D.graph.IsFree b →
    D.strand b.1 (level b.2) = (a₀.1.1, a₀.1.2, level top) →
    (a₀.1, a₀.2.1, κ.ribbon b.1, a₀.2.2.2) ∈ (if top then B' else A').pts)

/-- The recoloured diagram has the graph of the diagram. -/
@[simp]
theorem recolour_graph : (D.recolour κ hcov hfree).graph = D.graph := rfl

/-- The recoloured diagram has the new colouring. -/
@[simp]
theorem recolour_colouring : (D.recolour κ hcov hfree).colouring = κ := rfl

/-- The recoloured diagram has the ribbons of the diagram. -/
@[simp]
theorem recolour_strand : (D.recolour κ hcov hfree).strand = D.strand := rfl

/-- The recoloured diagram has the framings of the diagram. -/
@[simp]
theorem recolour_framing : (D.recolour κ hcov hfree).framing = D.framing := rfl

/-- The recoloured diagram has the squares of the diagram. -/
@[simp]
theorem recolour_plaque : (D.recolour κ hcov hfree).plaque = D.plaque := rfl

/-- A tail of a coupon of a diagram is a tail of that coupon in the recoloured diagram. -/
abbrev Tail.recolour {c : Fin D.graph.coupons} (T : D.Tail c) :
    (D.recolour κ hcov hfree).Tail c where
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
  lt_column := T.lt_column
  column_lt := T.column_lt
  chart_eq := T.chart_eq
  chart_foot := T.chart_foot
  foot_pos := T.foot_pos
  foot_lt := T.foot_lt
  chart_immersion := T.chart_immersion
  chart_mem_openCube := T.chart_mem_openCube

/-- A system of tails of a diagram is a system of tails of the recoloured diagram. -/
abbrev TailSystem.recolour (τ : D.TailSystem) : (D.recolour κ hcov hfree).TailSystem :=
  fun c => (τ c).recolour D κ hcov hfree

namespace TailSystem

variable (τ : D.TailSystem)

/-- The time by which a ribbon is prolonged beyond a base is the same in the recoloured
diagram. -/
theorem recolour_endLead (b : Fin D.graph.ribbons × Bool) :
    (τ.recolour D κ hcov hfree).endLead b = τ.endLead b := by
  cases h : D.graph.legOf b with
  | none =>
    rw [τ.endLead_of_none h]
    exact (τ.recolour D κ hcov hfree).endLead_of_none h
  | some ℓ =>
    obtain rfl := D.graph.legOf_eq_some_iff.1 h
    rw [τ.endLead_legEnd]
    exact (τ.recolour D κ hcov hfree).endLead_legEnd ℓ

/-- Whether a base is attached to a coupon is the same in the recoloured diagram. -/
theorem recolour_endOn (b : Fin D.graph.ribbons × Bool) :
    (τ.recolour D κ hcov hfree).endOn b = τ.endOn b := by
  cases h : D.graph.legOf b with
  | none =>
    rw [τ.endOn_of_none h]
    exact (τ.recolour D κ hcov hfree).endOn_of_none h
  | some ℓ =>
    obtain rfl := D.graph.legOf_eq_some_iff.1 h
    rw [τ.endOn_legEnd]
    exact (τ.recolour D κ hcov hfree).endOn_legEnd ℓ

/-- The continuation of a ribbon beyond a base is the same in the recoloured diagram. -/
theorem recolour_endCont (b : Fin D.graph.ribbons × Bool) :
    (τ.recolour D κ hcov hfree).endCont b = τ.endCont b := by
  cases h : D.graph.legOf b with
  | none => simp only [endCont, h]
  | some ℓ =>
    obtain rfl := D.graph.legOf_eq_some_iff.1 h
    rw [τ.endCont_legEnd]
    exact (τ.recolour D κ hcov hfree).endCont_legEnd ℓ

/-- The framing of the continuation of a ribbon beyond a base is the same in the recoloured
diagram. -/
theorem recolour_endFrame (b : Fin D.graph.ribbons × Bool) :
    (τ.recolour D κ hcov hfree).endFrame b = τ.endFrame b := by
  cases h : D.graph.legOf b with
  | none => simp only [endFrame, h]
  | some ℓ =>
    obtain rfl := D.graph.legOf_eq_some_iff.1 h
    rw [τ.endFrame_legEnd]
    exact (τ.recolour D κ hcov hfree).endFrame_legEnd ℓ

/-- **The cut ribbons of the recoloured diagram** are the cut ribbons of the diagram. -/
theorem recolour_cutStrand (δ : ℝ) :
    (τ.recolour D κ hcov hfree).cutStrand δ = τ.cutStrand δ := by
  funext r s
  simp only [cutStrand, cutPath, cutParam, recolour_endLead, recolour_endOn, recolour_endCont]

/-- The framings of the cut ribbons of the recoloured diagram are those of the diagram. -/
theorem recolour_cutFraming (δ : ℝ) :
    (τ.recolour D κ hcov hfree).cutFraming δ = τ.cutFraming δ := by
  funext r s
  simp only [cutFraming, cutFramePath, cutParam, recolour_endLead, recolour_endOn,
    recolour_endFrame]

/-- A system of tails that is clear for all narrower bands is so as a system of tails of the
recoloured diagram. -/
theorem recolour_isFanClear (h : τ.IsFanClear) : (τ.recolour D κ hcov hfree).IsFanClear :=
  ⟨h.1, h.2, h.3⟩

/-- A splicing width that is fine for a system of tails is fine for it as a system of tails of
the recoloured diagram. -/
theorem recolour_isFine {δ η : ℝ} (h : τ.IsFine δ η) :
    (τ.recolour D κ hcov hfree).IsFine δ η :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩

end TailSystem

end

end Diagram

end RibbonGraphB

end
