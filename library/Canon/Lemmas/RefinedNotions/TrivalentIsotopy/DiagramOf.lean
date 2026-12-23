/-
The Gauss diagrams of framed trivalent tangles in the cube.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Drawn
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.FramedGraph
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.ReadValid
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.WFoam.SKTG.Plane.Moves

/-!
# The Gauss diagrams of framed trivalent tangles

A framed trivalent tangle in the cube is isotopic to one that is drawn by a sliced picture. The
Gauss diagrams of the tangle are those of its pictures. Both ends of a tangle with two ends lie at
the top of the cube; an end at the bottom is bent up.

## Main definitions

The names are in the namespace `RefinedNotions.TrivalentIsotopy`.

* `IsEnds`: the upper ends of a tangle with one or two ends.
* `IsRewritten`: Gauss diagrams that describe the same diagram in the plane.
* `IsDiagramOf`: the Gauss diagrams of a tangle.
-/

open CategoryTheory MonoidalCategory Published3 RibbonDiagramB RibbonGraphB WFoamB.SKTG

namespace RefinedNotions.TrivalentIsotopy

/-- The upper ends of a tangle with one or two ends. -/
def IsEnds (t : List (TangleEnd Label)) : Prop :=
  (t.length = 1 ∨ t.length = 2) ∧ ∀ a ∈ t, a.1 = .edge

/-- The Gauss diagrams `d` and `d'` describe the same diagram in the plane: they differ in the order
of the edges, in the points where the closed components start and in the numbers of the
crossings. -/
def IsRewritten (d d' : WFoamB.Diagram Bool) : Prop :=
  Relation.ReflTransGen (fun d d' => Relisted d d' ∨ WFoamB.Renumber d d') d d'

/-- **`d` is a Gauss diagram of the framed trivalent tangle `G`**: the tangle is isotopic to one
that is drawn by a numbered picture, and `d` is the Gauss diagram of this picture. -/
def IsDiagramOf {t : List (TangleEnd Label)} (d : WFoamB.Diagram Bool)
    (G : FramedGraph (boundary (row [])) (boundary (row t))) : Prop :=
  ∃ (D : Diagram (boundary (row [])) (boundary (row t))) (w : Picture [] t),
    G.IsIsotopic (.ofDiagram D) ∧ IsDrawnBy D w ∧ IsNumbered w ∧ IsRewritten (gauss w) d

/-- Diagrams that describe the same diagram in the plane are joined by any moves among which are
those that write a diagram differently. -/
theorem IsRewritten.eqvGen {r : WFoamB.Diagram Bool → WFoamB.Diagram Bool → Prop}
    (hr : ∀ d d', IsDiagram d → IsDiagram d' → Relisted d d' ∨ WFoamB.Renumber d d' → r d d')
    {d d' : WFoamB.Diagram Bool} (h : IsRewritten d d') (hd : IsDiagram d) :
    IsDiagram d' ∧ Relation.EqvGen r d d' := by
  induction h with
  | refl => exact ⟨hd, .refl _⟩
  | tail _ h ih =>
    have h' : IsDiagram _ := h.elim ih.1.relisted ih.1.renumber
    exact ⟨h', ih.2.trans _ _ _ (.rel _ _ (hr _ _ ih.1 h' h))⟩

/-- A diagram that describes the same diagram in the plane is isotopic. -/
theorem IsRewritten.isotopic {d d' : WFoamB.Diagram Bool} (h : IsRewritten d d')
    (hd : IsDiagram d) : IsDiagram d' ∧ Isotopic d d' :=
  h.eqvGen (fun _ _ h h' h'' => ⟨h, h', h''.imp_right Or.inl⟩) hd

/-- Every picture draws a tangle in the cube. -/
theorem exists_isDrawnBy {s t : List (TangleEnd Label)} (w : Picture s t) :
    ∃ D, IsDrawnBy D w := by
  have h := isPath_mapCoupons (bot' := GraphSlices.Coupon.bot) (top' := GraphSlices.Coupon.top)
    (g := Vertex.coupon) w.2 fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨T, hT⟩ := GraphSlices.exists_isSliced _ (X := row s) (Y := row t)
    (by rwa [GraphSlices.ends_row, GraphSlices.ends_row])
  obtain ⟨E, hE⟩ := T.isDrawn
  exact ⟨E, T, E, hT, hE, .refl _⟩

end RefinedNotions.TrivalentIsotopy
