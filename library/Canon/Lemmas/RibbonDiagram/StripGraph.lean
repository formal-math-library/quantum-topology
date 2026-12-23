/-
Coloured ribbon graphs in the strip between two planes, after Turaev, Quantum invariants of knots
and 3-manifolds, Section I.2, as recalled by Blanchet, Costantino, Geer and Patureau-Mirand.
-/
import Canon.RibbonGraph.Deformation

/-!
# Coloured ribbon graphs in `ℝ² × [0, 1]`

A coloured ribbon graph in the strip `ℝ² × [0, 1]` is a coloured ribbon graph embedded there, whose
coupons may lie in any position.  An isotopy moves it through such graphs, with its ends on the two
planes fixed.  The ribbon diagrams over the square (`RibbonGraphB.Diagram`) are the graphs inside
the unit cube on whose coupons the height grows from the bottom base to the top base.

## Main definitions

* `RibbonGraphB.StripGraph`: coloured ribbon graphs in the strip, with given ends.
* `RibbonGraphB.StripGraph.figure`: the image of such a graph in space, with its structure.
* `RibbonGraphB.StripGraph.IsIsotopic`: isotopy of these graphs.
* `RibbonGraphB.Diagram.toStripGraph`: a ribbon diagram over the square as a graph in the strip.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A **`C`-coloured ribbon graph in the strip** `ℝ² × [0, 1]`, with the ends `A` on the plane
`ℝ² × {0}` and the ends `B` on the plane `ℝ² × {1}`: a `C`-coloured ribbon graph, made of bands,
annuli and coupons, that is embedded in the strip.  A band or an annulus is recorded by its core, a
smooth curve, with a framing, a smooth vector field along it that is nowhere tangent to it; a coupon
is a smoothly embedded square, in any position.

* Distinct parameters give distinct points, except the two ends of an annulus. A ribbon meets a
  coupon only where a base of it is attached to a base of the coupon; the attached bases sit
  along that base in the order of `legs`, each as in `RibbonGraphB.IsLegAt`.
* The free bases lie on the two planes, exactly at the points of `A` and `B`, each with the colour,
  framing and direction of its point, and near them the ribbon is vertical; all else lies between
  the two planes.

See more: bcgp-non-semisimple-tqft p.7
See more: costantino-geer-patureau-surgery-non-semisimple p.22
See more: standard textbooks
Convention: a ribbon is its core curve with normals to the band on its front side, continuing a coupon's front; maps are restrictions of smooth maps of the line or plane; near a free base a ribbon is vertical, and its point is + when it points up; at a coupon a ribbon counts as its colour when it points up there and as the right dual otherwise. -/
structure StripGraph (A B : Boundary C) where
  /-- The ribbon graph that is embedded. -/
  graph : RibbonGraphB
  /-- Its colouring. -/
  colouring : graph.Colouring C
  /-- The core curves of the ribbons. -/
  strand (r : Fin graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ
  /-- The framing vectors along the ribbons. -/
  framing (r : Fin graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ
  /-- The squares of the coupons. -/
  plaque (c : Fin graph.coupons) (q : ℝ × ℝ) : ℝ × ℝ × ℝ
  boundary_covered : ∀ top, ∀ a ∈ (if top then B else A).pts, ∃ b : Fin graph.ribbons × Bool,
    graph.IsFree b ∧ strand b.1 (level b.2) = (a.1.1, a.1.2, level top)
  strand_contDiff (r : Fin graph.ribbons) : ContDiff ℝ ∞ (strand r)
  framing_contDiff (r : Fin graph.ribbons) : ContDiff ℝ ∞ (framing r)
  plaque_contDiff (c : Fin graph.coupons) : ContDiff ℝ ∞ (plaque c)
  framing_independent (r : Fin graph.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (strand r) s, framing r s]
  plaque_immersion (c : Fin graph.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    Function.Injective (fderiv ℝ (plaque c) q)
  annular_periodic (r : Fin graph.ribbons) (hr : graph.annular r = true) :
    Function.Periodic (strand r) 1 ∧ Function.Periodic (framing r) 1
  strand_injective (r r' : Fin graph.ribbons) (s s' : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : strand r s = strand r' s') :
    r = r' ∧ (s = s' ∨ graph.annular r = true ∧ |s - s'| = 1)
  plaque_injective (c c' : Fin graph.coupons) (q q' : ℝ × ℝ) (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : plaque c q = plaque c' q') : c = c' ∧ q = q'
  strand_plaque (r : Fin graph.ribbons) (c : Fin graph.coupons) (s : ℝ) (q : ℝ × ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare) (h : strand r s = plaque c q) :
    ∃ e top, (r, e) ∈ graph.legs c top ∧ s = level e ∧ q.2 = level top
  legs_attached (c : Fin graph.coupons) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b x => IsLegAt (strand b.1) (framing b.1) (plaque c) b.2 top x)
        (graph.legs c top) xs
  strand_height (r : Fin graph.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ e, graph.IsFree (r, e) → s ≠ level e) : (strand r s).2.2 ∈ Ioo (0 : ℝ) 1
  plaque_height (c : Fin graph.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    (plaque c q).2.2 ∈ Ioo (0 : ℝ) 1
  free_end (b : Fin graph.ribbons × Bool) (hb : graph.IsFree b) :
    ∃ top, ∃ a ∈ (if top then B else A).pts, colouring.ribbon b.1 = a.2.2.1 ∧
      a.2.2.2 = graph.upward b top ∧ IsVerticalEnd (strand b.1) (framing b.1) b.2 top a.1 a.2.1

namespace StripGraph

variable {A B : Boundary C}

/-- What a ribbon graph in the strip consists of, without the conditions: its coloured ribbon graph,
the curves and framings of its ribbons and the squares of its coupons. -/
def data (E : StripGraph A B) : Σ Γ : RibbonGraphB, Γ.Colouring C ×
    (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
      (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ) :=
  ⟨E.graph, E.colouring, E.strand, E.framing, E.plaque⟩

/-- The figure of a ribbon graph in the strip: the points of its ribbons with their colours, tangent
directions and framing directions, and its coupons as coloured squares, as for
`RibbonGraphB.Diagram.figure`.  Two graphs have the same figure when they differ by a renumbering of
the ribbons and coupons and by changes of parametrisation of the ribbons that keep their
directions. -/
def figure (E : StripGraph A B) : Figure C :=
  ({z | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = (E.strand r s, (a * outward (E.graph.dir r)) • deriv (E.strand r) s,
        b • E.framing r s + c • deriv (E.strand r) s, E.colouring.ribbon r)},
    range fun c => (unitSquare.domRestrict (E.plaque c), Arrow.mk (E.colouring.coupon c)))

/-- The ribbon graph `E'` is reached from the ribbon graph `E` by one smooth isotopy: there are
curves `γ`, framings `ν` and squares `κ` on the coloured graph of `E`, smooth jointly in a time
`t ∈ [0, 1]` and the parameter, that form at every time a ribbon graph in the strip with the same
ends, that of `E` at the time `0` and that of `E'` at the time `1`. -/
def IsIsotopyStep (E E' : StripGraph A B) : Prop :=
  ∃ (γ ν : Fin E.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ)
    (κ : Fin E.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
    (∀ r, ContDiffOn ℝ ∞ (γ r) (Icc (0 : ℝ) 1 ×ˢ univ)) ∧
      (∀ r, ContDiffOn ℝ ∞ (ν r) (Icc (0 : ℝ) 1 ×ˢ univ)) ∧
      (∀ c, ContDiffOn ℝ ∞ (κ c) (Icc (0 : ℝ) 1 ×ˢ univ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ S : StripGraph A B, S.data = ⟨E.graph, E.colouring,
        fun r s => γ r (t, s), fun r s => ν r (t, s), fun c q => κ c (t, q)⟩) ∧
      E.data = ⟨E.graph, E.colouring,
        fun r s => γ r (0, s), fun r s => ν r (0, s), fun c q => κ c (0, q)⟩ ∧
      E'.data = ⟨E.graph, E.colouring,
        fun r s => γ r (1, s), fun r s => ν r (1, s), fun c q => κ c (1, q)⟩

/-- Two `C`-coloured ribbon graphs in `ℝ² × [0, 1]` with the same ends are **isotopic**: finitely
many steps lead from the one to the other, each a smooth isotopy through ribbon graphs in the strip
with these ends, run forwards or backwards, or another numbering and parametrisation of the same
graph.  Other parameters on its coupons give an isotopic graph too
(`RibbonGraphB.StripGraph.isIsotopic_of_forgetParameters_eq`).

See more: bcgp-non-semisimple-tqft p.7 -/
def IsIsotopic (E E' : StripGraph A B) : Prop :=
  Relation.EqvGen (fun E E' : StripGraph A B => E.figure = E'.figure ∨ E.IsIsotopyStep E') E E'

end StripGraph

namespace Diagram

variable {A B : Boundary C}

/-- A ribbon diagram over the square is a ribbon graph in the strip. -/
def toStripGraph (D : Diagram A B) : StripGraph A B where
  graph := D.graph
  colouring := D.colouring
  strand := D.strand
  framing := D.framing
  plaque := D.plaque
  boundary_covered := D.boundary_covered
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
  strand_height r s hs h := (D.strand_mem_openCube r s hs h).2
  plaque_height c q hq := (D.plaque_mem_openCube c q hq).2
  free_end := D.free_end

/-- A ribbon diagram and its ribbon graph in the strip have the same figure. -/
theorem figure_toStripGraph (D : Diagram A B) : D.toStripGraph.figure = D.figure :=
  rfl

/-- Ribbon diagrams over the square that can be deformed into each other are isotopic in the
strip. -/
theorem IsDeformableTo.isIsotopic_toStripGraph {D D' : Diagram A B} (h : D.IsDeformableTo D') :
    D.toStripGraph.IsIsotopic D'.toStripGraph := by
  induction h with
  | rel D D' h =>
    refine .rel _ _ (h.imp id ?_)
    rintro ⟨γ, ν, κ, hγ, hν, hκ, hS, h₀, h₁⟩
    refine ⟨γ, ν, κ, hγ, hν, hκ, fun t ht => ?_, h₀, h₁⟩
    obtain ⟨S, hS⟩ := hS t ht
    exact ⟨S.toStripGraph, hS⟩
  | refl D => exact .refl _
  | symm D D' _ h => exact .symm _ _ h
  | trans D D' D'' _ _ h h' => exact .trans _ _ _ h h'

end Diagram

end RibbonGraphB

end
