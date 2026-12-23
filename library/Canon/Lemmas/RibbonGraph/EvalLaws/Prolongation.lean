/-
Other smooth prolongations of the maps of a ribbon diagram, and the planar prolongation of a
diagram that lies in a plane of constant depth.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ImageFigure
import Canon.Lemmas.RibbonGraph.Straighten

/-!
# Prolongations of a ribbon diagram

A ribbon diagram consists of smooth maps of the line and of the plane, of which only the
restrictions to `[0, 1]` and to the unit square are seen in space. This file shows that the
maps may be replaced by any other smooth maps with the same restrictions, without changing the
figure of the diagram, and applies this to a diagram that lies in a plane `x = x₀` and is
framed by the depth direction: its maps may be taken in that plane for all parameters.

* `RibbonGraphB.Diagram.Prolongation`: other smooth prolongations of the curves, framings and
  squares of a diagram.
* `RibbonGraphB.Diagram.Prolongation.diagram`, `RibbonGraphB.Diagram.Prolongation.figure_diagram`:
  they form a diagram with the same figure.
* `RibbonGraphB.Diagram.IsPlanar`: the diagram lies in the plane `x = x₀` with framing
  `(1, 0, 0)`.
* `RibbonGraphB.Diagram.IsPlanar.flat`, `RibbonGraphB.Diagram.IsPlanar.figure_flat`: the diagram
  with the same figure whose curves and squares lie in that plane for all parameters, with
  constant framing.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- Other prolongations of the maps of a diagram: smooth curves, framings and squares that
agree with those of the diagram on `[0, 1]` and on the unit square, and are periodic on the
annuli. -/
structure Diagram.Prolongation (D : Diagram A B) where
  /-- The new curves. -/
  strand : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ
  /-- The new framings. -/
  framing : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ
  /-- The new squares. -/
  plaque : Fin D.graph.coupons → ℝ × ℝ → ℝ × ℝ × ℝ
  strand_contDiff : ∀ r, ContDiff ℝ ∞ (strand r)
  framing_contDiff : ∀ r, ContDiff ℝ ∞ (framing r)
  plaque_contDiff : ∀ c, ContDiff ℝ ∞ (plaque c)
  strand_eq : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, strand r s = D.strand r s
  framing_eq : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, framing r s = D.framing r s
  plaque_eq : ∀ c, ∀ q ∈ unitSquare, plaque c q = D.plaque c q
  periodic : ∀ r, D.graph.annular r = true →
    Function.Periodic (strand r) 1 ∧ Function.Periodic (framing r) 1

namespace Diagram.Prolongation

variable {D : Diagram A B} (P : D.Prolongation)

/-- On `[0, 1]`, ends included, the new curves have the velocities of the old ones. -/
theorem deriv_strand (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv (P.strand r) s = deriv (D.strand r) s :=
  deriv_eq_of_eqOn_Icc zero_lt_one
    ((P.strand_contDiff r).differentiable (by simp)).differentiableAt
    ((D.strand_contDiff r).differentiable (by simp)).differentiableAt
    (fun x hx => P.strand_eq r x hx) hs

/-- On the unit square, sides included, the new squares have the derivatives of the old
ones. -/
theorem fderiv_plaque (c : Fin D.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    fderiv ℝ (P.plaque c) q = fderiv ℝ (D.plaque c) q :=
  fderiv_eq_of_eqOn_unitSquare ((P.plaque_contDiff c).differentiable (by simp))
    ((D.plaque_contDiff c).differentiable (by simp)) (P.plaque_eq c) hq

/-- If a base of a ribbon of `D` is attached to a base of a coupon at a position `x` of `(0, 1)`,
then so are the new curve, framing and square of the prolongation `P`: the relation `IsLegAt` passes
from `D` to `P`. -/
theorem isLegAt {b : Fin D.graph.ribbons × Bool} {c : Fin D.graph.coupons} {top : Bool} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (h : IsLegAt (D.strand b.1) (D.framing b.1) (D.plaque c) b.2 top x) :
    IsLegAt (P.strand b.1) (P.framing b.1) (P.plaque c) b.2 top x := by
  have hq : (x, level top) ∈ unitSquare := mem_unitSquare_level hx top
  have hl : level b.2 ∈ Icc (0 : ℝ) 1 := level_mem b.2
  unfold IsLegAt at h ⊢
  rw [P.strand_eq b.1 _ hl, P.plaque_eq c _ hq, P.deriv_strand b.1 hl, P.fderiv_plaque c hq,
    P.framing_eq b.1 _ hl]
  exact h

/-- If the curve and the framing of a ribbon of `D` satisfy `IsVerticalEnd` at an end, then so do
the new curve and framing of the prolongation `P`. -/
theorem isVerticalEnd {r : Fin D.graph.ribbons} {e top : Bool} {p v : ℝ × ℝ}
    (h : IsVerticalEnd (D.strand r) (D.framing r) e top p v) :
    IsVerticalEnd (P.strand r) (P.framing r) e top p v := by
  have hl : level e ∈ Icc (0 : ℝ) 1 := level_mem e
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [P.strand_eq r _ hl, h1], by rw [P.framing_eq r _ hl, h2], ?_⟩
  filter_upwards [h3, self_mem_nhdsWithin] with s hs hsI
  rw [P.strand_eq r s hsI, P.framing_eq r s hsI, P.framing_eq r _ hl]
  exact hs

/-- The diagram with the new prolongations. -/
def diagram : Diagram A B where
  graph := D.graph
  colouring := D.colouring
  strand := P.strand
  framing := P.framing
  plaque := P.plaque
  boundary_covered top a ha := by
    obtain ⟨b, hb, hb'⟩ := D.boundary_covered top a ha
    exact ⟨b, hb, by rw [P.strand_eq b.1 _ (level_mem b.2), hb']⟩
  plaque_upward c q hq := by
    rw [P.fderiv_plaque c hq]
    exact D.plaque_upward c q hq
  strand_contDiff := P.strand_contDiff
  framing_contDiff := P.framing_contDiff
  plaque_contDiff := P.plaque_contDiff
  framing_independent r s hs := by
    rw [P.deriv_strand r hs, P.framing_eq r s hs]
    exact D.framing_independent r s hs
  plaque_immersion c q hq := by
    rw [P.fderiv_plaque c hq]
    exact D.plaque_immersion c q hq
  annular_periodic := P.periodic
  strand_injective r r' s s' hs hs' h := by
    rw [P.strand_eq r s hs, P.strand_eq r' s' hs'] at h
    exact D.strand_injective r r' s s' hs hs' h
  plaque_injective c c' q q' hq hq' h := by
    rw [P.plaque_eq c q hq, P.plaque_eq c' q' hq'] at h
    exact D.plaque_injective c c' q q' hq hq' h
  strand_plaque r c s q hs hq h := by
    rw [P.strand_eq r s hs, P.plaque_eq c q hq] at h
    exact D.strand_plaque r c s q hs hq h
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    exact ⟨h3.1, fun {b x} hbx => P.isLegAt (h2 x (List.of_mem_zip hbx).2) (h3.2 hbx)⟩
  strand_mem_openCube r s hs h := by
    rw [P.strand_eq r s hs]
    exact D.strand_mem_openCube r s hs h
  plaque_mem_openCube c q hq := by
    rw [P.plaque_eq c q hq]
    exact D.plaque_mem_openCube c q hq
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3⟩ := D.free_end b hb
    exact ⟨top, a, ha, h1, h2, P.isVerticalEnd h3⟩

/-- The diagram with the new prolongations has the figure of the old one. -/
theorem figure_diagram : P.diagram.figure = D.figure := by
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      show (P.strand r s, (a * outward (D.graph.dir r)) • deriv (P.strand r) s,
        b • P.framing r s + c • deriv (P.strand r) s, D.colouring.ribbon r) = _
      rw [P.strand_eq r s hs, P.framing_eq r s hs, P.deriv_strand r hs]
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      show _ = (P.strand r s, (a * outward (D.graph.dir r)) • deriv (P.strand r) s,
        b • P.framing r s + c • deriv (P.strand r) s, D.colouring.ribbon r)
      rw [P.strand_eq r s hs, P.framing_eq r s hs, P.deriv_strand r hs]
  · show (range fun c => (unitSquare.domRestrict (P.plaque c), Arrow.mk (D.colouring.coupon c))) =
      range fun c => (unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c))
    congr 1
    funext c
    refine Prod.ext ?_ rfl
    funext q
    exact P.plaque_eq c q q.2

end Diagram.Prolongation

/-- The diagram lies in the plane `x = x₀` and is framed by the depth direction: its ribbons and
coupons have first coordinate `x₀`, and the framing vectors of the ribbons are `(1, 0, 0)`. -/
structure Diagram.IsPlanar (D : Diagram A B) (x₀ : ℝ) : Prop where
  strand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).1 = x₀
  framing : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.framing r s = (1, 0, 0)
  plaque : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).1 = x₀

namespace Diagram.IsPlanar

variable {D : Diagram A B} {x₀ : ℝ} (h : D.IsPlanar x₀)

/-- The prolongations in the plane `x = x₀` of the maps of a diagram that lies in this plane:
the first coordinate is replaced by `x₀` and the framing by `(1, 0, 0)`, for all parameters. -/
def prolongation : D.Prolongation where
  strand r s := (x₀, (D.strand r s).2)
  framing _ _ := (1, 0, 0)
  plaque c q := (x₀, (D.plaque c q).2)
  strand_contDiff r := contDiff_const.prodMk (D.strand_contDiff r).snd
  framing_contDiff _ := contDiff_const
  plaque_contDiff c := contDiff_const.prodMk (D.plaque_contDiff c).snd
  strand_eq r s hs := Prod.ext (h.strand r s hs).symm rfl
  framing_eq r s hs := (h.framing r s hs).symm
  plaque_eq c q hq := Prod.ext (h.plaque c q hq).symm rfl
  periodic r hr := ⟨fun s => by
    show (x₀, (D.strand r (s + 1)).2) = (x₀, (D.strand r s).2)
    rw [(D.annular_periodic r hr).1 s], fun _ => rfl⟩

/-- The diagram in the plane `x = x₀`, for all parameters, with the figure of a diagram that
lies in this plane. -/
def flat : Diagram A B :=
  h.prolongation.diagram

/-- The flat diagram `h.flat` has the ribbon graph of `D`. -/
@[simp]
theorem flat_graph : h.flat.graph = D.graph :=
  rfl

/-- The flat diagram `h.flat` has the colouring of `D`. -/
@[simp]
theorem flat_colouring : h.flat.colouring = D.colouring :=
  rfl

/-- The curves of the flat diagram `h.flat` are those of `D` with the first coordinate replaced by
`x₀`, for all parameters. -/
@[simp]
theorem flat_strand (r : Fin D.graph.ribbons) (s : ℝ) :
    h.flat.strand r s = (x₀, (D.strand r s).2) :=
  rfl

/-- The framing vectors of the flat diagram `h.flat` are `(1, 0, 0)` for all parameters. -/
@[simp]
theorem flat_framing (r : Fin D.graph.ribbons) (s : ℝ) : h.flat.framing r s = (1, 0, 0) :=
  rfl

/-- The squares of the flat diagram `h.flat` are those of `D` with the first coordinate replaced by
`x₀`, for all parameters. -/
@[simp]
theorem flat_plaque (c : Fin D.graph.coupons) (q : ℝ × ℝ) :
    h.flat.plaque c q = (x₀, (D.plaque c q).2) :=
  rfl

/-- The planar prolongation of a planar diagram has the same figure. -/
theorem figure_flat : h.flat.figure = D.figure :=
  h.prolongation.figure_diagram

end Diagram.IsPlanar

end RibbonGraphB
