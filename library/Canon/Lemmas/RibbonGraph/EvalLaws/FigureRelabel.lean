/-
A ribbon diagram relabelled into the graph of a diagram with the same figure.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureCorrespondence
import Canon.Lemmas.RibbonGraph.EvalLaws.Relabel

/-!
# Relabelling a diagram into the graph of a diagram with the same figure

Two ribbon diagrams `W` and `X` without annuli that have one figure differ by a relabelling and
by the parametrisation: `W`, relabelled into the graph and the colouring of `X`
(`RibbonGraphB.Diagram.relabelOfFigureEq`), has the ribbons of `X` as sets, with the same ends,
and the coupons of `X` on the unit square.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {W X : Diagram A B}

/-- The relabelling of a diagram without annuli into the graph and the colouring of a diagram
with the same figure: the correspondences of the ribbons and of the coupons, with the ribbons
that the second diagram runs the other way. -/
def relabellingOfFigureEq (h : W.figure = X.figure) (hann : ∀ r, W.graph.annular r = false) :
    W.Relabelling X.graph X.colouring where
  ribbon := ribbonEquiv h
  coupon := couponEquiv h
  flip := flipped h
  annular := annular_ribbonEquiv h
  dir r := dir_ribbonEquiv h (hann r)
  legs c top := legs_couponEquiv h c top
  colour_ribbon := ribbon_ribbonEquiv h
  colour_coupon := arrow_couponEquiv h

/-- A diagram without annuli relabelled into the graph and the colouring of a diagram with the
same figure. -/
@[reducible]
def relabelOfFigureEq (h : W.figure = X.figure) (hann : ∀ r, W.graph.annular r = false) :
    Diagram A B :=
  W.relabel (relabellingOfFigureEq h hann)

/-- The relabelled diagram has the figure of both diagrams. -/
theorem figure_relabelOfFigureEq (h : W.figure = X.figure)
    (hann : ∀ r, W.graph.annular r = false) : (relabelOfFigureEq h hann).figure = X.figure :=
  (figure_relabel _).trans h

/-- The ends of the ribbons of the relabelled diagram are the ends of the ribbons of the second
diagram. -/
theorem relabelOfFigureEq_strand_level (h : W.figure = X.figure)
    (hann : ∀ r, W.graph.annular r = false) (r : Fin X.graph.ribbons) (e : Bool) :
    (relabelOfFigureEq h hann).strand r (level e) = X.strand r (level e) := by
  obtain ⟨r, rfl⟩ := (ribbonEquiv h).surjective r
  have h1 := strand_baseMap h (b := (r, xor e (flipped h r))) (hann r)
  have h2 : (relabelOfFigureEq h hann).strand (ribbonEquiv h r) (level e) =
      W.strand r (flipParam (flipped h r) (level e)) :=
    congrFun (relabel_strand_ribbon (relabellingOfFigureEq h hann) r) (level e)
  rw [h2]
  simp only [baseMap] at h1
  rw [show xor (xor e (flipped h r)) (flipped h r) = e by
    cases e <;> cases flipped h r <;> rfl] at h1
  rw [h1]
  cases e <;> cases flipped h r <;> simp [level]

/-- The coupons of the relabelled diagram are the coupons of the second diagram on the unit
square. -/
theorem relabelOfFigureEq_plaque (h : W.figure = X.figure)
    (hann : ∀ r, W.graph.annular r = false) (c : Fin X.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : (relabelOfFigureEq h hann).plaque c q = X.plaque c q := by
  obtain ⟨c, rfl⟩ := (couponEquiv h).surjective c
  rw [plaque_couponEquiv h c hq]
  exact congrFun (relabel_plaque_coupon (relabellingOfFigureEq h hann) c) q

end Diagram

end RibbonGraphB
