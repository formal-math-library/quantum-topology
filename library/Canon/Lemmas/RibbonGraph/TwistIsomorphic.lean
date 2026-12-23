/-
The linking integral of a single ribbon over the centre of the square is invariant under
isomorphism of ribbon diagrams, so a full turn cannot be undone.
-/
import Canon.Lemmas.RibbonGraph.TwistRibbon

/-!
# The twist of a single ribbon under isomorphism

For diagrams between the object with one point at the centre of the square and itself, the
linking integral of the ribbon with its push-offs along the framing (`RibbonGraphB.Twist.HasTwist`)
is the same for isomorphic diagrams. The vertical ribbon has the value `0` and the ribbon twisted
by a full turn the value `4π`, so the two are not isomorphic.

## Main results

* `RibbonGraphB.Twist.hasTwist_iff_of_isomorphic`: isomorphic diagrams have the same values.
* `RibbonGraphB.Twist.not_isomorphic_of_figure_eq_tubeFigure_fullTurn`: a diagram with the figure
  of the full turn is not isomorphic to a diagram of vertical ribbons.
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Twist

/-- Isomorphic diagrams between the object with one point at the centre of the square and
itself have the same linking integrals of the ribbon with its push-offs. -/
theorem hasTwist_iff_of_isomorphic {X : C} {d : Bool} {A : Boundary C}
    (hA : A.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) {D D' : Diagram A A} (h : D.Isomorphic D')
    (L : ℝ) : HasTwist D.figure L ↔ HasTwist D'.figure L := by
  have hc : ∀ a ∈ A.pts, a.1 = (1 / 2, 1 / 2) := by
    intro a ha
    rw [hA] at ha
    rw [ha]
  induction h generalizing L with
  | rel D D' h =>
    obtain ⟨H, h⟩ | ⟨E, E', hE, h, hE'⟩ := h
    · refine ⟨hasTwist_of_isIsotopy hc hc h, fun hL => ?_⟩
      obtain ⟨L', hL'⟩ := exists_hasTwist_of_isIsotopy hA hA h hL
      rw [hasTwist_unique (hasTwist_of_isIsotopy hc hc h hL') hL] at hL'
      exact hL'
    · rw [← hE, ← hE']
      exact hasTwist_iff_of_isDeformationStep hA hA h L
  | refl D => exact Iff.rfl
  | symm D D' _ ih => exact (ih L).symm
  | trans D D' D'' _ _ ih ih' => exact (ih L).trans (ih' L)

/-- A full turn cannot be undone: over the object with one point at the centre of the square,
a diagram with the figure of the full turn is not isomorphic to a diagram of vertical
ribbons. -/
theorem not_isomorphic_of_figure_eq_tubeFigure_fullTurn {X : C} {d : Bool} {A : Boundary C}
    (hA : A.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) {T E : Diagram A A}
    (hT : T.figure = A.tubeFigure Block.fullTurn) (hE : E.IsVertical) : ¬ T.Isomorphic E := by
  intro h
  have h1 : HasTwist E.figure (4 * Real.pi) := by
    rw [← hasTwist_iff_of_isomorphic hA h, hT]
    exact hasTwist_fullTurn hA
  have h2 : HasTwist E.figure 0 := by
    rw [show E.figure = A.cylinder from hE]
    exact hasTwist_cylinder hA
  have h3 := hasTwist_unique h1 h2
  linarith [Real.pi_pos]

end Twist

end RibbonGraphB
