/-
The signed colours at the slots of a drawing and the figure of its level of coupons.
-/
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Closed.DrawnFigure
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Closed.Drawing

/-!
# The slots of a presentation in the box

Read along the page of the coupons a slot carries an arc or a component of the link.  In the box
the arcs run up and the components down.  On the level of the coupons the strands are straight
legs over their places, interrupted by the squares of the coupons.

## Main definitions

* `ShortProofs.SurgeryHQFT.slotLabel`: the arc or component at a slot.
* `ShortProofs.SurgeryHQFT.signedColour`: the colour and direction of a label in the box.
* `ShortProofs.SurgeryHQFT.levelFigure`: the figure of the level of the coupons.
-/

open CategoryTheory TensorCat DefectTQFT RibbonGraphB FieldTheoryResults.SurgeryHQFT Set

universe w w' v' v u v₁ u₁

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

/-- The arc or component at a slot, read in the row of the inputs. -/
def slotLabel (j : Fin Q.slots) : P.graph.Arc ⊕ Fin Q.components :=
  ((layerTop P.drawnInputs Q.shift Q.segments)[(j : ℕ)]'(j.isLt.trans_eq Q.length_eq.symm)).2

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [RightRigidCategory A]

/-- The signed colour of a label in the box: arcs run up, components of the link down. -/
def signedColour (γ : GraphColours P.graph A) (col : Fin Q.components → A) :
    P.graph.Arc ⊕ Fin Q.components → A × Bool :=
  Sum.elim (fun a => (γ.colour a, true)) fun c => (col c, false)

/-- The signed colours at the slots on the upper side of the word. -/
def slotColour (γ : GraphColours P.graph A) (col : Fin Q.components → A) (j : Fin Q.slots) :
    A × Bool :=
  signedColour Q γ col (slotLabel Q j)

/-- The signed colours at the slots on the lower side of the word. -/
def slotColourBelow (γ : GraphColours P.graph A) (col : Fin Q.components → A) (j : Fin Q.slots) :
    A × Bool :=
  slotColour Q γ col ((Braid.strandPerm Q.word).symm j)

/-- The straight ribbon over the place of a slot between two heights. -/
def legFigure (n : ℕ) (s t : ℝ) (a : A × Bool) (j : Fin n) : Figure A :=
  curveFigureOn (Icc s t) (fun h => ((drawnPlace n (j : ℕ)).1, (drawnPlace n (j : ℕ)).2, h))
    (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward a.2) a.1

/-- The square of a coupon in the box. -/
def levelSquare (c : Fin P.graph.coupons) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let p : ℝ := (P.firstSlot Q.segments c : ℝ) - 3 / 8
  let lo := (drawnPlace Q.slots (p : ℂ)).2
  let hi := (drawnPlace Q.slots ((p + ((P.graph.size c : ℝ) - 1 / 4) : ℝ) : ℂ)).2
  (1 / 2, lo + q.1 * (hi - lo), 1 / 6 + q.2 * (5 / 6 - 1 / 6))

/-- **The figure of the level of the coupons**: legs below and above the coupons, whole strands
at the slots without a coupon, and the squares. -/
def levelFigure (γ : GraphColours P.graph A) (col : Fin Q.components → A) : Figure A :=
  ((⨆ j, legFigure Q.slots 0 (1 / 6) (slotColour Q γ col j) j) ⊔
      (⨆ j, legFigure Q.slots (5 / 6) 1 (slotColourBelow Q γ col j) j) ⊔
    ⨆ j : {j : Fin Q.slots // ∀ a, Q.slot a ≠ j},
      legFigure Q.slots (1 / 6) (5 / 6) (slotColour Q γ col j.1) j.1) ⊔
    (∅, range fun c => (unitSquare.domRestrict (levelSquare Q c), Arrow.mk (γ.hom c)))

end ShortProofs.SurgeryHQFT

end
