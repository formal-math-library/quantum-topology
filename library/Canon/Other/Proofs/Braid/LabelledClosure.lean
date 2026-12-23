import Canon.Other.Proofs.Braid.FramedClosure

/-!
# The labels of the components of a closed braid

Each position at the top of a braid lies on one component of the closure. A labelled closure is a
framed closure together with the map that takes every position to that component.
-/

namespace Canon

namespace BraidWord

variable {n : ℕ} (w : BraidWord n)

/-- For a placing `strand` of the crossings of the closed-up word on the link `L`, `f` takes each
position to the component of `L` that passes through it at the top of the word: that of the
strand entering the highest crossing in the position, or, if no letter moves the position, a
component without crossings, different positions getting different ones. -/
def LabelsPositions (L : Link)
    (strand : Fin w.closureDiagram.numCrossings × Bool → Fin L.numComponents × ℝ)
    (f : Fin n → Fin L.numComponents) : Prop :=
  (∀ (c : Fin w.length) (b : Bool),
    (∀ c' < c, ¬ w.Touches c' (w.slotPos (c, w.closureDiagram.inSlot c b))) →
      f (w.slotPos (c, w.closureDiagram.inSlot c b)) = (strand (c, b)).1) ∧
  Set.InjOn f {p | ∀ c, ¬ w.Touches c p} ∧
  ∀ p, (∀ c, ¬ w.Touches c p) → ∀ x, (strand x).1 ≠ f p

end BraidWord

namespace BraidGroup

/-- The framed link `F` is a closure of the braid `β`, and `f` takes each position to the
component of `F` on which the strand in that position at the top of the braid lies: a closed-up
word for `β` is drawn on a link with its blackboard framing, and an isotopy to `F` carries the
component through each top end to the component that `f` names.


-/
def IsLabelledClosure {n : ℕ} (β : BraidGroup n) (F : SpatialFramedLink)
    (f : Fin n → Fin F.numComponents) : Prop :=
  ∃ w : BraidWord n, ofWord w = β ∧ ∃ (L : Link) (h : L.IsGeneric)
    (strand : Fin w.closureDiagram.numCrossings × Bool → Fin L.numComponents × ℝ)
    (e : Fin L.numComponents ≃ Fin F.numComponents),
    w.closureDiagram.IsProjectionVia L strand ∧ w.LabelsPositions L strand (e.symm ∘ f) ∧
    (L.blackboard h.immersed).IsIsotopicVia F e

end BraidGroup

end Canon
