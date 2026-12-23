import Canon.Other.Proofs.Braid.Closure
import Canon.Other.Proofs.Knot.Framed.Blackboard

/-!
# The framed closure of a braid

The closed-up diagram of a braid word has a blackboard framing, so it gives a framed link.
-/

namespace Canon

namespace BraidGroup

/-- The framed link `F` is a closure of the braid `β`: for some word that spells `β`, the
closed-up diagram represents `F` with its blackboard framing. Framed links are oriented and are
taken up to isotopy of framed links.


-/
def IsFramedClosure {n : ℕ} (β : BraidGroup n) (F : SpatialFramedLink) : Prop :=
  ∃ w : BraidWord n, ofWord w = β ∧ w.closureDiagram.RepresentsFramed F

end BraidGroup

end Canon
