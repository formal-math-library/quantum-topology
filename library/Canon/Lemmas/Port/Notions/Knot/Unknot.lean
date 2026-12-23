import Canon.Lemmas.Port.Notions.Knot.Link.Basic

/-!
# The standard unknot

The round circle, as an oriented knot.
-/

noncomputable section

namespace Port

/-- The standard unknot: the unit circle about the origin in the horizontal plane, run once
anticlockwise.

-/
def Knot.unknot : Knot := ⟨Link.unlink 1, rfl⟩

end Port

end
