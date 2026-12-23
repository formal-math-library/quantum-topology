import Canon.Other.Proofs.Knot.Link.Basic
import Mathlib.Data.Finset.Sort

/-!
# Sublinks

A set of components of a link is a link, its components numbered in increasing order.
-/

noncomputable section

namespace Canon

/-- The sublink of the components in `C`, numbered in increasing order and each with its own
direction. -/
def Link.sublink (L : Link) (C : Finset (Fin L.numComponents)) : Link where
  numComponents := C.card
  curve i := L.curve (C.orderEmbOfFin rfl i)
  smooth _ := L.smooth _
  periodic _ := L.periodic _
  deriv_ne_zero _ := L.deriv_ne_zero _
  eq_imp _ _ s t h :=
    ⟨(C.orderEmbOfFin rfl).injective (L.eq_imp _ _ s t h).1, (L.eq_imp _ _ s t h).2⟩

end Canon

end
