/-
The blocks of the tetrahedra in the chain mail of a triangulation are tetrahedral tangles.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.SlicedTangle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Block
import Canon.Published3.Tangle.TetrahedralTangle

/-!
# The tangle of a tetrahedron

The proofs have one block of the chain mail for positively and one for negatively oriented
tetrahedra.  Both are the tetrahedral tangle, with the colours of the six edges and with the
directions that the order of the vertices gives them.
-/

namespace Published3.Links.TetrahedralTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The block of a positively oriented tetrahedron is a tetrahedral tangle. -/
theorem slicedTangleEquiv_positiveBlock (a b c d e f : κ) :
    slicedTangleEquiv (Canon.ChainMail.positiveBlock (Coupon := Coupon) a b c d e f) =
      SlicedTangle.tetrahedral (e, true) (a, true) (f, false) (b, false) (d, false) (c, false) :=
  rfl

/-- The block of a negatively oriented tetrahedron is a tetrahedral tangle. -/
theorem slicedTangleEquiv_negativeBlock (a b c d e f : κ) :
    slicedTangleEquiv (Canon.ChainMail.negativeBlock (Coupon := Coupon) a b c d e f) =
      SlicedTangle.tetrahedral (f, true) (a, false) (e, false) (c, false) (d, false) (b, false) :=
  rfl

end Published3.Links.TetrahedralTangle
