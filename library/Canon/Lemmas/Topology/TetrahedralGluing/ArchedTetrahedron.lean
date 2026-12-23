/-
A tetrahedron with an arch between two of its corners.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Surgery

/-!
# An arch inside a tetrahedron

A tetrahedron is replaced by three: two copies with corresponding labels, which share its four
faces, glued directly along one face pair by the exchange of `0` and `1` and along the other
through a tetrahedron whose faces `0` and `1` are folded together.  The vertices at the corners
`0` and `1` become one, and no two edges of the boundary are identified.
-/

open Equiv

namespace TetrahedralGluing.Patch

/-- Three tetrahedra with the four ports of one, joining its corners `0` and `1`. -/
def archedTetrahedron : Patch (Fin 3) (Fin 4) where
  partner
    | .inl (k, a) => ![![.inr 0, .inl (2, 0), .inr 2, .inl (1, 3)],
        ![.inl (1, 1), .inl (1, 0), .inl (2, 2), .inl (0, 3)],
        ![.inl (0, 1), .inr 1, .inl (1, 2), .inr 3]] k a
    | .inr i => .inl (if i = 0 ∨ i = 2 then 0 else 2, i)
  map
    | .inl (k, a) => ![![swap 0 3, swap 0 1, swap 2 3, 1], ![swap 0 1, swap 0 1, 1, 1],
        ![swap 0 1, swap 1 3, 1, 1]] k a
    | .inr i => swap i 3
  partner_partner := by decide +kernel
  partner_ne := by decide +kernel
  map_self := by decide +kernel
  map_partner := by decide +kernel
  isLeft_port _ := rfl

end TetrahedralGluing.Patch
