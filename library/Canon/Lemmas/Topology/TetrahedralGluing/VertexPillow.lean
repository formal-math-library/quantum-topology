/-
Two tetrahedra around a common corner.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Surgery

/-!
# The pillow at a vertex

Two tetrahedra are glued by the identity of the labels along their three faces at the corner `3`,
so the link of that corner is a sphere of two triangles.
-/

open Equiv

namespace TetrahedralGluing.Patch

/-- Two tetrahedra glued along the faces `0`, `1`, `2`, with the face `3` of the `i`th at the
port `i`. -/
def vertexPillow : Patch (Fin 2) (Fin 2) where
  partner
    | .inl (i, a) => if a = 3 then .inr i else .inl (1 - i, a)
    | .inr i => .inl (i, 3)
  map _ := 1
  partner_partner := by decide +kernel
  partner_ne := by decide +kernel
  map_self := by decide +kernel
  map_partner _ := inv_one.symm
  isLeft_port _ := rfl

end TetrahedralGluing.Patch
