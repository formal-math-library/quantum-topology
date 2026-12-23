/-
The end pairs of a 1–4 move.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.FourMoves
import Canon.Lemmas.Topology.TetrahedralGluing.ReplacementLinks

/-!
# A 1–4 move and the links of the vertices

A 1–4 move adds one vertex and four edges at it, keeps the other vertices with their deficits, and
gives the new vertex a spherical link; these are the checks on the cones over the faces.
-/

open Equiv

namespace TetrahedralGluing

namespace Patch

/-- The end pairs of a 1–4 move: the new vertex is `none`, and `some (c, b)` is the new edge to
the corner `c`, pointing away from the new vertex when `b` is true. -/
def coneReplacement : Replacement tetrahedron coneTetrahedra (Option (Fin 4 × Bool)) where
  depth := 1
  fwd x :=
    (if x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 then 0 else if x.2.1 ≠ 1 ∧ x.2.2 ≠ 1 then 1 else 2, x.2)
  extra
    | none => (0, 0, 0)
    | some (c, true) => (c + 1, c + 1, c)
    | some (c, false) => (c + 1, c, c + 1)
  back y :=
    if y.2.1 = y.1 ∧ y.2.2 = y.1 then .inr none
    else if y.2.1 = y.1 then .inr (some (y.2.2, true))
    else if y.2.2 = y.1 then .inr (some (y.2.1, false))
    else .inl (0, y.2)
  merged := []
  fwd_inner := by decide +kernel
  fwd_port := by decide +kernel
  fwd_merged := by decide +kernel
  fwd_kind := by decide +kernel
  fwd_tail := by decide +kernel
  fwd_reverse := by decide +kernel
  extra_reverse := by decide +kernel
  back_inner := by decide +kernel
  back_port := by decide +kernel
  back_fwd := by decide +kernel
  back_extra := by decide +kernel
  fwd_back := by decide +kernel

/-- The labels for counting in a 1–4 move: the new vertex has no label. -/
def coneTally : Replacement.Tally coneReplacement where
  label d := if d.2 = d.1 then none else some (0, d.2)
  rep c := c
  tailLabel
    | some (c, false) => some (0, c)
    | _ => none
  label_near := by decide +kernel
  label_none := by decide +kernel
  rep_near := by decide +kernel
  tail_near := by decide +kernel
  tail_none := by decide +kernel

/-- A 1–4 move changes no old deficit. -/
theorem coneTally_surplus : ∀ r, coneTally.surplus r = 0 := by
  decide +kernel

end Patch

end TetrahedralGluing
