/-
The end pairs of a 2–3 move.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Bipyramid
import Canon.Lemmas.Topology.TetrahedralGluing.ReplacementLinks

/-!
# A 2–3 move and the links of the vertices

A 2–3 move keeps the vertices with their deficits, adds one edge and creates no reversed edge;
these are the checks on the bipyramid.
-/

open Equiv

namespace TetrahedralGluing

namespace Patch

/-- The label of a corner of the tetrahedron `i` of the two in the tetrahedron `k` of the three. -/
def bipyramidLabel (i : Fin 2) (k : Fin 3) (c : Fin 4) : Fin 4 :=
  if c = 3 then (if i = 0 then 3 else k.castSucc) else c

/-- The end pairs of a 2–3 move: the axis is the new edge. -/
def bipyramidReplacement : Replacement twoBipyramid threeBipyramid (Fin 2) where
  depth := 1
  fwd x :=
    let k : Fin 3 := if x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 then 0 else if x.2.1 ≠ 1 ∧ x.2.2 ≠ 1 then 1 else 2
    (k, bipyramidLabel x.1 k x.2.1, bipyramidLabel x.1 k x.2.2)
  extra := ![(0, 3, 0), (0, 0, 3)]
  back y :=
    let k := y.1.castSucc
    if y.2.1 = 3 ∧ y.2.2 = k then .inr 0
    else if y.2.1 = k ∧ y.2.2 = 3 then .inr 1
    else if y.2.1 = 3 ∨ y.2.2 = 3 then .inl (0, y.2.1, y.2.2)
    else if y.2.1 = k ∨ y.2.2 = k then
      .inl (1, (if y.2.1 = k then 3 else y.2.1), (if y.2.2 = k then 3 else y.2.2))
    else .inl (0, y.2.1, y.2.2)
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

/-- The labels for counting in a 2–3 move: common corners are counted in the first of the two
tetrahedra. -/
def bipyramidTally : Replacement.Tally bipyramidReplacement where
  label d :=
    if d.2 = 3 then some (0, 3) else if d.2 = d.1.castSucc then some (1, 3) else some (0, d.2)
  rep c := if c.2 = 3 then c else (0, c.2)
  tailLabel := ![some (0, 3), some (1, 3)]
  label_near := by decide +kernel
  label_none := by decide +kernel
  rep_near := by decide +kernel
  tail_near := by decide +kernel
  tail_none := by decide +kernel

/-- A 2–3 move changes no deficit. -/
theorem bipyramidTally_surplus : ∀ r, bipyramidTally.surplus r = 0 := by
  decide +kernel

/-- A 2–3 move creates and removes no reversed edge. -/
theorem bipyramid_hasNoReversedEdge_iff {τ : Type} (C : Context τ (Fin 2 × Fin 3)) :
    (threeBipyramid.assemble C).HasNoReversedEdge ↔
      (twoBipyramid.assemble C).HasNoReversedEdge :=
  bipyramidReplacement.hasNoReversedEdge_iff C

end Patch

end TetrahedralGluing
