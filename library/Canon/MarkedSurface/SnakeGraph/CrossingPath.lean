/-
The crossings of oriented arcs with an ideal triangulation.
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.BoundarySegment
import Canon.Lemmas.FurtherTheory.MarkedSurface.TriangleCurve

/-!
# The crossings of an arc

An ideal triangulation has a labelling `side : F → Fin 3 → ι ⊕ E`, which gives each triangle three
sides, numbered counterclockwise, on arcs labelled in `ι` or boundary segments labelled in `E`. An
oriented arc across the triangulation leaves each of its triangles through a side on an arc and
enters the next through another side on the same arc.

## Main definitions

* `MarkedSurface.recordedArcs`: the oriented arcs that run through given triangles and sides.
* `MarkedSurface.CrossingPath side d`: the `d` crossings of an oriented arc.
-/

open Set Surface

namespace MarkedSurface

variable {F ι E : Type*} {d : ℕ}

/-- The *oriented arcs with given crossings*, in the surface glued from the triangles. Such an arc
`γ` runs from a vertex of the triangle `face 0`, at the time `0`, to a vertex of `face d`, at the
time `d + 1`; the vertices are no points of the surface. Between the times `j` and `j + 1` it is
inside `face j`. At the time `j + 1` it leaves `face j` by the side `exit j` and enters
`face (j + 1)` by the side `entry j`. The path `x j` in the closed triangle is its piece in
`face j`. No crossing is superfluous: both ends of a piece are on one side only if nothing is
crossed, and then they are different vertices. -/
def recordedArcs (side : F → Fin 3 → E) (face : Fin (d + 1) → F) (exit entry : Fin d → Fin 3) :
    Set C(Ioo (0 : ℝ) (d + 1), IdealRealization side) :=
  {γ | ∃ x : Fin (d + 1) → C(unitInterval, stdSimplex ℝ (Fin 3)),
    (∃ i, (x 0 0).1 i = 1) ∧ (∃ i, (x (Fin.last d) 1).1 i = 1) ∧
    (∀ j : Fin d, (x j.castSucc 1).1 (exit j + 2) = 0 ∧ (x j.succ 0).1 (entry j + 2) = 0) ∧
    (∀ j k, (x j 0).1 k = 0 → (x j 1).1 k = 0 → d = 0 ∧ x j 0 ≠ x j 1) ∧
    (∀ j s, s ≠ 0 → s ≠ 1 → ∀ i, 0 < (x j s).1 i) ∧
    ∀ (j : Fin (d + 1)) (s : unitInterval) (h : ((j : ℕ) + s : ℝ) ∈ Ioo (0 : ℝ) (d + 1)),
      ∃ hx : (x j s).1 ∈ idealTriangle,
        γ ⟨(j : ℕ) + s, h⟩ = IdealRealization.mk side (face j) ⟨(x j s).1, hx⟩}

/-- Arcs through given triangles and sides exist. -/
theorem recordedArcs_nonempty {side : F → Fin 3 → E} {face : Fin (d + 1) → F}
    {exit entry : Fin d → Fin 3}
    (hside : ∀ j, side (face j.castSucc) (exit j) = side (face j.succ) (entry j))
    (hturn : ∀ j j' : Fin d, (j : ℕ) + 1 = j' → entry j ≠ exit j') :
    (recordedArcs side face exit entry).Nonempty := by
  obtain _ | d := d
  · obtain ⟨γ, x, h0, h1, -, hp, hγ⟩ := exists_curve_through (side := side) (face := face) hside 0 1
    have h2 : (x 0 0).1 2 = 1 := by simp [h0, oppositeVertex]
    have h3 : (x 0 1).1 0 = 1 := by simp [show x 0 1 = oppositeVertex 1 from h1, oppositeVertex]
    refine ⟨γ, x, ⟨2, h2⟩, ⟨0, h3⟩, fun j => j.elim0, fun j k _ _ => ⟨rfl, fun e => ?_⟩, hp, hγ⟩
    obtain rfl := Fin.fin_one_eq_zero j
    exact absurd (eq_of_vertex (e ▸ h2) (h3 ▸ one_ne_zero)) (by decide)
  · obtain ⟨γ, x, h0, h1, hx, hn, hp, hγ⟩ := exists_minimal_curve hside hturn
    exact ⟨γ, x, ⟨_, h0⟩, ⟨_, h1⟩, fun j => by simp [hx, sideMiddle],
      fun j k e e' => absurd e' (hn j k e), hp, hγ⟩

/-- The *crossings* of an oriented arc `γ` with an ideal triangulation whose triangles `F` have their
sides labelled by `side`. The arc goes from a marked point to a marked point. It runs through the
triangles `face 0, …, face d`, in this order, and between `face j` and `face (j + 1)` it crosses the
arc of the triangulation with the label `label j`: there it leaves `face j` by its side `exit j` and
enters `face (j + 1)` by its side `entry j`. These are two different sides on the crossed arc, so
that the two triangles are the ones on either side of it; the radius of a self-folded triangle is
two of its sides. No triangle is left by the side by which it was entered.

By the last law there is a curve `γ` with these crossings. If there are any, then all such curves
are homotopic; so an arc, which matters up to homotopy only, is given by its crossings. Those of a
given ordinary arc are `CrossingPath.IsCrossingSequence`.

See more: msw-positivity-cluster-algebras p.16
See more: msw-bases-cluster-algebras p.15
See more: msw-bases-cluster-algebras p.16
Convention: an arc is a class of curves up to isotopy, given here by its `Δ j`, `τ j`: `γ`, `p j` are no further data, but exist. As on bases p.16 it may cross itself, also round a puncture, or be a loop cut open. `d = 0` lies outside the source: `γ` is then homotopic to some side of `Δ 0`. Sides count from 0. -/
structure CrossingPath (side : F → Fin 3 → ι ⊕ E) (d : ℕ) where
  /-- The labelled sides are those of an ideal triangulation, of the surface glued from them. -/
  exists_triangulation :
    ∃ T : Surface.IdealTriangulation (Surface.IdealRealization side) F (ι ⊕ E), T.side = side
  /-- The triangles passed through, in order. -/
  face : Fin (d + 1) → F
  /-- The side by which each triangle but the last is left. -/
  exit : Fin d → Fin 3
  /-- The side by which each triangle but the first is entered. -/
  entry : Fin d → Fin 3
  /-- The arc crossed at each crossing. -/
  label : Fin d → ι
  /-- The side left by lies on the arc crossed. -/
  side_exit : ∀ j, side (face j.castSucc) (exit j) = Sum.inl (label j)
  /-- The side entered by lies on the same arc. -/
  side_entry : ∀ j, side (face j.succ) (entry j) = Sum.inl (label j)
  /-- A crossing leads to the other side of the arc. -/
  exit_ne_entry : ∀ j, (face j.castSucc, exit j) ≠ (face j.succ, entry j)
  /-- No triangle is left by the side by which it was entered. -/
  entry_ne_exit : ∀ j j' : Fin d, (j : ℕ) + 1 = j' → entry j ≠ exit j'
  /-- The labels in `E` are those of the boundary segments: each is on one side only. -/
  eq_of_side_inr : ∀ (e : E) (p q : F × Fin 3), side p.1 p.2 = Sum.inr e →
      side q.1 q.2 = Sum.inr e → p = q := by
    first
      | exact fun e => e.elim
      | exact Realisation.eq_of_side_eq_inr _
      | decide +kernel
  /-- These are the crossings of an oriented arc `γ`. -/
  exists_arc : (recordedArcs side face exit entry).Nonempty :=
    recordedArcs_nonempty (fun j => (side_exit j).trans (side_entry j).symm) entry_ne_exit

/-- The two triangles at a crossing are those on either side of the crossed arc: no other side
lies on it. -/
theorem CrossingPath.sides_label {side : F → Fin 3 → ι ⊕ E} {d : ℕ} (c : CrossingPath side d)
    (j : Fin d) (f : F) (k : Fin 3) (h : side f k = Sum.inl (c.label j)) :
    (f, k) = (c.face j.castSucc, c.exit j) ∨ (f, k) = (c.face j.succ, c.entry j) := by
  obtain ⟨T, hT⟩ := c.exists_triangulation
  rcases T.side_le_two (f, k) (c.face j.castSucc, c.exit j) (c.face j.succ, c.entry j)
    (by simp only [hT, h, c.side_exit]) (by simp only [hT, c.side_exit, c.side_entry]) with
    e | e | e
  · exact Or.inl e
  · exact absurd e (c.exit_ne_entry j)
  · exact Or.inr e

end MarkedSurface
