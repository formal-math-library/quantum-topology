/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Basic

/-!
# The boundary points of a germ of a tangle

The boundary of the thickened surface `S × ℝ` lies over the boundary of `S`; for a germ of a
tangle (`Skein.KRel.IsTangleGerm`) this turns the condition on the boundary points of the arcs
into a condition on their shadows.

## Main results

* `Skein.KRel.mem_boundary_prod_iff`: a point of the thickened surface is a boundary point
  exactly when it lies over a boundary point of the surface.
* `Skein.KRel.IsTangleGerm.fst_mem_boundary_iff`: the shadow of a transversal point of an arc is
  a boundary point exactly at the two ends.
* `Skein.KRel.IsTangleGerm.end_mem`: the ends lie over the end locus.

The ends of a *family* of germs (their components in the end locus, the separation of their
heights) are in `Canon/Lemmas/Skein/Wall/ThinEnds.lean`.
-/

open scoped Manifold
open Set

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- A point of the thickened surface is a boundary point exactly when it lies over a boundary
point of the surface. -/
theorem mem_boundary_prod_iff (p : S × ℝ) :
    p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 ∈ I.boundary S := by
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩

/-- The shadow of a transversal point of an arc of a germ lies on the boundary of the surface
exactly at the two ends. -/
theorem IsTangleGerm.fst_mem_boundary_iff (h : IsTangleGerm I X c a) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) : (a j (t, s)).1 ∈ I.boundary S ↔ t = 0 ∨ t = 1 := by
  rw [← mem_boundary_prod_iff]
  exact h.mem_boundary_iff j t ht s

/-- The points of the two ends of an arc of a germ lie over the end locus. -/
theorem IsTangleGerm.end_mem (h : IsTangleGerm I X c a) (j : Fin m) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) (s : ℝ) : (a j (t, s)).1 ∈ X := by
  rw [(h.end_vertical j t ht s).1]
  exact (h.end_vertical j t ht 0).2

end Skein.KRel
