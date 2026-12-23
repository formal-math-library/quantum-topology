import Canon.Lemmas.NormalSurfaces.Knottedness.TruncatedTetrahedron
import Canon.Published3.PolyhedralGluing.Truncation
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# The truncated tetrahedron

The certificate of knottedness describes a truncated tetrahedron by two permutations of its darts:
one reverses the edges and the other turns about the corners. They are those of the official
truncation of a tetrahedron.

## Main definitions

* `Published3.Links.TruncatedDarts.tetrahedron`: a tetrahedron as a polyhedron.
* `Published3.Links.TruncatedDarts.dart`: the darts of the truncated tetrahedron.

## Main results

* `Published3.Links.TruncatedDarts.flip_dart`, `Published3.Links.TruncatedDarts.rot_dart`
-/

namespace Published3.Links.TruncatedDarts

open Equiv NormalSurfaces.Knottedness.TruncatedTetrahedron

/-- A tetrahedron without glued faces. The even permutation `σ` of the vertices is the side from
`σ 0` to `σ 1` of the face with the third vertex `σ 3`. -/
def tetrahedron : PolyhedralGluing (alternatingGroup (Fin 4)) where
  next := Equiv.mulRight ⟨swap 0 1 * swap 1 3, by simp [Perm.mem_alternatingGroup]⟩
  flip := Equiv.mulRight ⟨swap 0 1 * swap 2 3, by simp [Perm.mem_alternatingGroup]⟩
  glue := 1
  flip_flip := by decide +kernel
  flip_ne := by decide +kernel
  glue_glue _ := rfl
  next_glue_next _ h := (h rfl).elim
  not_sameCycle_glue _ h := (h rfl).elim

/-- The dart of the proofs for a side of the truncated tetrahedron. -/
def dart (x : alternatingGroup (Fin 4) × Fin 3) : Dart :=
  (x.1.1 0, otherIndex (x.1.1 0) (x.1.1 (![1, 3, 1] x.2)),
    otherIndex (x.1.1 0) (x.1.1 (![1, 1, 3] x.2)))

/-- The darts of the proofs are the sides of the truncated tetrahedron. -/
theorem dart_bijective : Function.Bijective dart := by
  decide +kernel

/-- **Edges.** The dart that reverses a dart is the same edge as a side of the other face at it. -/
theorem flip_dart : ∀ x, flip (dart x) = dart (tetrahedron.truncate.flip x) := by
  decide +kernel

/-- **Corners.** The dart after a given one in the turn about its corner is the side that follows
the reversed dart along the boundary of its face. -/
theorem rot_dart : ∀ x,
    rot (dart x) = dart (tetrahedron.truncate.next (tetrahedron.truncate.flip x)) := by
  decide +kernel

end Published3.Links.TruncatedDarts
