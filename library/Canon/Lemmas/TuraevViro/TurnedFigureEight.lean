/-
The figure-eight triangulation with one tetrahedron numbered against the orientation.
-/
import Canon.TuraevViro.GluedTetrahedra

/-!
# An ideal triangulation whose numberings do not agree

The vertices of each tetrahedron of an ideal triangulation may be numbered anew.  If an odd
permutation does so in one of the two tetrahedra of the figure-eight triangulation, the space
stays the same, but the gluings no longer respect the orientations given by the numberings.

* `turned`: that triangulation.
-/

namespace TuraevViro.IdealExamples

/-- The gluing maps of the faces of the figure-eight triangulation, the vertices `2`, `3` of the
second tetrahedron exchanged. -/
@[reducible] def turnedPerm : Fin 4 → Equiv.Perm (Fin 4) :=
  ![1, ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩,
    ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩,
    ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩]

/-- The sides of its faces. -/
@[reducible] def turnedSide : Fin 4 × Bool ≃ Bool × Fin 4 where
  toFun p := (p.2, if p.2 then ![0, 3, 1, 2] p.1 else p.1)
  invFun q := (if q.1 then ![0, 2, 3, 1] q.2 else q.2, q.1)
  left_inv := by decide
  right_inv := by decide

/-- The figure-eight triangulation, its second tetrahedron numbered against the orientation. -/
abbrev turned : GluedTetrahedra (GluedSpace turnedSide turnedPerm fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := turnedSide
  perm := turnedPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

end TuraevViro.IdealExamples
