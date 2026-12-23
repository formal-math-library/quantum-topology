/-
An ideal triangulation with a torus cusp of two triangles.
-/
import Canon.Lemmas.ThreeDIndex.Models

/-!
# A cusp of two triangles

* `twoTriangleCusp`: three tetrahedra with two torus cusps.  The first cusp has one vertex of each
  of the first two tetrahedra, the second has the other ten vertices.
-/

noncomputable section

namespace TuraevViro.GluedTetrahedra.IndexExamples

open IdealExamples

/-- The gluing maps of `twoTriangleCusp`. -/
@[reducible] def twoTriangleCuspPerm : Fin 6 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 0 2, Equiv.swap 2 3, Equiv.swap 1 3, Equiv.swap 1 2, Equiv.swap 2 3, Equiv.swap 1 3]

/-- The sides of the faces of `twoTriangleCusp`. -/
@[reducible] def twoTriangleCuspSide : Fin 6 × Bool ≃ Fin 3 × Fin 4 where
  toFun p := if p.2 then ![(2, 2), (1, 1), (1, 2), (1, 3), (2, 0), (2, 3)] p.1
    else ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 1)] p.1
  invFun q := (![![(0, false), (1, false), (2, false), (3, false)],
    ![(4, false), (1, true), (2, true), (3, true)],
    ![(4, true), (5, false), (0, true), (5, true)]] : Fin 3 → Fin 4 → Fin 6 × Bool) q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- Three tetrahedra with two torus cusps, one of them with two triangles only. -/
abbrev twoTriangleCusp :
    GluedTetrahedra (GluedSpace twoTriangleCuspSide twoTriangleCuspPerm fun _ _ => True) where
  Tet := Fin 3
  Face := Fin 6
  side := twoTriangleCuspSide
  perm := twoTriangleCuspPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

end TuraevViro.GluedTetrahedra.IndexExamples

end
