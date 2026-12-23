/-
Oriented ideal gluings with a cusp that is not a torus: the gluing data.
-/
import Canon.Lemmas.ThreeDIndex.Models

/-!
# Two gluings with a cusp that is not a torus

* `Supplements.genusTwoCusp`: one cusp, of genus two, so its Euler characteristic is negative.
* `Supplements.torusAndSphere`: a torus cusp with one vertex and two triangles, and a sphere.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra
open TuraevViro.GluedTetrahedra.FigureEightCusp (ofValues)

namespace Supplements

/-- The gluing maps of `genusTwoCusp`. -/
@[reducible] def genusTwoCuspPerm : Fin 4 → Equiv.Perm (Fin 4) :=
  ![ofValues ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide),
    ofValues ![1, 3, 0, 2] ![2, 0, 3, 1] (by decide) (by decide),
    ofValues ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide),
    ofValues ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide)]

/-- The sides of the faces of `genusTwoCusp`. -/
@[reducible] def genusTwoCuspSide : Fin 4 × Bool ≃ Fin 2 × Fin 4 where
  toFun p := if p.2 then ![(0, 1), (1, 0), (1, 1), (1, 3)] p.1
    else ![(0, 0), (0, 2), (0, 3), (1, 2)] p.1
  invFun q := (![![(0, false), (0, true), (1, false), (2, false)],
    ![(1, true), (2, true), (3, false), (3, true)]] : Fin 2 → Fin 4 → Fin 4 × Bool) q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- Two tetrahedra with one cusp, a surface of genus two, and a single edge. -/
abbrev genusTwoCusp :
    GluedTetrahedra (GluedSpace genusTwoCuspSide genusTwoCuspPerm fun _ _ => True) where
  Tet := Fin 2
  Face := Fin 4
  side := genusTwoCuspSide
  perm := genusTwoCuspPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The gluing maps of `torusAndSphere`. -/
@[reducible] def torusAndSpherePerm : Fin 4 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 2 3, Equiv.swap 2 3, Equiv.swap 1 3, Equiv.swap 1 2]

/-- The sides of the faces of `torusAndSphere`. -/
@[reducible] def torusAndSphereSide : Fin 4 × Bool ≃ Fin 2 × Fin 4 where
  toFun p := if p.2 then (1, p.1) else (0, p.1)
  invFun q := (q.2, q.1 = 1)
  left_inv := by decide
  right_inv := by decide

/-- Two tetrahedra with two cusps, a torus and a sphere. -/
abbrev torusAndSphere :
    GluedTetrahedra (GluedSpace torusAndSphereSide torusAndSpherePerm fun _ _ => True) where
  Tet := Fin 2
  Face := Fin 4
  side := torusAndSphereSide
  perm := torusAndSpherePerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

end Supplements

end
