import Canon.StringNet.Basic
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Mathlib.Data.List.Iterate
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The walks along the faces of small cell decompositions

The list `StringNet.walk M d` of the sides of the face of the dart `d` is found from finitely
many checks: it lists the first `n` darts met when the walk returns to `d` after `n` steps and
not before. The file gives the two smallest cell decompositions with a face that has more than
two sides, orientations of the edges of the small maps, and the walks along their faces.

## Main results

* `StringNet.walk_eq_iterate`: the walk from finitely many checks.
* `CombinatorialMapB.oneSquareTorus`: the torus glued from a square, with one vertex, two edges
  and one face.
* `CombinatorialMapB.triangleSphere`: the sphere cut by a triangle into two faces.
* `StringNet.oneSquareTorusOrientation` and its analogues: orientations of the edges of the
  small maps, with the walks along their faces (`StringNet.walk_oneSquareTorus` and its
  analogues).
-/

universe t

namespace StringNet

open Function

section General

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)

/-- The number of sides of the face of a dart is positive. -/
theorem walk_period_pos (d : D) : 0 < minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d :=
  minimalPeriod_pos_of_mem_periodicPts ((M.rot⁻¹ * M.flip).injective.mem_periodicPts d)

/-- The walk along the face of a dart that returns to the dart after `n > 0` steps and after no
smaller positive number of steps lists the first `n` darts met. -/
theorem walk_eq_iterate {d : D} {n : ℕ} (hn : 0 < n) (h : (⇑(M.rot⁻¹ * M.flip))^[n] d = d)
    (hmin : ∀ m < n, 0 < m → (⇑(M.rot⁻¹ * M.flip))^[m] d ≠ d) :
    walk M d = List.iterate (⇑(M.rot⁻¹ * M.flip)) d n := by
  have hle : minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d ≤ n := IsPeriodicPt.minimalPeriod_le hn h
  have hge : n ≤ minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d := not_lt.mp fun hlt =>
    hmin _ hlt (walk_period_pos M d) (isPeriodicPt_minimalPeriod _ d)
  rw [walk, le_antisymm hle hge]

end General

end StringNet

namespace CombinatorialMapB

/-- The torus glued from a square by identifying opposite sides: one vertex, two edges and one
face. The four darts leave the vertex in the cyclic order `0, 1, 2, 3`, the darts `0` and `2`
are the two ends of the edge `0`, and the darts `1` and `3` those of the edge `1`; the face has
the sides `0, 1, 2, 3` in this order. -/
def oneSquareTorus : CombinatorialMapB (Fin 4) (Fin 1) (Fin 2) (Fin 1) :=
  ofTables ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩
    ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
    ![0, 0, 0, 0] ![0, 1, 0, 1] ![0, 0, 0, 0] 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A triangle on the sphere: three vertices, three edges and two faces. The darts `0, 1, 2`
run counterclockwise along the sides of the face `0`, the dart `i` from the vertex `i` to the
next one; the darts `3, 4, 5` are their other ends and are the sides of the face `1`, in the
order `3, 5, 4`. -/
def triangleSphere : CombinatorialMapB (Fin 6) (Fin 3) (Fin 3) (Fin 2) :=
  ofTables ⟨![5, 3, 4, 1, 2, 0], ![5, 3, 4, 1, 2, 0], by decide, by decide⟩
    ⟨![3, 4, 5, 0, 1, 2], ![3, 4, 5, 0, 1, 2], by decide, by decide⟩
    ![0, 1, 2, 1, 2, 0] ![0, 1, 2, 0, 1, 2] ![0, 0, 0, 1, 1, 1] 6
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end CombinatorialMapB

namespace StringNet

open CombinatorialMapB

/-- The orientation of the edges of the square torus with positive darts `0` and `1`. -/
def oneSquareTorusOrientation : Orientation oneSquareTorus :=
  ⟨![true, true, false, false], by decide⟩

/-- The orientation of the edges of the triangle on the sphere with positive darts `0, 1, 2`,
the sides of the face `0`. -/
def triangleSphereOrientation : Orientation triangleSphere :=
  ⟨![true, true, true, false, false, false], by decide⟩

/-- The orientation of the edges of the theta graph on the sphere with positive darts
`0, 1, 2`, the darts at the vertex `0`. -/
def thetaSphereOrientation : Orientation thetaSphere :=
  ⟨![true, true, true, false, false, false], by decide⟩

/-- The orientation of the loop on the sphere with positive dart `0`. -/
def loopSphereOrientation : Orientation loopSphere :=
  ⟨![true, false], by decide⟩

/-- The orientation of the single edge on the sphere with positive dart `0`. -/
def segmentSphereOrientation : Orientation segmentSphere :=
  ⟨![true, false], by decide⟩

/-- The face of the square torus has the sides `0, 1, 2, 3`. -/
theorem walk_oneSquareTorus : walk oneSquareTorus 0 = [0, 1, 2, 3] := by
  rw [walk_eq_iterate (n := 4) oneSquareTorus (by norm_num) (by decide) (by decide)]
  decide

/-- The inner face of the triangle on the sphere has the sides `0, 1, 2`. -/
theorem walk_triangleSphere_zero : walk triangleSphere 0 = [0, 1, 2] := by
  rw [walk_eq_iterate (n := 3) triangleSphere (by norm_num) (by decide) (by decide)]
  decide

/-- The outer face of the triangle on the sphere has the sides `3, 5, 4`. -/
theorem walk_triangleSphere_three : walk triangleSphere 3 = [3, 5, 4] := by
  rw [walk_eq_iterate (n := 3) triangleSphere (by norm_num) (by decide) (by decide)]
  decide

/-- The faces of the theta graph on the sphere have two sides each: `0, 4`, then `1, 5` and
`2, 3`. -/
theorem walk_thetaSphere (i : Fin 3) :
    walk thetaSphere (![0, 1, 2] i) = ![[0, 4], [1, 5], [2, 3]] i := by
  fin_cases i
  · rw [walk_eq_iterate (n := 2) thetaSphere (by norm_num) (by decide) (by decide)]
    decide
  · rw [walk_eq_iterate (n := 2) thetaSphere (by norm_num) (by decide) (by decide)]
    decide
  · rw [walk_eq_iterate (n := 2) thetaSphere (by norm_num) (by decide) (by decide)]
    decide

/-- The two faces of the loop on the sphere have one side each. -/
theorem walk_loopSphere (d : Fin 2) : walk loopSphere d = [d] := by
  fin_cases d
  · rw [walk_eq_iterate (n := 1) loopSphere (by norm_num) (by decide) (by decide)]
    decide
  · rw [walk_eq_iterate (n := 1) loopSphere (by norm_num) (by decide) (by decide)]
    decide

/-- The face of the single edge on the sphere, walked from the dart `1`, has the sides `1, 0`. -/
theorem walk_segmentSphere : walk segmentSphere 1 = [1, 0] := by
  rw [walk_eq_iterate (n := 2) segmentSphere (by norm_num) (by decide) (by decide)]
  decide

end StringNet
