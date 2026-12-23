/-
The arcs of piece coordinates in a list.
-/
import Canon.Lemmas.Links3.NormalSurface.PieceCounts
import Canon.Lemmas.NormalSurface.Gluing.CoordinateList

/-!
# Arcs, points and the Euler characteristic of piece coordinates

The proofs count the arcs of given piece coordinates with `TetrahedralGluing.arcSum`, or with
`NormalSurface.arcListSum` when the coordinates form a list, and the points on the edges with
`TetrahedralGluing.coordinateWeight`.  The official notions are `Published3.NormalSurface.arcCount`
and `Published3.NormalSurface.eulerCharacteristic`.

## Main results

* `Published3.Links.PieceCounts.arcCount_eq_arcSum`,
  `Published3.Links.PieceCounts.arcListSum_coordinateList`: the arcs.
* `Published3.Links.PieceCounts.hasEulerCharacteristic_iff`: the Euler characteristic, for solutions
  of the matching equations.
-/

namespace Published3.Links.PieceCounts

/-- **The arcs counted in the list of the coordinates** are the official ones. -/
theorem arcListSum_coordinateList {n : ℕ} (x : Fin n × Fin 10 → ℕ) (t : Fin n) {a b : Fin 4}
    (h : b ≠ a) : _root_.NormalSurface.arcListSum (_root_.NormalSurface.coordinateList x) t a b =
      NormalSurface.arcCount x t a b :=
  (_root_.NormalSurface.arcListSum_eq x (t, a) b).trans (arcCount_eq_arcSum x t h).symm

end Published3.Links.PieceCounts
