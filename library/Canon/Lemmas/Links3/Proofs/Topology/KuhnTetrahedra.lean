/-
The six tetrahedra of a cell of the integer grid.
-/
import Canon.Other.Proofs.Lemmas.Complexity.ExteriorProgram.Check
import Canon.Published3.Topology.KuhnTriangulation

/-!
# The Kuhn tetrahedra of a cell, as a list

The tetrahedra into which a cell of the integer grid is cut, listed one by one with their vertices
in order, are the simplices of the Kuhn triangulation of the unit cube, one for every permutation
of the three coordinates, moved to the cell.

## Main results

* `Published3.Links.Topology.coe_kuhnTets`: the list contains each of these simplices once.
-/

open Canon Canon.Complexity.ExteriorList Canon.Complexity.NormalDisc

namespace Published3.Links.Topology

/-- The vertices of the six simplices of the unit cube. -/
private theorem map_kuhnVertex :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))).val.map (fun π (j : Fin 4) => kuhnVertex π j) =
      {![![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1]],
        ![![0, 0, 0], ![1, 0, 0], ![1, 0, 1], ![1, 1, 1]],
        ![![0, 0, 0], ![0, 1, 0], ![1, 1, 0], ![1, 1, 1]],
        ![![0, 0, 0], ![0, 1, 0], ![0, 1, 1], ![1, 1, 1]],
        ![![0, 0, 0], ![0, 0, 1], ![1, 0, 1], ![1, 1, 1]],
        ![![0, 0, 0], ![0, 0, 1], ![0, 1, 1], ![1, 1, 1]]} := by
  decide

/-- The list of the tetrahedra of the cell with the lower corner `c` contains, for every permutation
of the coordinates, exactly once the tetrahedron with the vertices `c + v₀, …, c + v₃`, where
`v₀, …, v₃` are the vertices of the simplex of the unit cube that belongs to the permutation. -/
theorem coe_kuhnTets (c : ℤ × ℤ × ℤ) :
    (kuhnTets c : Multiset (Tet GridPoint)) =
      (Finset.univ : Finset (Equiv.Perm (Fin 3))).val.map fun π =>
        let v (j : Fin 4) : GridPoint := toPoint
          (c.1 + kuhnVertex π j 0, c.2.1 + kuhnVertex π j 1, c.2.2 + kuhnVertex π j 2)
        (v 0, v 1, v 2, v 3) := by
  have h := congrArg (Multiset.map fun u : Fin 4 → Fin 3 → ℤ =>
    let v (j : Fin 4) : GridPoint := toPoint (c.1 + u j 0, c.2.1 + u j 1, c.2.2 + u j 2)
    (v 0, v 1, v 2, v 3)) map_kuhnVertex
  rw [Multiset.map_map] at h
  exact h.symm

end Published3.Links.Topology
