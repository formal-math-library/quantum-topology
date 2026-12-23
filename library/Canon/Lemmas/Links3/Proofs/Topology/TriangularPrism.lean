import Canon.Lemmas.LowDimensionalTopology.Topology.Prism
import Canon.Published2.Prism.Basic

/-!
# The three tetrahedra of a triangular prism

`LowDimensionalTopology.Prism.places` lists the corners of the three tetrahedra of a triangular prism, the
corners of the bottom being numbered `0, 1, 2` and those of the top `3, 4, 5`. They are the
simplices of the staircase triangulation of the prism over a triangle, in the opposite order.

## Main results

* `Published3.Links.PrismTriangulation.places_eq_image_vertices`
-/

namespace Published3.Links.PrismTriangulation

/-- **Tetrahedra of a prism agree.** If the vertex `j` of the bottom has the number `j` and the
vertex `j` of the top the number `3 + j`, the tetrahedron `k` has the vertices of the simplex
`2 - k` of the staircase triangulation of the prism over a triangle. -/
theorem places_eq_image_vertices (k : Fin 3) :
    LowDimensionalTopology.Prism.places k =
      Finset.univ.image (Published2.Prism.vertices ![0, 1, 2] ![3, 4, 5] k.rev) := by
  revert k
  decide

end Published3.Links.PrismTriangulation
