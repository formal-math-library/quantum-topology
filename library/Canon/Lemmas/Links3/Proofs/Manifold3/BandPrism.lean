import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscDatum
import Canon.Published2.Prism.Basic

/-!
# The prisms of the bands of a listed manifold

A band of a listed three-manifold has six labels, those of the corners of a bottom and of a top
triangle.  The three tetrahedra of the prism between the two triangles are those of the official
staircase triangulation.

## Main results

* `Published3.Links.BandPrism.prism_eq`
-/

namespace Published3.Links.BandPrism

/-- **The tetrahedra of a band** `q` are the simplices of the staircase triangulation of the prism
over a triangle, in the opposite order.  The corner number `j` of the bottom has the label number
`j` of the band, and the corner above it the label number `j + 3`. -/
theorem prism_eq (q : List ℕ) : LowDimensionalTopology.DiscDatum.prism q =
    (List.ofFn fun i : Fin 3 => List.ofFn (Published2.Prism.vertices (fun j => q.getD j 0)
      (fun j => q.getD (j + 3) 0) i)).reverse :=
  rfl

end Published3.Links.BandPrism
