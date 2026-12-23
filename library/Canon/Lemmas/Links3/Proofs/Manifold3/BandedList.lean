import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscDatum
import Canon.Published2.Prism.Basic

/-!
# Lists of tetrahedra with prisms

A band of six labels adds the three tetrahedra of a prism to a list of tetrahedra. They are those of
the staircase triangulation of the prism over a triangle.

## Main result

* `Published3.Links.BandedList.banded_eq`.
-/

namespace Published3.Links.BandedList

/-- A banded list consists of the members of the list and, for each band, of the simplices of the
staircase triangulation of the prism over a triangle. The first three labels of a band are the
vertices of the bottom, the others those of the top. -/
theorem banded_eq (P : ℕ × List (List ℕ)) (bands : List (List ℕ)) :
    LowDimensionalTopology.DiscDatum.banded P bands =
      (P.1, P.2 ++ bands.flatMap fun q => List.ofFn fun i : Fin 3 => List.ofFn
        (Published2.Prism.vertices (fun j => q.getD j 0) (fun j => q.getD (j + 3) 0) i.rev)) :=
  rfl

end Published3.Links.BandedList
