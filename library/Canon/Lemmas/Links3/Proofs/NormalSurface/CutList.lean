import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutList
import Canon.Published3.NormalSurface.CutPolyhedron

/-!
# Lists of cut polyhedra

The program that cuts a triangulated polyhedron along a normal surface prints a list of tetrahedra.
They triangulate the official cut polyhedron.

## Main result

* `Published3.Links.CutList.nonempty_homeomorph_cutList`: the space of the printed list.
-/

open NormalSurface NormalSurfaces NormalSurfaces.Retriangulate

namespace Published3.Links.CutList

/-- **The printed list** triangulates the polyhedron cut along the normal surface with the
admissible vector `x`; here `V t b` is the label of the corner `b` of the tetrahedron `t` of the
list `d`. -/
theorem nonempty_homeomorph_cutList {d : ℕ × List (List ℕ)}
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    {x : Fin (tetraList d).length × Fin 10 → ℕ} (hx : IsAdmissibleVector V x) :
    Nonempty (Manifold3.tetrahedraSpace (cutList d (coordinateList x)) ≃ₜ cutPolyhedron V x) :=
  IsLabelledNumbers.nonempty_homeomorph_cutList hV hx

end Published3.Links.CutList
