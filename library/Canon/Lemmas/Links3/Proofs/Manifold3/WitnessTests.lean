import Canon.Lemmas.Links3.Proofs.SimplicialComplex.FirstCohomology
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.ExactPieces
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.Numbers
import Canon.Published3.NormalSurface.CutPolyhedron

/-!
# Tests of the surfaces in a hierarchy

The search for the surfaces of a hierarchy tests the numbers of discs of a normal surface and the
cocycles of its pieces.  The first test passes exactly the admissible vectors, and the second
exactly the complexes of triangles whose first cohomology group modulo two is zero.

## Main results

* `Published3.Links.WitnessTests.isNumberList_iff`
* `Published3.Links.WitnessTests.isExactPiece_iff`
-/

open Manifold3 NormalSurface NormalSurfaces NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy
open NormalSurfaces.Retriangulate

namespace Published3.Links.WitnessTests

/-- **The numbers of discs.** For a list `d` of tetrahedra with the vertices `V t 0, …, V t 3` the
test passes a vector exactly when it is admissible. -/
theorem isNumberList_iff {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    {x : Fin (tetraList d).length × Fin 10 → ℕ} :
    isNumberList d (coordinateList x) = true ↔ IsAdmissibleVector V x :=
  isNumberList_coordinateList_iff hd hV

/-- **The pieces.** A list of triangles passes the test exactly when the complex of their faces has
no cohomology in degree one modulo two: every cocycle is a coboundary. -/
theorem isExactPiece_iff {e : ℕ × List (List ℕ)}
    (he : ∀ l ∈ e.2, l.length = 3 ∧ l.Nodup ∧ ∀ v ∈ l, v ≤ e.1) :
    isExactPiece e = true ↔ ∀ c : Published2.SimplicialCocycle
      (Conjugacy.listComplex e).toPreAbstractSimplicialComplex.addSingletons
        (Multiplicative (ZMod 2)), c.IsCoboundary :=
  (Hierarchy.isExactPiece_iff he).trans (FirstCohomology.hasExactCocycles_iff _)

end Published3.Links.WitnessTests
