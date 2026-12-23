import Canon.Lemmas.TuraevViro.GluedTetrahedra
import Canon.Published3.Triangulation.OneAndTwoTetrahedra

/-!
# The double of a tetrahedron

The triangulation by two tetrahedra with the same boundary, on which the tests of notions built on
triangulations are run, is the official one.

## Main results

* `doubledTetrahedron_eq`: the two triangulations are equal.
-/

namespace Published3.Links

/-- **The doubles of a tetrahedron** are the same triangulation of the same space, for all choices
`I` of the ideal vertices. -/
theorem doubledTetrahedron_eq (I : Fin 4 → Prop) :
    TuraevViro.doubledTetrahedron I = Published3.doubledTetrahedron I :=
  rfl

end Published3.Links
