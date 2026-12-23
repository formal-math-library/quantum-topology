/-
The search for signs in the list of a gluing.
-/
import Canon.Lemmas.Links3.Proofs.Triangulation.OrientableGluing
import Canon.Lemmas.NormalSurfaces.Decide.Classes

/-!
# The search for signs in the list of a gluing

## Main results

* `Published3.Links.SignSearch.hasSignsList_iff`: the primitive recursive test for signs of the
  tetrahedra, applied to the list of numbers of a gluing, decides whether the gluing is orientable.
-/

namespace Published3.Links.SignSearch

/-- **The search for signs** in the list of numbers of a gluing decides whether the gluing is
orientable. -/
theorem hasSignsList_iff {n : ℕ} (g : TetrahedralGluing (Fin n)) :
    NormalSurfaces.hasSignsList g.numberList = true ↔ IsOrientableGluing g.toPartialGluing :=
  (NormalSurfaces.hasSignsList_iff g).trans (OrientableGluing.hasSigns_iff g)

end Published3.Links.SignSearch
