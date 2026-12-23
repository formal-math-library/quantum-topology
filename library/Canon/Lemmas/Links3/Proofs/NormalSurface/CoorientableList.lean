import Canon.Lemmas.Links3.Proofs.NormalSurface.SideChoice
import Canon.Lemmas.NormalSurfaces.Haken.SurfaceTest

/-!
# The test for transverse orientations

The algorithms decide by a search through all choices of sides whether the surface with listed
coordinates is two-sided.  The search finds exactly the surfaces with an official transverse
orientation.

## Main result

* `Published3.Links.CoorientableList.isCoorientableList_iff`: the test is correct.
-/

open NormalSurface NormalSurfaces NormalSurfaces.Haken

namespace Published3.Links.CoorientableList

/-- **The test for two sides** succeeds exactly when the normal surface with the coordinates `x` has
a transverse orientation. -/
theorem isCoorientableList_iff {n : ℕ} {g : TetrahedralGluing (Fin n)} {x : Fin n × Fin 10 → ℕ}
    (hx : IsFlatCoordinates g x) :
    isCoorientableList g.numberList (coordinateList x) = true ↔
      ∃ s, Published3.NormalSurface.IsTransverseOrientation g.toPartialGluing
        (fun p => x (p.1, p.2.castLE (by norm_num))) s :=
  NormalSurfaces.Haken.isCoorientableList_iff.trans
    ⟨fun ⟨ν, hν⟩ => ⟨_, (SideChoice.isSideChoice_iff hx (Equiv.refl _) ν).1 hν⟩, fun ⟨s, hs⟩ =>
      ((SideChoice.isTransverseOrientation_iff hx (Equiv.refl _) s).1 hs).imp fun _ h => h.1⟩

end Published3.Links.CoorientableList
