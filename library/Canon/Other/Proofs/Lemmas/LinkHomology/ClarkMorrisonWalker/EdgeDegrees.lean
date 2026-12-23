import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.HomogeneousMatrix
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.InducedMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MovieComparison

/-!
# The degrees of the edges

A comparison with the formal bracket carries the saddles to the edges, so each edge has Euler
characteristic minus one, the drop of the shifts of its states.

## Main results

* `Canon.ClarkMorrisonWalker.hasHomogeneousEdges_of_formalComparison`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ}
  {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} {D : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar}

/-- A comparison with the formal bracket makes the edges homogeneous. -/
theorem hasHomogeneousEdges_of_formalComparison (κ : FormalComparison G hD)
    (hG : ∀ (X Y : BarNatan.UndottedCob R 0) (n : ℤ) (x : X ⟶ Y),
      x ∈ BarNatan.UndottedCob.homDegree R n X Y →
        G.map x ∈ UndottedDisorientedCob.ofEulerChar R ω n _ _) :
    HasHomogeneousEdges R ω D := by
  intro B C
  by_cases he : IsEdge B C
  · rw [← κ.entry_edgeMatrix B C, show stateShift D B - stateShift D C = 0 + (-1 + 0) by
      rw [stateShift_eq_card, stateShift_eq_card, he.2]; push_cast; ring]
    exact comp_mem_ofEulerChar (κ.inv_mem B)
      (comp_mem_ofEulerChar (hG _ _ _ _ (isHomogeneousMatrix_edgeMatrix (k := R) hD B C))
          (κ.hom_mem C))
  · rw [edgeMap, if_neg he]
    exact Submodule.zero_mem _

end Canon.ClarkMorrisonWalker
