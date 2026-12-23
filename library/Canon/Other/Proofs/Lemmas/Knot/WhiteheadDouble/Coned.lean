import Canon.Other.Proofs.Lemmas.Knot.WhiteheadDouble.ConedData
import Canon.Other.Proofs.Lemmas.Knot.WhiteheadDouble.Join
import Canon.Other.Proofs.Lemmas.Knot.WhiteheadDouble.Moves
import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.ConeOff
import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.KernelMoves

/-!
# The Whitehead link complement as a complex less one vertex

The link is coned off in the subdivided join and the resulting complex is simplified: the open
solid torus without the Whitehead pattern is homeomorphic to a complex of 149 tetrahedra less its
vertex `coneVertex`, which carries both ends.

## Main results

* `Canon.WhiteheadOctagon.nonempty_homeomorph_simplified`
-/

noncomputable section

open Set Canon.FacetComplex

namespace Canon.WhiteheadOctagon

/-- The vertex of the cone. -/
def coneVertex : ℕ := 156

/-- The starrings that halve the edges leaving the link. -/
def halves : List (ℕ × List (ℕ × ℚ)) :=
  halved.map fun h => (h.1, [(h.2.1, 1 / 2), (h.2.2, 1 / 2)])

/-- The vertices of the link. -/
def linkVertices : ℕ := link.foldr (· ||| ·) 0

/-- The midpoints of the halved edges. -/
def midpoints : ℕ := maskOf (halved.map fun h => h.1)

/-- The moves fix the link. -/
theorem applyMoves_linkMoves :
    applyMoves bound linkMoves (subdivided, link) = some (reduced, link) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- Coning off is allowed. -/
theorem canConeOff_link : canConeOff bound coneVertex linkVertices midpoints reduced link
    halvedFacets halves midpointWitness = true :=
  canConeOff_of_checkConeOff (by decide +kernel)

/-- The tetrahedra kept have the faces of the cone. -/
theorem coversFaces_coned :
    coversFaces coned (coneFacets coneVertex linkVertices midpoints halvedFacets) coneWitness =
        true ∧
      coversFaces (coneFacets coneVertex linkVertices midpoints halvedFacets) coned
        conedPositions = true :=
  ⟨coversFaces_of_checkFaces (by decide +kernel), coversFaces_of_checkFaces (by decide +kernel)⟩

/-- The moves simplify the cone and fix its vertex. -/
theorem applyMoves_coneMoves : applyMoves bound coneMoves (coned, [2 ^ coneVertex]) =
    some (simplified, [2 ^ coneVertex]) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- The open solid torus without the Whitehead pattern is the simplified complex less the cone
vertex. -/
theorem nonempty_homeomorph_simplified :
    Nonempty ((SolidTorus.openPart \ whiteheadPattern : Set SolidTorus) ≃ₜ
      (realization bound simplified \ realization bound [2 ^ coneVertex] : Set (ℕ → ℝ))) := by
  obtain ⟨hsub, hsup⟩ := coversFaces_coned
  obtain ⟨d⟩ := nonempty_homeomorph_complement_link
  obtain ⟨a⟩ := (isPairHomeomorphic_of_applyMoves applyMoves_linkMoves).nonempty_homeomorph_diff
  obtain ⟨c⟩ := nonempty_homeomorph_coneOff canConeOff_link
  obtain ⟨b⟩ := (isPairHomeomorphic_of_applyMoves applyMoves_coneMoves).nonempty_homeomorph_diff
  have heq : realization bound (coneFacets coneVertex linkVertices midpoints halvedFacets) =
      realization bound coned :=
    (realization_subset_of_coversFaces hsub).antisymm
      (realization_subset_of_coversFaces hsup)
  exact ⟨d.trans (a.symm.trans (c.symm.trans
    ((Homeomorph.setCongr (by rw [heq])).trans b.symm)))⟩

end Canon.WhiteheadOctagon

end
