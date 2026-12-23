import Canon.Other.Proofs.Lemmas.Knot.WhiteheadDouble.Coned
import Canon.Other.Proofs.Lemmas.Knot.WhiteheadDouble.TableMoves
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Unfold
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.WhiteheadOctahedron.Volume
import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.OfFacets

/-!
# The Whitehead link complement is the ideal octahedron with its faces paired

The open solid torus without the Whitehead pattern is homeomorphic to the four glued ideal
tetrahedra of the regular octahedron, so it has hyperbolic volume `8 Λ(π/4)`.

## Main results

* `Canon.WhiteheadOctagon.nonempty_homeomorph_glued`
* `Canon.WhiteheadOctagon.hasHyperbolicVolume_openPart_diff_whiteheadPattern`
-/

noncomputable section

open Set Real Canon.FacetComplex Canon.GluedTetrahedra

namespace Canon.WhiteheadOctagon

open UpperHalfSpace3

/-- The corners of each tetrahedron of the simplified complex, in increasing order. -/
def facetVertices : List (List ℕ) := simplified.map fun t => (List.range bound).filter t.testBit

/-- The table describes the simplified complex. -/
theorem checkFacets_simplified :
    checkFacets bound coneVertex simplified facetVertices complexTable = true := by
  decide +kernel

/-- The moves lead to the octahedron. -/
theorem checkMoves_complexTable : checkMoves tableMoves complexTable octahedronTable = true := by
  decide +kernel

/-- The last table is that of the gluing, all corners ideal. -/
theorem octahedronTable_spec : octahedronTable.length = 4 ∧
    (∀ (i : Fin 4) a, target octahedronTable i a = (WhiteheadOctahedron.neighbour i a).val) ∧
    (∀ (i : Fin 4) a b, across octahedronTable i a b = WhiteheadOctahedron.perm i a b) ∧
    ∀ (i : Fin 4) a, isIdeal octahedronTable i a := by
  decide +kernel

/-- The open solid torus without the Whitehead pattern is the glued ideal octahedron. -/
theorem nonempty_homeomorph_glued :
    Nonempty ((SolidTorus.openPart \ whiteheadPattern : Set SolidTorus) ≃ₜ
      Quot WhiteheadOctahedron.gluing.Glue) := by
  obtain ⟨a⟩ := nonempty_homeomorph_simplified
  obtain ⟨b⟩ := nonempty_homeomorph_of_checkFacets checkFacets_simplified
  obtain ⟨c⟩ := nonempty_homeomorph_of_checkMoves checkMoves_complexTable
  obtain ⟨hlen, hn, hp, hi⟩ := octahedronTable_spec
  obtain ⟨d⟩ := IdealGluing.nonempty_homeomorph_space WhiteheadOctahedron.gluing hlen hn hp hi
  exact ⟨a.trans (b.trans (c.trans d))⟩

/-- The open solid torus without the Whitehead pattern has hyperbolic volume `8 Λ(π/4)`. -/
theorem hasHyperbolicVolume_openPart_diff_whiteheadPattern :
    HasHyperbolicVolume ↥(SolidTorus.openPart \ whiteheadPattern)
      (8 * lobachevsky (π / 4)) :=
  let ⟨e⟩ := nonempty_homeomorph_glued
  WhiteheadOctahedron.hasHyperbolicVolume_glued.congr e.symm

end Canon.WhiteheadOctagon

end
