/-
Haken, Hemion and Matveev: homeomorphism of Haken manifolds is decidable.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CodeMatching
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DatumAssembly
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.KindsPair
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SplitCover
import Canon.Manifold3.TopologicalHaken.Statements

/-!
# Homeomorphism of Haken manifolds is decidable

Two searches decide whether two triangulated Haken manifolds are homeomorphic.

## Main results

* `Manifold3.exists_algorithm_haken_homeomorphic_proved`.
-/

noncomputable section

set_option synthInstance.maxSize 4096

open LowDimensionalTopology

namespace Manifold3

/-- **Haken, Hemion, Matveev**: homeomorphism is decidable among triangulated Haken manifolds.

Route: the cut along compressing discs is the existence of a searchable decomposition into
pieces with injective boundary in colours (`DiscDatum.exists_isDecomposition`); homeomorphic
manifolds have matching codes (`DiscDatum.isMatched_code_of_homeomorph`) and matching codes give
homeomorphic manifolds (`DiscDatum.nonempty_homeomorph_of_isMatched`).  Waldhausen's theorem turns
an isomorphism of the groups of two pieces that respects boundary, colours and cup pairings into a
homeomorphism (`signedHomeo_of_mulEquiv`, from `exists_homeomorph_of_boundary_pairing`).  The JSJ
decomposition is a least torus decomposition of the double of a piece, with its flip
(`exists_isTorusDecomposition_minimal_proved`): a piece is an interval bundle, read from its
boundary (`IBundle.bundleSame_iff_signedHomeo`), or is closed and special, told by its group, or
has a graph of groups as its code (`ClosedSplit.exists_closed_dispatch`,
`Refuter.exists_splitCode`, `Chambers.exists_chamberCode`).  The classification of Seifert
manifolds enters as the comparisons of vertical and horizontal vertices (`Refuter.verticalPair`,
`Refuter.horizontalPairs`).  Departures: two searches run side by side, one for homeomorphisms and
one for refutations (`exists_algorithm_haken_homeomorphic_of_refuter`,
`Refuter.exists_pieceRefuter_of_split`), in place of one procedure; in place of hierarchies,
boundary patterns and the finiteness of surfaces in simple manifolds, a simple vertex is a lattice
by geometrisation (`seifertFibration_or_completeStructure_of_toral`) and two lattices are compared
by rigidity (`Refuter.latticePair`); so Hemion's solution of the conjugacy problem for surface
homeomorphisms is not used: fibred simple manifolds are lattices as well. -/
theorem exists_algorithm_haken_homeomorphic_proved :
    ∃ f : (ℕ × List (List ℕ)) × (ℕ × List (List ℕ)) →. Bool, Partrec f ∧
      ∀ c₁ c₂ : ℕ × List (List ℕ), IsTopologicalHaken (tetrahedraSpace c₁) →
        IsTopologicalHaken (tetrahedraSpace c₂) →
        ∃ b : Bool, b ∈ f (c₁, c₂) ∧
          (b = true ↔ Nonempty (tetrahedraSpace c₁ ≃ₜ tetrahedraSpace c₂)) :=
  exists_algorithm_haken_homeomorphic_of_refuter
    (fun _ _ _ _ hc hd hD hE ⟨h⟩ =>
      DiscDatum.isMatched_code_of_homeomorph hc hd hD hE h)
    (Refuter.exists_pieceRefuter_of_split fun _ hx hs hfin =>
      Refuter.exists_splitCode hx hs hfin)

end Manifold3
