import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Certificate.PathData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Certificate.TableData
import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.OfFacets

/-!
# From the reduced complex to three ideal tetrahedra

The reduced complex less its cone vertex is a space of glued tetrahedra, which checked moves turn
into three tetrahedra with all corners ideal.
-/

namespace Canon.FiveTwo.Certificate

open GluedTetrahedra

open FacetComplex in
/-- The sorted facets are those of the reduced complex. -/
theorem isPairHomeomorphic_sorted :
    IsPairHomeomorphic 192 sortedFacets apex reducedFacets apex :=
  have h : reducedFacets.all sortedFacets.contains = true ∧
      sortedFacets.all reducedFacets.contains = true := by decide +kernel
  isPairHomeomorphic_of_mem (fun t => by
    simp only [List.all_eq_true, List.contains_iff_mem] at h
    exact ⟨h.2 t, h.1 t⟩) fun _ => Iff.rfl

/-- The table fits the reduced complex. -/
theorem checkFacets_reduced :
    checkFacets 192 63 sortedFacets vertexLists reducedTable = true := by
  decide +kernel

/-- Step 1 is allowed and gives this result. -/
theorem tableStep1 : checkMoves tableMoves1 reducedTable tableAfter1 = true := by
  decide +kernel

/-- Step 2 is allowed and gives this result. -/
theorem tableStep2 : checkMoves tableMoves2 tableAfter1 tableAfter2 = true := by
  decide +kernel

/-- Step 3 is allowed and gives this result. -/
theorem tableStep3 : checkMoves tableMoves3 tableAfter2 idealTable = true := by
  decide +kernel

/-- The steps together. -/
theorem nonempty_homeomorph_idealTable :
    Nonempty (Space reducedTable ≃ₜ Space idealTable) := by
  obtain ⟨e1⟩ := nonempty_homeomorph_of_checkMoves tableStep1
  obtain ⟨e2⟩ := nonempty_homeomorph_of_checkMoves tableStep2
  obtain ⟨e3⟩ := nonempty_homeomorph_of_checkMoves tableStep3
  exact ⟨(e1.trans e2).trans e3⟩

end Canon.FiveTwo.Certificate
