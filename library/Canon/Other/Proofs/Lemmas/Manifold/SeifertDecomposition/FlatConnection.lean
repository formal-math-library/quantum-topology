import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.FlatInvariant
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.SectorData

/-!
# Flat connections of realisable tuples

Each realisable tuple of a sector of the lattice sum of a Seifert decomposition is met by a flat
`SU(n)`-connection, whose Chern–Simons invariant gives the phase of the tuple.

## Main results

* `Canon.SeifertDecomposition.exists_flatConnection_of_isRealisable`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.SeifertDecomposition

variable {M : ClosedOrientedManifold 3} (D : SeifertDecomposition M) {n : ℕ}

/-- A realisable tuple is the phase of the Chern–Simons invariant of a flat connection. -/
theorem exists_flatConnection_of_isRealisable (hn : 2 ≤ n) (hs : 2 ≤ D.count + 2 * D.genus)
    (j : Fin n) (t : ∀ i, Fin ((SeifertSumData.sector n D.genus D.p D.q hs j).terms i))
    (ht : (SeifertSumData.sector n D.genus D.p D.q hs j).IsRealisable t) :
    ∃ (A : MatrixOneForm (𝓡 3) M.carrier n) (s : ℝ), IsSUConnection A ∧ IsFlatConnection A ∧
      IsChernSimonsInvariant M.orientation A s ∧
      AddCircle.toCircle (s : UnitAddCircle) =
        (SeifertSumData.sector n D.genus D.p D.q hs j).tuplePhase t := by
  obtain ⟨d, hd⟩ := D.exists_flatData_of_isRealisable hs j t ht
  exact ⟨d.form, _, d.isSUConnection_form, d.isFlatConnection_form,
    d.isChernSimonsInvariant_form hn, hd⟩

end Canon.SeifertDecomposition

end
