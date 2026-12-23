import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Triangulation.Base
import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Triangulation.Recognition
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceLabelling

/-!
# Chords of the base triangulation

Seen from itself a triangulation is the Farey tessellation: lifts of its edges join the ends of
Farey edges.

## Main results

* `Canon.IdealTriangulation.isEdge_of_liftJoins_edge`
-/

noncomputable section

open Set

namespace Canon.IdealTriangulation

open ModularWord FareyCusp TriangleGluing

variable {S : MarkedSurface} (T : IdealTriangulation S) [TopologicalSpace ModularWord]
  [DiscreteTopology ModularWord]

/-- The chords of lifts of the edges of the base triangulation are Farey edges. -/
lemma isEdge_of_liftJoins_edge {i : Fin T.numEdges} {L : ℝ → T.CrossingSpace T.fareyCocycle}
    {c c' : T.Cusp T.fareyCocycle} (h : T.LiftJoins T.fareyCocycle (T.edge i) L c c') :
    IsEdge (T.cuspFarey c) (T.cuspFarey c') := by
  have hmem : s(c, c') ∈ T.cuspPairs T.fareyCocycle (T.edge i) := ⟨L, c, c', h, rfl⟩
  rw [← T.side_primaryDart i, T.cuspPairs_edge] at hmem
  obtain ⟨b, hb⟩ := hmem
  have he := isEdge_corner b ((show ∀ k : Fin 3, k ≠ k + 1 by decide) (T.primaryDart i).2)
  rcases Sym2.eq_iff.1 hb with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [← e₁, ← e₂]
  exacts [he, he.symm]

end Canon.IdealTriangulation

end
