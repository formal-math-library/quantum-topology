import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.ManifoldDimension
import Canon.Other.Proofs.Manifold.Triangulation.Smooth

/-!
# The cells of a triangulated manifold

An open cell of the cell structure of a triangulation that meets the set of a simplex on some
vertices lies in it, and a triangulated closed 3-manifold has no cells of dimension above three.

## Main results

* `Canon.SmoothTriangulation.openCell_subset_simplex`
* `Canon.isEmpty_cell_of_three_lt`
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- An open cell that meets the full subcomplex on some vertices lies in it. -/
theorem SmoothTriangulation.openCell_subset_simplex [IsManifold (𝓡 3) 1 M]
    [CWComplex (univ : Set M)] {T : SmoothTriangulation 3 M} (hT : T.IsCellStructure)
    (Q : Finset (Fin T.numVertices)) {a : Σ n, RelCWComplex.cell (univ : Set M) n}
    (h : (RelCWComplex.openCell a.1 a.2 ∩ T.simplex Q).Nonempty) :
    RelCWComplex.openCell a.1 a.2 ⊆ T.simplex Q := by
  obtain ⟨cell, hcell⟩ := hT
  rw [(hcell a).2] at h ⊢
  obtain ⟨p, ⟨y, hy, rfl⟩, z, hz, hzy⟩ := h
  obtain rfl := T.homeo.injective hzy
  have hsQ : (cell a).1 ⊆ Q := fun v hv => by
    by_contra hvQ
    have h1 := hy.2 v hv
    rw [hz.2 v hvQ] at h1
    exact lt_irrefl _ h1
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, closedSimplex_mono hsQ hw.1, rfl⟩

/-- A finite cell structure on a closed 3-manifold has no cells of dimension above three. -/
theorem isEmpty_cell_of_three_lt [T2Space M] [CompactSpace M] [CWComplex (univ : Set M)]
    [RelCWComplex.Finite (univ : Set M)] {m : ℕ} (hm : 3 < m) :
    IsEmpty (RelCWComplex.cell (univ : Set M) m) :=
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  isEmpty_cell_of_lt (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    manifoldInterior_eq_univ_of_chartedSpace) hm

end Canon

end
