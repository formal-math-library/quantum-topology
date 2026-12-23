/-
Interiors of manifolds with boundary: their charts, and simple connectivity.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Loops
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldCircle

/-!
# Interiors of manifolds with boundary

An open set of interior points is a manifold without boundary, one of dimension one has arcs, and
the interior of a simply connected surface with boundary is simply connected.

## Main results

* `Canon.manifoldInterior_coe_eq_univ`
* `Canon.hasArcs_of_manifoldInterior_eq_univ`
* `Canon.IsTopologicalManifoldWithBoundary.simplyConnectedSpace_manifoldInterior`
-/

noncomputable section

open Set Topology

namespace Canon

/-- An open set of interior points has no boundary. -/
theorem manifoldInterior_coe_eq_univ {n : ℕ} {M : Type*} [TopologicalSpace M] {U : Set M}
    (hU : IsOpen U) (hsub : U ⊆ manifoldInterior n M) : manifoldInterior n U = univ :=
  eq_univ_of_forall fun x => by
    have : Nonempty U := ⟨x⟩
    exact (OpenPartialHomeomorph.mem_manifoldInterior_iff
      (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph) (by simp)).2 (hsub x.2)

/-- A one-manifold without boundary has arcs. -/
theorem hasArcs_of_manifoldInterior_eq_univ {M : Type*} [TopologicalSpace M]
    (h : manifoldInterior 1 M = univ) : HasArcs M := fun p => by
  obtain ⟨c, hc⟩ : p ∈ manifoldInterior 1 M := h ▸ mem_univ p
  let φ : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  let d := c.trans φ.toOpenPartialHomeomorph
  have hd : p ∈ d.source := ⟨hc, trivial⟩
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 d.open_target (d p) (d.map_source hd)
  let ν : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.univBall (d p) r
  have hνs : ∀ t, t ∈ ν.source := fun t => by
    rw [OpenPartialHomeomorph.univBall_source]
    exact mem_univ t
  let k := ν.trans d.symm
  refine ⟨k, k.isOpenEmbedding (eq_univ_of_forall fun t => ⟨hνs t,
    hrT (OpenPartialHomeomorph.univBall_target (d p) hr ▸ ν.map_source (hνs t))⟩), 0, ?_⟩
  show d.symm (ν 0) = p
  rw [OpenPartialHomeomorph.univBall_apply_zero, d.left_inv hd]

/-- The interior of a simply connected surface with boundary is simply connected. -/
theorem IsTopologicalManifoldWithBoundary.simplyConnectedSpace_manifoldInterior {M : Type*}
    [TopologicalSpace M] [SimplyConnectedSpace M] (h : IsTopologicalManifoldWithBoundary 2 M) :
    SimplyConnectedSpace (manifoldInterior 2 M) := by
  have hE : HasPlaneCharts (manifoldInterior 2 M) := hasPlaneCharts_of_manifoldInterior_eq_univ
    (manifoldInterior_coe_eq_univ isOpen_manifoldInterior subset_rfl)
  have := hE.locallyPathConnectedSpace
  have : PathConnectedSpace M := inferInstance
  have : ConnectedSpace (manifoldInterior 2 M) := Subtype.connectedSpace
    ⟨h.dense_manifoldInterior.nonempty, h.isPreconnected_manifoldInterior⟩
  have : PathConnectedSpace (manifoldInterior 2 M) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x γ => ?_⟩
  refine Path.Homotopic.Quotient.eq.1 ?_
  exact (fundamentalGroup_map_injective_iff _ _).1 (h.interior_map_injective x)
    (Path.Homotopic.Quotient.mk γ) (Subsingleton.elim _ _)

end Canon
