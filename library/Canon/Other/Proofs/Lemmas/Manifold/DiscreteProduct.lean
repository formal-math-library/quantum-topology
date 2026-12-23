import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Products with discrete spaces

A manifold with boundary times a countable discrete space is a manifold with boundary of the same
dimension.
-/

namespace Canon

open Topology

variable {n : ℕ} [NeZero n] {M D : Type*} [TopologicalSpace M] [TopologicalSpace D]

/-- The product of an `n`-manifold with boundary and a second countable discrete space is an
`n`-manifold with boundary. -/
theorem IsTopologicalManifoldWithBoundary.prod_discrete [DiscreteTopology D]
    [SecondCountableTopology D] (h : IsTopologicalManifoldWithBoundary n M) :
    IsTopologicalManifoldWithBoundary n (M × D) := by
  have := h.t2Space
  have := h.secondCountable
  refine ⟨inferInstance, inferInstance, fun ⟨x, d⟩ => ?_⟩
  obtain ⟨e, he⟩ := h.exists_chart x
  have hr : Set.range (fun y : M => (y, d)) = Prod.snd ⁻¹' {d} := by
    ext ⟨y, c⟩; simp [eq_comm]
  have hj : IsOpenEmbedding fun y : M => (y, d) :=
    ⟨isEmbedding_prodMkLeft d, hr ▸ (isOpen_discrete _).preimage continuous_snd⟩
  have : Nonempty M := ⟨x⟩
  refine ⟨(hj.toOpenPartialHomeomorph _).symm.trans e, ?_⟩
  refine ⟨⟨x, Set.mem_univ x, rfl⟩, ?_⟩
  have hl := hj.toOpenPartialHomeomorph_left_inv (x := x)
  simpa [hl] using he

end Canon
