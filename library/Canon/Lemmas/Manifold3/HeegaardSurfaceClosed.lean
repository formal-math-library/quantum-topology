/-
The Heegaard surface of a Heegaard splitting is a closed topological surface.
-/
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.Surface.StandardModel

/-!
# The Heegaard surface is a closed manifold

The intersection of the two pieces of a Heegaard splitting is compact and is homeomorphic to the
standard closed surface, which has planar charts.

## Main results

* `Manifold3.IsHeegaardSplitting.isClosedManifold_inter`: the Heegaard surface, with the subspace
  topology, is a closed manifold of dimension two.
-/

namespace Manifold3.IsHeegaardSplitting

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

/-- The Heegaard surface, with the subspace topology, is a closed manifold of dimension two. -/
theorem isClosedManifold_inter (h : IsHeegaardSplitting g H₁ H₂) :
    TopManifold.IsClosedManifold 2 ↥(H₁ ∩ H₂) := by
  have : CompactSpace ↥(H₁ ∩ H₂) :=
    isCompact_iff_compactSpace.1 (h.isCompact_fst.inter_right h.isClosed_snd)
  obtain ⟨e⟩ := h.nonempty_homeomorph_inter_standard
  refine TopManifold.isClosedManifold_of_compactSpace fun x => ?_
  obtain ⟨φ, hφ⟩ := Surface.StandardModel.exists_chart g (e x)
  exact ⟨e.toOpenPartialHomeomorph.trans φ, ⟨trivial, hφ⟩⟩

end Manifold3.IsHeegaardSplitting
