import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold

/-!
# Subspaces which agree near a point

A subspace which agrees near each of its points with a manifold with boundary is one, and the
boundary is the same there.

## Main results

* `Canon.mem_manifoldBoundary_iff_of_inter_eq`
* `Canon.isTopologicalManifoldWithBoundary_of_locally_eq`
-/

open Set Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] {A B O : Set X} {n : ℕ}

private theorem isOpenEmbedding_inclusion_inter (hO : IsOpen O) :
    IsOpenEmbedding (inclusion (inter_subset_left : A ∩ O ⊆ A)) :=
  ⟨IsEmbedding.inclusion _, by
    rw [range_inclusion]
    convert hO.preimage continuous_subtype_val using 1
    ext y
    exact ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩⟩

/-- Subspaces which agree near a point have it on both boundaries or on neither. -/
theorem mem_manifoldBoundary_iff_of_inter_eq (hO : IsOpen O) (h : A ∩ O = B ∩ O) {x : X}
    (hxO : x ∈ O) (hxA : x ∈ A) (hxB : x ∈ B) :
    (⟨x, hxA⟩ : A) ∈ manifoldBoundary n A ↔ (⟨x, hxB⟩ : B) ∈ manifoldBoundary n B := by
  let y : (A ∩ O : Set X) := ⟨x, hxA, hxO⟩
  have hB : IsOpenEmbedding (inclusion (inter_subset_left : B ∩ O ⊆ B) ∘ Homeomorph.setCongr h) :=
    (isOpenEmbedding_inclusion_inter hO).comp (Homeomorph.isOpenEmbedding _)
  exact (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := n)
    (isOpenEmbedding_inclusion_inter hO) y).trans
      (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := n) hB y).symm

/-- A subspace which agrees near each of its points with a manifold with boundary is one. -/
theorem isTopologicalManifoldWithBoundary_of_locally_eq [T2Space X] [SecondCountableTopology X]
    [NeZero n]
    (h : ∀ x ∈ A, ∃ O B : Set X, IsOpen O ∧ x ∈ O ∧ A ∩ O = B ∩ O ∧
      IsTopologicalManifoldWithBoundary n B) :
    IsTopologicalManifoldWithBoundary n A := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  obtain ⟨O, B, hO, hxO, he, hB⟩ := h x x.2
  have hM : IsTopologicalManifoldWithBoundary n (A ∩ O : Set X) :=
    hB.of_isOpenEmbedding
      ((isOpenEmbedding_inclusion_inter hO).comp (Homeomorph.setCongr he).isOpenEmbedding)
  obtain ⟨c, hc⟩ := hM.exists_chart ⟨x, x.2, hxO⟩
  have hi := isOpenEmbedding_inclusion_inter (A := A) hO
  have : Nonempty (A ∩ O : Set X) := ⟨⟨x, x.2, hxO⟩⟩
  refine ⟨(hi.toOpenPartialHomeomorph _).symm.trans c, ⟨⟨⟨x, x.2, hxO⟩, mem_univ _, rfl⟩, ?_⟩⟩
  show (hi.toOpenPartialHomeomorph _).symm x ∈ c.source
  rw [show x = inclusion inter_subset_left (⟨x, x.2, hxO⟩ : (A ∩ O : Set X)) from rfl,
    hi.toOpenPartialHomeomorph_left_inv]
  exact hc

end Canon
