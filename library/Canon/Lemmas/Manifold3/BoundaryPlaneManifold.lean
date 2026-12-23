/-
Manifolds glued along open subspaces; a cusped hyperbolic 3-manifold with a boundary plane.
-/
import Canon.Lemmas.Hyperbolic.BoundarylessModel
import Canon.Lemmas.Manifold3.BoundaryPlane
import Canon.Lemmas.TopManifold.Basic

/-!
# Glued spaces that are manifolds

Two manifolds of the same dimension glued along a common open subspace form a manifold as soon
as the glued space is Hausdorff: the two pieces are open in it, so every point has a chart, and
the glued space is second countable as the union of two second countable open subspaces.

## Main statements

* `GluedSpace.isTopologicalManifold_of_isOpenEmbedding`: gluing manifolds along open embeddings.
* `Hyperbolic.CompleteStructure.isTopologicalManifold`: a Hausdorff space with a complete
  hyperbolic structure is a 3-manifold.
* `Manifold3.isTopologicalManifold_glued_cuspChart`: a cusped hyperbolic 3-manifold with a
  boundary plane attached in a cusp is a 3-manifold with boundary.
-/

open Set Topology Function

namespace GluedSpace

universe u v w

variable {A : Type u} {B : Type v} {N : Type w} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace N] {a : N → A} {b : N → B}

/-- Gluing two manifolds of dimension `n` along open embeddings gives a manifold of dimension
`n`, provided that the glued space is Hausdorff. -/
theorem isTopologicalManifold_of_isOpenEmbedding {n : ℕ} [NeZero n] [T2Space (GluedSpace a b)]
    (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)
    (hA : TopManifold.IsTopologicalManifold n A) (hB : TopManifold.IsTopologicalManifold n B) :
    TopManifold.IsTopologicalManifold n (GluedSpace a b) := by
  have hinl := isOpenEmbedding_inl_of_isOpenEmbedding ha hb
  have hinr := isOpenEmbedding_inr_of_isOpenEmbedding ha hb
  have := hA.secondCountableTopology
  have := hB.secondCountableTopology
  have : SecondCountableTopology (GluedSpace a b) := by
    have h : ∀ i : Bool,
        SecondCountableTopology ↥(cond i (range (inl a b)) (range (inr a b))) := by
      rintro (_ | _)
      · exact hinr.isEmbedding.toHomeomorph.symm.secondCountableTopology
      · exact hinl.isEmbedding.toHomeomorph.symm.secondCountableTopology
    refine TopologicalSpace.secondCountableTopology_of_countable_cover
      (U := fun i : Bool => cond i (range (inl a b)) (range (inr a b))) ?_ ?_
    · rintro (_ | _)
      · exact hinr.isOpen_range
      · exact hinl.isOpen_range
    · refine eq_univ_of_forall fun x => ?_
      rcases exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · exact mem_iUnion.2 ⟨true, p, rfl⟩
      · exact mem_iUnion.2 ⟨false, q, rfl⟩
  refine TopManifold.isTopologicalManifold_of_forall_exists_chart fun x => ?_
  rcases exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨Φ, hΦ⟩ := hA.exists_halfSpace_chart p
    have : Nonempty A := ⟨p⟩
    refine ⟨(hinl.toOpenPartialHomeomorph (inl a b)).symm.trans Φ, ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨⟨p, mem_univ _, rfl⟩, ?_⟩
    rw [mem_preimage, hinl.toOpenPartialHomeomorph_left_inv]
    exact hΦ
  · obtain ⟨Φ, hΦ⟩ := hB.exists_halfSpace_chart q
    have : Nonempty B := ⟨q⟩
    refine ⟨(hinr.toOpenPartialHomeomorph (inr a b)).symm.trans Φ, ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨⟨q, mem_univ _, rfl⟩, ?_⟩
    rw [mem_preimage, hinr.toOpenPartialHomeomorph_left_inv]
    exact hΦ

end GluedSpace

namespace Hyperbolic.CompleteStructure

/-- A Hausdorff space that carries a complete hyperbolic structure is a topological manifold of
dimension 3: it is an open continuous image of hyperbolic 3-space, hence second countable, and
the local sections of the projection are charts. -/
theorem isTopologicalManifold {X : Type*} [TopologicalSpace X] [T2Space X]
    (S : CompleteStructure X) : TopManifold.IsTopologicalManifold 3 X := by
  have : SecondCountableTopology X :=
    (S.proj_isOpenMap.isQuotientMap S.proj_continuous S.proj_surj).secondCountableTopology
      S.proj_isOpenMap
  exact TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
    ⟨S.halfSpaceChart x, S.mem_halfSpaceChart_source x⟩

end Hyperbolic.CompleteStructure

namespace Manifold3

open Hyperbolic Hyperbolic.UpperHalfSpace

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- A cusped hyperbolic 3-manifold with a boundary plane attached in a cusp is a topological
manifold of dimension 3 with boundary. -/
theorem isTopologicalManifold_glued_cuspChart (S : CompleteStructure X)
    {G : Circle × Circle × Ici (1 : ℝ) → X} (hG : IsClosedEmbedding G) :
    TopManifold.IsTopologicalManifold 3 (GluedSpace (cuspChart G) toHalfSpace) :=
  have := t2Space_glued_halfSpace (isOpenEmbedding_cuspChart S hG)
    (exists_nhds_forall_cuspChart_notMem hG)
  GluedSpace.isTopologicalManifold_of_isOpenEmbedding (isOpenEmbedding_cuspChart S hG)
    isOpenEmbedding_toHalfSpace S.isTopologicalManifold TopManifold.isTopologicalManifold_halfSpace

end Manifold3
