/-
A surface is boundary-parallel if and only if it can be isotoped into the boundary.
-/
import Canon.Lemmas.Manifold3.Proofs.BoundaryIsotopy.OfIsotopy
import Canon.Lemmas.Manifold3.Proofs.BoundaryIsotopy.ToIsotopy

/-!
# Boundary-parallel surfaces and isotopies into the boundary

A properly embedded compact surface in a compact 3-manifold is boundary-parallel, that is, an
embedded product region leads from it into the boundary, if and only if a smooth isotopy moves it
into the boundary.

## Main results

* `Manifold3.isBoundaryParallel_range_iff_exists_isotopy`
-/

open Function Set
open scoped Manifold ContDiff

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {S : Type*} [TopologicalSpace S]
  [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **A surface is boundary-parallel if and only if it can be isotoped into the boundary.**  Let `i`
be a smooth embedding of a compact surface `S` in a compact 3-manifold `M` such that the points of
`S` on the boundary of `M` are its own boundary points.  An isotopy into the boundary is a smooth
family `F` of embeddings of `S`, that is, of injective maps with injective derivatives, that starts
at `i` and ends in the boundary of `M`, and in which the boundary of `S` slides in that of `M`. -/
theorem isBoundaryParallel_range_iff_exists_isotopy {i : S → M}
    (hi : Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ 3) ∞ i)
    (hib : i ⁻¹' (𝓡∂ 3).boundary M = (𝓡∂ 2).boundary S) :
    IsBoundaryParallel (range i) ↔ ∃ F : ℝ → S → M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ (fun p : ℝ × S => F p.1 p.2)
        (Icc 0 1 ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Injective (F t) ∧
        (∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) (F t) x)) ∧
        ∀ x ∈ (𝓡∂ 2).boundary S, F t x ∈ (𝓡∂ 3).boundary M) ∧
      F 0 = i ∧ ∀ x, F 1 x ∈ (𝓡∂ 3).boundary M := by
  refine ⟨fun h => ?_, fun ⟨F, hF, hFt, hF0, hF1⟩ => isBoundaryParallel_range_of_isotopy ⟨hi, hib⟩
    hF (fun t ht => (hFt t ht).1) (fun t ht => (hFt t ht).2.1) hF0 (fun t ht => (hFt t ht).2.2) hF1⟩
  obtain ⟨F, hF, hFi, hFd, hF0, hFb, hF1⟩ := exists_isotopy_of_isBoundaryParallel ⟨hi, hib⟩ h
  exact ⟨F, hF, fun t ht => ⟨hFi t ht, hFd t ht, hFb t ht⟩, hF0, hF1⟩

end Manifold3
