/-
The trace of one framed sphere as the trace of a family.
-/
import Canon.Manifold.SurgeryTrace.Link

/-!
# The trace of one framed sphere

The trace of the surgery along one framed sphere is the trace of the family of this sphere alone.

## Main results

* `Manifold.FramedSphere.Embedding.IsTraceWith.isLinkTraceWith`.
-/

open scoped Manifold ContDiff
open Set

namespace Manifold.FramedSphere.Embedding

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W]
  {o : Orientation (𝓡 n) M} {k m : ℕ} {S : FramedSphere.Embedding o k m}
  {oN : Orientation (𝓡 n) N} {oW : Orientation (𝓡∂ (n + 1)) W} {j : M ⊕ N → W}
  {c : M × unitInterval → W}
  {h : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m) → W}

/-- The trace of one framed sphere is the trace of the family of this sphere alone. -/
theorem IsTraceWith.isLinkTraceWith (hS : S.IsTraceWith oN oW j c h) :
    IsLinkTraceWith (fun _ : Fin 1 => S) oN oW j c fun _ => h := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, i, B, hB, hi⟩ := hS
  refine ⟨h1, fun _ => h2, fun _ => h3, fun a b hab => (hab (Subsingleton.elim a b)).elim,
    by rwa [iUnion_const], fun _ => h5, fun _ => h6, ?_, fun _ => h8, h9, h10, h11, h12, i,
    fun _ => B, fun _ => hB, ?_⟩
  · simpa only [exists_const] using h7
  · simpa only [iUnion_const, forall_const] using hi

end Manifold.FramedSphere.Embedding
