/-
Embeddings of open parts of a manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.Space

/-!
# Embeddings of parts

An embedding of a manifold in a Euclidean space restricts to the open parts of the manifold, so a
part which is compact has compactified configuration spaces of its own.

## Main definitions

* `QuantisationTheory.BVBFV.EuclideanEmbedding.restrict`: the embedding of an open part.

This file contains auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- The embedding of an open part of the manifold. -/
def EuclideanEmbedding.restrict (e : EuclideanEmbedding n N) (U : TopologicalSpace.Opens N) :
    EuclideanEmbedding n U where
  dim := e.dim
  toFun x := e.toFun x
  contMDiff := e.contMDiff.comp contMDiff_subtype_val
  isEmbedding := e.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  injective_mfderiv x := by
    have h := HasMFDerivAt.comp x
      ((e.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt (x := (x : N)))
      ((contMDiff_subtype_val (I := 𝓡 n) (n := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [Manifold.mfderiv_opens_subtype_val] at h
    rw [show mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin e.dim)) (fun x : U => e.toFun x) x = _
      from h.mfderiv]
    exact e.injective_mfderiv x

end QuantisationTheory.BVBFV

end
