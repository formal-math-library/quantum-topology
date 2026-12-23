/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.CollectionKinds
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.CoreWeights
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.CurveKinds
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.ModelValues
import Canon.MarkedSurface.BandGraph.Proofs.Bracelets

/-!
# The bases of bangles at one seed

At one seed of full rank the cluster variables are those of the arcs, every essential loop has one
loop element, and the products over compatible collections are a basis of the cluster algebra.

## Main results

* `MarkedSurface.bangles_basis_at`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace MarkedSurface

open ClusterAlgebra Cluster

universe u v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- The conclusions of the bangles basis at one seed of full rank. -/
theorem bangles_basis_at {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card) {n : ℕ}
    {T : Fin n → Arc (𝓡∂ 2) M} (hT : Injective T) (hTri : IsIdealTriangulation (range T))
    (R : Realisation o T) {m : ℕ} {P : Type u} [CoefficientSemifield P] {gen : Fin m → P}
    (hgen : IsTropicalSemifield gen) {F : Type v} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    {S₀ : SemifieldSeed P F (Fin n)} {C : Matrix (Fin m) (Fin n) ℤ} (hB₀ : S₀.B = R.matrix)
    (hy₀ : ∀ j, S₀.y j = ∏ i, gen i ^ C i j)
    (hrank : ((Matrix.fromRows S₀.B C).map (fun z : ℤ => (z : ℚ))).rank = n) :
    (∃ φ, IsClusterArcCorrespondence T S₀ φ ∧ Bijective fun z => (φ z).arc) ∧
    (∀ ℓ : EssentialLoop (𝓡∂ 2) M,
      ∃! z, ∃ ζ, ℓ.IsParametrisation ζ ∧ IsLoopElement R S₀ ζ 0 z) ∧
    ∀ (φ : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M)
      (a : Arc (𝓡∂ 2) M → F) (u : EssentialLoop (𝓡∂ 2) M → F),
      IsClusterArcCorrespondence T S₀ φ → (∀ z, a (φ z).arc = z.1) →
      (∀ ℓ, ∃ ζ, ℓ.IsParametrisation ζ ∧ IsLoopElement R S₀ ζ 0 (u ℓ)) →
      (∀ i, a (T i) = S₀.x i) ∧
      (∀ μ, CompatibleCollection.bangleProd a u μ ∈ S₀.clusterAlgebra) ∧
      Injective (CompatibleCollection.bangleProd a u) ∧
      LinearIndependent (MonoidAlgebra ℤ P) (CompatibleCollection.bangleProd a u) ∧
      Submodule.span (MonoidAlgebra ℤ P)
          (range (CompatibleCollection.bangleProd a u)) = S₀.clusterAlgebra.toSubmodule := by
  obtain ⟨K, _, w, val, hw, hval, hA₀, hwb, hA, hU⟩ :=
    R.exists_isRealisedValue hbd hM hT
  exact bangles_basis_of_realisedValue hS hbd hM hT hTri R hval
    (fun h => h.isIrreducible hbd) (Realisation.exists_isCurveOf_of_isIrreducible hbd)
    (fun h h' => Realisation.IsCurveOf.unique hS hbd hM h h')
    (Realisation.exists_curves_of_kindsOf hS hbd hM) (Realisation.exists_isCurveOf hbd)
    (fun m _ _ hL => m.isSegmentCurve_of_isEdgeLink hL)
    hw hwb hA₀ hA hU hgen C hB₀ hy₀ hrank

end MarkedSurface

end
