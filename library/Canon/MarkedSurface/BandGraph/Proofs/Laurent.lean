/-
Cluster algebras of surfaces lie in the Laurent polynomials of each initial cluster.
-/
import Canon.Cluster.SemifieldClusterComplex
import Canon.MarkedSurface.LaurentPositivity.Proofs

/-!
# The Laurent phenomenon for surfaces

Positivity gives the Laurent phenomenon: the cluster algebra lies in the Laurent polynomials.

## Main results

* `MarkedSurface.clusterAlgebra_le_laurentRing`: the containment.
-/

open Set Cluster ClusterAlgebra
open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}

/-- **The cluster algebra of a surface lies in the Laurent polynomials of its initial cluster.** -/
theorem clusterAlgebra_le_laurentRing (hS : IsBordered o M) {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
    (hT : Function.Injective T) (hTri : IsIdealTriangulation (range T)) {P F : Type*}
    [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    {S₀ : SemifieldSeed P F (Fin n)} (hB : IsSignedAdjacencyMatrix o T S₀.B) :
    S₀.clusterAlgebra ≤ S₀.laurentRing := by
  refine Algebra.adjoin_le fun z hz => ?_
  have hpos :=
    (clusterVariables_subset_positiveLaurent_proved hS T hT hTri).2.2.2 S₀ hB hz
  refine (show S₀.positiveLaurent ≤ S₀.laurentRing.toSubsemiring from ?_) hpos
  refine Subsemiring.closure_le.2 ?_
  rintro y ((⟨q, rfl⟩ | hy) | hy)
  · exact S₀.laurentRing.algebraMap_mem (MonoidAlgebra.of ℤ P q)
  · exact Algebra.subset_adjoin (Or.inl hy)
  · exact Algebra.subset_adjoin (Or.inr hy)

end MarkedSurface
