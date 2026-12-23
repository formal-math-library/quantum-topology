/-
Positivity of Laurent expansions in cluster algebras of bordered surfaces.
-/
import Canon.Cluster.SemifieldSeed.PositiveLaurent
import Canon.MarkedSurface.TaggedArc.Realisation
import Canon.Surface.Basic
import Canon.Topology.Surface.MarkedSurface.Bordered

/-!
# Positivity for cluster algebras from surfaces

The statement that the Laurent expansion of every cluster variable in the cluster of an ideal
triangulation has coefficients which are sums of elements of the coefficient semifield.
-/

open scoped Manifold ContDiff

namespace MarkedSurface

open ClusterAlgebra Cluster

universe u v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **Positivity of Laurent expansions.** Let `(S, M)` be a bordered surface with marked points
and `T` an ideal triangulation of it, possibly with self-folded triangles, with `n` arcs. Then
`n ≥ 1`, every ideal triangulation has `n` arcs and `T` has exactly one signed adjacency matrix
`B`. The group ring over `ℤ` of a semifield is a domain. Let `P` be any semifield and `S₀` a seed over `P` with exchange matrix `B`, its coefficients arbitrary.
Then every cluster variable reached from `S₀` by mutations is a Laurent polynomial in the cluster
of `S₀` whose coefficients are finite sums of elements of `P`.

Catalogue: qt-thm-w-positivity-of-laurent-expansions-in-cluster-alge
First proved or stated (we believe): Musiker, Schiffler, Williams (2009), Positivity for cluster algebras from surfaces. -/
theorem clusterVariables_subset_positiveLaurent {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}
    (hS : IsBordered o M) {n : ℕ} (T : Fin n → Arc (𝓡∂ 2) M) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) :
    (1 ≤ n ∧ ∀ U : Set (Arc (𝓡∂ 2) M), IsIdealTriangulation U → U.Finite ∧ U.ncard = n) ∧
      (∃! B, IsSignedAdjacencyMatrix o T B) ∧
      (∀ (P : Type u) [CoefficientSemifield P], IsDomain (MonoidAlgebra ℤ P)) ∧
      ∀ {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
        [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F (Fin n)),
        IsSignedAdjacencyMatrix o T S₀.B →
          S₀.clusterVariables ⊆ (S₀.positiveLaurent : Set F) := sorry

end MarkedSurface
