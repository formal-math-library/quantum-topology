import Canon.Cluster.ExchangeMatrix
import Canon.MarkedSurface.TaggedArc.Associated
import Canon.Topology.Surface.MarkedSurface.Bordered

/-!
# Tagged flips and signed adjacency matrices

The statement that a flip of a labelled tagged triangulation of a bordered surface with marked
points changes its signed adjacency matrix by matrix mutation.
-/

open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **Tagged flips act by matrix mutation.** The tagged triangulations of a bordered surface with
marked points all have the same finite number of tagged arcs. Let `T` be one of them, labelled by
`ι`, and `k` one of its labels. Then `T` has exactly one signed adjacency matrix `B(T)`; exactly
one other tagged arc makes, in the place of the one labelled `k`, a tagged triangulation; and the
signed adjacency matrix of that triangulation, with the new arc labelled `k` and the other labels
kept, is `μ_k (B(T))`.

Catalogue: qt-thm-w-tagged-flips-act-on-signed-adjacency-matrices-by
First proved or stated (we believe): Fomin, Shapiro, Thurston (2008), Cluster algebras and triangulated surfaces. Part I: Cluster complexes. -/
theorem taggedFlip_signedAdjacency_eq_matrixMutation {o : Manifold.Orientation (𝓡∂ 2) S}
    {M : Finset S} (hS : IsBordered o M) {ι : Type*} [DecidableEq ι]
    (T : ι → TaggedArc (𝓡∂ 2) M) (hinj : Function.Injective T)
    (hT : IsTaggedTriangulation (Set.range T)) (k : ι) :
    (Finite ι ∧ ∀ T' : Set (TaggedArc (𝓡∂ 2) M), IsTaggedTriangulation T' →
      T'.Finite ∧ T'.ncard = Nat.card ι) ∧
    (∃! B, IsTaggedSignedAdjacencyMatrix o T B) ∧
      (∃! γ, γ ≠ T k ∧ IsTaggedTriangulation (Set.range (Function.update T k γ))) ∧
      ∀ γ B B', γ ≠ T k → IsTaggedTriangulation (Set.range (Function.update T k γ)) →
        IsTaggedSignedAdjacencyMatrix o T B →
        IsTaggedSignedAdjacencyMatrix o (Function.update T k γ) B' →
        B' = Cluster.matrixMutation id B k := sorry

end MarkedSurface
