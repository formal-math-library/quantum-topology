import Canon.Cluster.SemifieldClusterComplex
import Canon.MarkedSurface.TaggedArc.Realisation
import Canon.Topology.Surface.MarkedSurface.Bordered

/-!
# Flips of ideal triangulations and mutation of signed adjacency matrices

Statements that a flip of an ideal triangulation of a bordered surface with marked points changes
the signed adjacency matrix by matrix mutation, and that the mutation class of this matrix, and
with it the coefficient-free cluster algebra, does not depend on the triangulation.
-/

open scoped Manifold ContDiff

namespace MarkedSurface

open ClusterAlgebra Cluster

universe u v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **Flips act by matrix mutation.** The ideal triangulations of a bordered surface with marked
points all have the same finite number of arcs. Let `T` be one of them, its arcs labelled by `ι`.
It cuts out triangles and has exactly one signed adjacency matrix `B(T)`. If the arc labelled `k`
is not the inner side of a self-folded triangle, then exactly one other arc makes, in its place,
an ideal triangulation, and with the new arc labelled `k` and the other labels kept this has
`μ_k (B(T))` as its one signed adjacency matrix.

Catalogue: qt-thm-w-flips-of-ideal-triangulations-act-on-signed-adja
First proved or stated (we believe): Gekhtman, Shapiro, Vainshtein (2005), Cluster algebras and Weil–Petersson forms; Fock, Goncharov (2006), Moduli spaces of local systems and higher Teichmüller theory; Fomin, Shapiro, Thurston (2008), Cluster algebras and triangulated surfaces. Part I: Cluster complexes [includes self-folded triangles]. -/
theorem flip_signedAdjacency_eq_matrixMutation {o : Manifold.Orientation (𝓡∂ 2) S}
    {M : Finset S} (hS : IsBordered o M) {ι : Type*} [DecidableEq ι]
    (T : ι → Arc (𝓡∂ 2) M) (hinj : Function.Injective T)
    (hT : IsIdealTriangulation (Set.range T)) (k : ι) :
    (Finite ι ∧ ∀ T' : Set (Arc (𝓡∂ 2) M), IsIdealTriangulation T' →
      T'.Finite ∧ T'.ncard = Nat.card ι) ∧
    (∃! B, IsSignedAdjacencyMatrix o T B) ∧
    ∀ R : Realisation o T, ¬ R.IsFolded k →
      (∃! a, a ≠ T k ∧ IsIdealTriangulation (Set.range (Function.update T k a))) ∧
      ∀ a, a ≠ T k → IsIdealTriangulation (Set.range (Function.update T k a)) →
        ∀ B', IsSignedAdjacencyMatrix o (Function.update T k a) B' ↔
          B' = matrixMutation id R.matrix k := sorry

/-- **The mutation class of a bordered surface does not depend on the triangulation.** The ideal
triangulations of a bordered surface with marked points all have the same finite number `N` of
arcs. Let `T` and `T'` be two of them, labelled. Each has exactly one signed adjacency matrix,
which is skew-symmetric, and some bijection of the labels followed by finitely many mutations
carries that of `T` to that of `T'`. Two cluster algebras without coefficients with these
matrices as initial exchange matrices are isomorphic, by an isomorphism of the ambient fields
that carries cluster variables onto cluster variables.

Catalogue: qt-thm-w-mutation-class-of-a-bordered-surface-does-not-de
First proved or stated (we believe): Gekhtman, Shapiro, Vainshtein (2005), Cluster algebras and Weil–Petersson forms [flips as mutations, special-case independence]; Fock, Goncharov (2006), Moduli spaces of local systems and higher Teichmüller theory [flips correspond to matrix mutations]; Fomin, Shapiro, Thurston (2008), Cluster algebras and triangulated surfaces. Part I: Cluster complexes [statement for general bordered surfaces]. -/
theorem signedAdjacency_sameExchangeType {o : Manifold.Orientation (𝓡∂ 2) S}
    {M : Finset S} (hS : IsBordered o M) :
    (∃ N : ℕ, ∀ T : Set (Arc (𝓡∂ 2) M), IsIdealTriangulation T → T.Finite ∧ T.ncard = N) ∧
    ∀ {n m : ℕ} (T : Fin n → Arc (𝓡∂ 2) M) (T' : Fin m → Arc (𝓡∂ 2) M),
      Function.Injective T → IsIdealTriangulation (Set.range T) →
      Function.Injective T' → IsIdealTriangulation (Set.range T') →
      (∃! B, IsSignedAdjacencyMatrix o T B) ∧ (∃! B', IsSignedAdjacencyMatrix o T' B') ∧
      ∀ B B', IsSignedAdjacencyMatrix o T B → IsSignedAdjacencyMatrix o T' B' →
        B.transpose = -B ∧ SameExchangeType B B' ∧
        ∀ {P : Type u} [CoefficientSemifield P] [Subsingleton P] {F F' : Type v} [Field F]
          [Algebra (MonoidAlgebra ℤ P) F] [Field F'] [Algebra (MonoidAlgebra ℤ P) F']
          (S₀ : SemifieldSeed P F (Fin n)) (S₀' : SemifieldSeed P F' (Fin m)),
          S₀.B = B → S₀'.B = B' →
          ∃ Φ : F ≃ₐ[MonoidAlgebra ℤ P] F',
            Φ '' S₀.clusterVariables = S₀'.clusterVariables ∧
              S₀.clusterAlgebra.map Φ.toAlgHom = S₀'.clusterAlgebra := sorry

end MarkedSurface
