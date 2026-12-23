import Canon.Cluster.SemifieldClusterComplex
import Canon.MarkedSurface.TaggedArc.Associated
import Canon.MarkedSurface.TaggedArc.Complex
import Canon.Surface.Basic
import Canon.Topology.Surface.MarkedSurface.Bordered
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Cluster complexes of bordered surfaces with marked points

Statements that identify the cluster complex and the exchange graph of a cluster algebra of
surface type, with arbitrary coefficients, with the tagged arc complex and the graph of tagged
flips, and, for a closed surface with a single puncture, with the arc complex and the flip graph.
-/

open scoped Manifold ContDiff

namespace MarkedSurface

open ClusterAlgebra Cluster

universe u v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **The cluster complex of a bordered surface is its tagged arc complex.** Let `(S, M)` be a
bordered surface with marked points other than a closed surface with exactly one puncture. Ideal
triangulations with signed adjacency matrices exist; they and the tagged triangulations all have
the same number of arcs, and each has exactly one signed adjacency matrix, these matrices being
skew-symmetric and forming exactly one mutation class. Let `A` be a cluster algebra with coefficients in any
semifield, one of whose seeds has as exchange matrix the signed adjacency matrix of an ideal
triangulation. Then a bijection `φ` from its cluster variables to the tagged
arcs carries the cluster complex onto the tagged arc complex, and an isomorphism `ψ` of the
exchange graph with the graph of tagged flips sends each seed to the set of tagged arcs that `φ`
gives for its cluster.

Catalogue: qt-thm-w-cluster-complex-of-a-bordered-surface-equals-its
First proved or stated (we believe): Fomin, Shapiro, Thurston (2008), Cluster algebras and triangulated surfaces. Part I: Cluster complexes [all but closed surfaces with two marked points]; Fomin, Thurston (2018), Cluster algebras and triangulated surfaces. Part II: Lambda lengths [closed surfaces with two marked points]. -/
theorem clusterComplex_iso_taggedArcComplex {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}
    (hS : IsBordered o M) (hM : ¬ ((𝓡∂ 2).boundary S = ∅ ∧ M.card = 1)) :
    (∃ (n : ℕ) (T : Fin n → Arc (𝓡∂ 2) M), Function.Injective T ∧
      IsIdealTriangulation (Set.range T) ∧ ∃ B, IsSignedAdjacencyMatrix o T B) ∧
    ∀ {n : ℕ} (T : Fin n → Arc (𝓡∂ 2) M), Function.Injective T →
      IsIdealTriangulation (Set.range T) →
      (∀ U : Set (Arc (𝓡∂ 2) M), IsIdealTriangulation U → U.Finite ∧ U.ncard = n) ∧
      (∀ U : Set (TaggedArc (𝓡∂ 2) M), IsTaggedTriangulation U → U.Finite ∧ U.ncard = n) ∧
      (∃! B, IsSignedAdjacencyMatrix o T B) ∧
      (∀ B, IsSignedAdjacencyMatrix o T B → B.transpose = -B ∧
        ∀ (m : ℕ) (C : Matrix (Fin m) (Fin m) ℤ), SameExchangeType B C ↔
          ∃ T' : Fin m → Arc (𝓡∂ 2) M, Function.Injective T' ∧
            IsIdealTriangulation (Set.range T') ∧ IsSignedAdjacencyMatrix o T' C) ∧
      ∀ {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
        [Algebra (MonoidAlgebra ℤ P) F] (S₀ A₁ : SemifieldSeed P F (Fin n)),
        S₀.Reachable A₁ → IsSignedAdjacencyMatrix o T A₁.B →
        ∃ (φ : {z : F // z ∈ S₀.clusterVariables} ≃ TaggedArc (𝓡∂ 2) M)
          (ψ : S₀.exchangeGraph ≃g taggedFlipGraph (𝓡∂ 2) M),
          (∀ s, s ∈ S₀.clusterComplex ↔ s.map φ.toEmbedding ∈ taggedArcComplex (𝓡∂ 2) M) ∧
            ∀ C, (ψ C).1 = φ '' SemifieldSeed.SeedClass.cluster C := sorry

/-- **The cluster complex of a once-punctured closed surface is its arc complex.** Let `S` be a
closed oriented surface of genus `g ≥ 1` with one marked point. Its ideal triangulations exist,
have `6g - 3` arcs, cut it into triangles none of which is self-folded, and have exactly one
signed adjacency matrix each. Tagging all ends plain, or all notched, embeds the arcs into the
tagged arcs so that the arc complex and the flip graph become the plain, or the notched, parts of
the tagged arc complex and of the graph of tagged flips; these two parts are connected, hold every
tagged arc, and nothing joins one to the other. Let `A` be a cluster algebra with coefficients in any semifield, one of whose seeds has as
exchange matrix the signed adjacency matrix of an ideal triangulation. Then a bijection `φ` from
its cluster variables to the arcs carries the cluster complex onto the arc complex, and an
isomorphism `ψ` of the exchange graph with the flip graph sends each seed to the set of arcs that
`φ` gives for its cluster.

Catalogue: qt-thm-w-cluster-complex-of-a-once-punctured-closed-surfa
First proved or stated (we believe): Fomin, Shapiro, Thurston (2008), Cluster algebras and triangulated surfaces. Part I: Cluster complexes. -/
theorem clusterComplex_iso_arcComplex_of_oncePunctured (o : Manifold.Orientation (𝓡∂ 2) S)
    {g : ℕ} (hg : 1 ≤ g) (hS : Surface.IsOfType S g 0 0) (p : S) :
    (∀ T : Set (Arc (𝓡∂ 2) ({p} : Finset S)), IsIdealTriangulation T → T.ncard = 6 * g - 3) ∧
    (∀ {n : ℕ} (T : Fin n → Arc (𝓡∂ 2) ({p} : Finset S)) (R : Realisation o T) (i : Fin n),
      ¬ R.IsFolded i) ∧
    (∃ T : Fin (6 * g - 3) → Arc (𝓡∂ 2) ({p} : Finset S), Function.Injective T ∧
      IsIdealTriangulation (Set.range T) ∧ ∃ B, IsSignedAdjacencyMatrix o T B) ∧
    (∀ σ : Set S, σ = ∅ ∨ σ = {p} →
      ∃ (e : Arc (𝓡∂ 2) ({p} : Finset S) ↪ TaggedArc (𝓡∂ 2) ({p} : Finset S))
        (η : flipGraph (𝓡∂ 2) ({p} : Finset S) ↪g taggedFlipGraph (𝓡∂ 2) ({p} : Finset S)),
        (∀ a, (e a).arc = a ∧ (e a).notched = σ) ∧
        (∀ s, s ∈ arcComplex (𝓡∂ 2) ({p} : Finset S) ↔
          s.map e ∈ taggedArcComplex (𝓡∂ 2) ({p} : Finset S)) ∧
        (∀ T, (η T).1 = e '' T.1) ∧
        ∀ U, (∀ α ∈ U.1, α.notched = σ) → U ∈ Set.range η) ∧
    ((∀ α : TaggedArc (𝓡∂ 2) ({p} : Finset S), α.notched = ∅ ∨ α.notched = {p}) ∧
      (∀ α β : TaggedArc (𝓡∂ 2) ({p} : Finset S), α.Compatible β → α.notched = β.notched) ∧
      (∀ U U', (taggedFlipGraph (𝓡∂ 2) ({p} : Finset S)).Adj U U' →
        ∀ α ∈ U.1, ∀ β ∈ U'.1, α.notched = β.notched) ∧
      (flipGraph (𝓡∂ 2) ({p} : Finset S)).Connected ∧
      ∀ a b : Arc (𝓡∂ 2) ({p} : Finset S), Relation.ReflTransGen Arc.Compatible a b) ∧
    ∀ {n : ℕ} (T : Fin n → Arc (𝓡∂ 2) ({p} : Finset S)), Function.Injective T →
      IsIdealTriangulation (Set.range T) →
      (∃! B, IsSignedAdjacencyMatrix o T B) ∧
      ∀ {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
        [Algebra (MonoidAlgebra ℤ P) F] (S₀ A₁ : SemifieldSeed P F (Fin n)),
        S₀.Reachable A₁ → IsSignedAdjacencyMatrix o T A₁.B →
        ∃ (φ : {z : F // z ∈ S₀.clusterVariables} ≃ Arc (𝓡∂ 2) ({p} : Finset S))
          (ψ : S₀.exchangeGraph ≃g flipGraph (𝓡∂ 2) ({p} : Finset S)),
          (∀ s, s ∈ S₀.clusterComplex ↔
            s.map φ.toEmbedding ∈ arcComplex (𝓡∂ 2) ({p} : Finset S)) ∧
          ∀ C, (ψ C).1 = φ '' SemifieldSeed.SeedClass.cluster C := sorry

end MarkedSurface
