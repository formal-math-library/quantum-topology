/-
The snake graph expansion of the cluster variable of an arc.
-/
import Canon.Cluster.TropicalSemifield
import Canon.MarkedSurface.SnakeGraph.ClusterArc
import Canon.MarkedSurface.SnakeGraph.Crossing
import Canon.MarkedSurface.SnakeGraph.Graph
import Canon.Surface.Basic
import Canon.Topology.Surface.MarkedSurface.Bordered
import Mathlib.Algebra.Group.WithOne.Basic

/-!
# The snake graph expansion

The statement of the formula of Musiker, Schiffler and Williams for the cluster variable of a
plain arc as a sum over the perfect matchings of its snake graph, for any coefficient semifield.
-/

open scoped Manifold ContDiff

noncomputable section

namespace MarkedSurface

open ClusterAlgebra Cluster

universe u v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **The snake graph expansion of cluster variables.** Let `(S, M)` be a bordered surface with
marked points and `T` an ideal triangulation, possibly with self-folded triangles, cut into
triangles `R`. Let `S₀` be a seed over any semifield whose exchange matrix is the signed adjacency
matrix of `T`, its labels standing for the tagged versions of the arcs of `T`. Then the cluster
variables correspond one to one to tagged arcs by following mutations by flips, and the following
holds for a plain tagged arc `γ` that is not in `T`. It is the arc of a cluster variable `z`; it has a crossing sequence, and in each one
there is a crossing. The snake graph of a crossing sequence has exactly one minimal matching `P₋`,
every perfect matching `P` has exactly one height set `J P`, and with `y(P)` the product of the
tile coefficients over `J P` and `s` the auxiliary sum of all `y(P)`, the product of `s`, of the
weights of the crossed arcs and of `z` is the sum of `y(P) x(P)` over the perfect matchings. For
principal coefficients, that is the tropical semifield on the initial coefficients, `s` is one.

Catalogue: qt-thm-w-musikerschifflerwilliams-snake-graph-expansion-o
First proved or stated (we believe): Musiker, Schiffler, Williams (2009), Positivity for cluster algebras from surfaces. -/
theorem clusterVariable_eq_snakeGraph_sum {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}
    (hS : IsBordered o M) {n : ℕ} (T : Fin n → Arc (𝓡∂ 2) M) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) :
    Nonempty (Realisation o T) ∧
    ∀ (R : Realisation o T) {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
      [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F (Fin n)), S₀.B = R.matrix →
      (∃ φ, IsClusterArcCorrespondence T S₀ φ ∧ Function.Injective φ) ∧
      ∀ φ, IsClusterArcCorrespondence T S₀ φ →
        ∀ γ : TaggedArc (𝓡∂ 2) M, γ.notched = ∅ → γ.arc ∉ Set.range T →
          ∃ z, φ z = γ ∧
            (∃ (d : ℕ) (c : CrossingPath R.triangulation.side d), c.IsCrossingSequence γ.arc) ∧
            ∀ (d : ℕ) (c : CrossingPath R.triangulation.side d), c.IsCrossingSequence γ.arc →
              1 ≤ d ∧ (∃! Pmin, c.IsMinimalMatching Pmin) ∧
              ∀ Pmin, c.IsMinimalMatching Pmin →
                (∀ Q, c.IsPerfectMatching Q → ∃! J, c.IsHeightSet Pmin Q J) ∧
                ∀ J : Finset c.SnakeEdge → Finset (Fin d),
                  (∀ Q, c.IsPerfectMatching Q → c.IsHeightSet Pmin Q (J Q)) →
                  let y : Finset c.SnakeEdge → P := fun Q =>
                    ∏ j ∈ J Q, arcCoefficient T S₀.y (c.label j)
                  ∃ s : P, (s : WithZero P) = ∑ Q ∈ c.perfectMatchings, (y Q : WithZero P) ∧
                    (IsTropicalSemifield S₀.y → s = 1) ∧
                    algebraMap (MonoidAlgebra ℤ P) F (MonoidAlgebra.of ℤ P s) *
                        (∏ j, arcWeight T S₀.x (c.label j)) * z.1 =
                      ∑ Q ∈ c.perfectMatchings,
                        algebraMap (MonoidAlgebra ℤ P) F (MonoidAlgebra.of ℤ P (y Q)) *
                          c.matchingWeight (arcWeight T S₀.x) Q := sorry

end MarkedSurface
