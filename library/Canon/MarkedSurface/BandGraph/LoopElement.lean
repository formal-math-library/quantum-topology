/-
The Laurent polynomial of a closed loop.
-/
import Canon.Cluster.SemifieldSeed
import Canon.MarkedSurface.BandGraph.GoodMatching
import Canon.MarkedSurface.BandGraph.Loop
import Mathlib.Algebra.Group.WithOne.Basic

/-!
# Loop elements

The element that a closed loop has in the field of a seed of a triangulation: `-2` if it is
contractible, and otherwise the sum over the good matchings of its band graph, each contractible
kink changing the sign.

## Main definition

* `MarkedSurface.IsLoopElement`: the element `x_ζ` of a closed loop.
-/

open scoped Manifold Classical

noncomputable section

namespace MarkedSurface

open ClusterAlgebra Cluster

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M}

/-- The element `z` of the field of the seed `S₀` is the *loop element* `x_ζ` in the triangles
`R` of the closed loop with `k` contractible kinks that becomes `ζ`, without kinks, when they are
removed. The surface has no punctures. If `ζ` is contractible off the marked points then
`z = (-1) ^ k * (-2)`. If not, for a crossing sequence of `ζ`, with `x(P)` and `y(P)` the weight
and the height monomial of a good matching `P` and `s` the sum `⊕ y(P)` in the semifield,
`z = (-1) ^ k * ∑ x(P) y(P) / (s · cross)`, where `cross` is the product of the variables of the
crossed arcs. For principal coefficients `s = 1`, these are the three cases of Musiker, Schiffler
and Williams; otherwise that formula under separation of additions. A loop has at most one
element, whatever the sequence and direction, and homotopic loops have the same.

See more: msw-bases-cluster-algebras p.19
See more: msw-bases-cluster-algebras p.15
Convention: loops are homotopy classes of maps `ζ` off the marks with `k` removed kinks, so case 2 is the factor `(-1) ^ k`; over any semifield, divided by `s = ⊕ y(P)`, `1` for principal coefficients; independence of the sequence is not built in but proved; with a puncture, outside the source, no element. -/
def IsLoopElement [T2Space S] [CompactSpace S] [ConnectedSpace S] {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] (R : Realisation o T) (S₀ : SemifieldSeed P F ι)
    (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})) (k : ℕ) (z : F) : Prop :=
  (∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) ∧ (
  (ζ.Nullhomotopic ∧ z = (-1) ^ k * (-2)) ∨
  ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d) (Pmin : Finset c.SnakeEdge)
    (J : Finset c.SnakeEdge → Finset (Fin d)) (s : P)
    (hc : c.IsLoopCrossingSequence ζ), c.IsMinimalMatching Pmin ∧
      (∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q)) ∧
      (s : WithZero P) =
        ∑ Q ∈ c.goodMatchings, ((∏ j ∈ J Q, S₀.y (c.label j) : P) : WithZero P) ∧
      SemifieldSeed.coeff s * (∏ j, S₀.x (c.label j)) * z =
        (-1) ^ k * ∑ Q ∈ c.goodMatchings,
          SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (c.label j)) * c.goodWeight hc.isClosed S₀.x Q)

end MarkedSurface
