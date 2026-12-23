/-
The cluster variables of a surface cluster algebra as tagged arcs, and the weights of an ideal
triangulation with self-folded triangles.
-/
import Canon.Cluster.SemifieldClusterComplex
import Canon.MarkedSurface.TaggedArc.Associated
import Canon.MarkedSurface.TaggedArc.Complex
import Canon.Topology.Surface.MarkedSurface.Bordered
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Cluster variables, tagged arcs and weights of the arcs of a triangulation

An ideal triangulation `T` gives a tagged triangulation: the loop of a self-folded triangle is
replaced by its radius notched at the enclosed puncture. The labels of `T` then name the initial
cluster variables, the cluster variables are named by tagged arcs and the seeds by tagged
triangulations, mutations being flips.

## Main definitions

* `MarkedSurface.IsTaggedVersion T i α`: the tagged arc that stands for the arc `T i`.
* `MarkedSurface.IsClusterArcCorrespondence T S₀ label`: `label` is the labelling of the cluster
  variables by the tagged arcs, `S₀` being a seed of the ideal triangulation `T`.
* `MarkedSurface.arcWeight T x`: the weight in a snake graph of an edge on an arc of `T`.
* `MarkedSurface.arcCoefficient T y`: the coefficient of a tile on an arc of `T`.
-/

open scoped Manifold Classical

noncomputable section

namespace MarkedSurface

open ClusterAlgebra Cluster

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {M : Finset S} {ι : Type*}

/-- The tagged arc `α` is the *tagged version* of the arc `γ = T i`: if `γ` cuts out a
once-punctured monogon, then `α` is the arc `r` enclosed in it with its end point `p`, the
puncture, notched at `p` and plain at the other end; if not, `α` is `γ` with both ends plain. The
relation depends on the arc `T i` alone, and `r` need not occur in `T`. On a bordered surface this
is the tagged arc of Definition 7.2: the arc itself with both ends plain if it cuts out no
once-punctured monogon, and otherwise the only arc from the base `a` of the loop to the puncture `b`
inside that is compatible with the loop, plain at `a` and notched at `b`
(`Checks.TaggedVersions.isTaggedVersion_iff`). Every arc has exactly one
(`Checks.TaggedVersions.existsUnique_isTaggedVersion`).

See more: fomin-shapiro-thurston-triangulated-surfaces p.24
See more: msw-positivity-cluster-algebras p.11
Convention: a relation between the labelled arc and the tagged arc; that the enclosed arc exists and is unique on a bordered surface is not built in. -/
def IsTaggedVersion (T : ι → Arc I M) (i : ι) (α : TaggedArc I M) : Prop :=
  (∃ r p, (T i).IsEnclosingLoop r p ∧ α.arc = r ∧ α.notched = {p}) ∨
    (¬ (T i).CutsOutOncePuncturedMonogon ∧ α.arc = T i ∧ α.notched = ∅)

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The labels of the arcs that the arc labelled `i` encloses. -/
def enclosedLabels (T : ι → Arc I M) (i : ι) : Finset ι :=
  Finset.univ.filter fun r => ∃ p, (T i).IsEnclosingLoop (T r) p

omit [DecidableEq ι] in
/-- The *weight* `w(τ)` of the arc labelled `i`, for cluster variables `x` of the tagged versions
of the arcs of `T`: it is `x i`, times `x r` if `T i` is the loop of a self-folded triangle of
radius `T r`. So a loop weighs the product of the variables of the radius plain and notched, and
any other arc weighs its variable (`MarkedSurface.IsBordered.arcWeight_eq`).

See more: msw-positivity-cluster-algebras p.18
Convention: `x` is indexed by the labels of `T`, the label of a loop standing for the notched radius; the weights are those of the arcs of `T` alone, a boundary segment having no label and getting weight `1` in `CrossingPath.matchingWeight`. -/
def arcWeight {R : Type*} [CommMonoid R] (T : ι → Arc I M) (x : ι → R) (i : ι) : R :=
  x i * ∏ r ∈ enclosedLabels T i, x r

omit [DecidableEq ι] in
/-- The *tile coefficient* of the arc labelled `i`, for coefficients `y` attached to the tagged
versions of the arcs of `T`: it is `y r / y l` if `T i` is the radius `T r` of a self-folded
triangle with loop `T l`, and `y i` otherwise, for the loop itself as well
(`MarkedSurface.IsBordered.arcCoefficient_eq`).

See more: msw-positivity-cluster-algebras p.19
Convention: `y` is indexed by the labels of `T`, the label of a loop standing for the notched radius. -/
def arcCoefficient {G : Type*} [CommGroup G] (T : ι → Arc I M) (y : ι → G) (i : ι) : G :=
  y i / ∏ l ∈ Finset.univ.filter (fun l => i ∈ enclosedLabels T l), y l

/-- The map `label` is *the labelling of the cluster variables by the tagged arcs*, for an ideal
triangulation `T` of a bordered surface with marked points and a seed `S₀` with the signed adjacency
matrix of `T`. The variables of `S₀` are labelled by the tagged versions of the arcs of `T`. The
labelling is a bijection, under which the cluster complex is the tagged arc complex, so that two
variables are compatible exactly when their tagged arcs are, and the exchange graph is the graph of
flips of the tagged triangulations. The flip of a tagged arc is the mutation at its variable. That
the labelling exists and is unique, and that every seed has the signed adjacency matrix of its
tagged triangulation, is proved in `FurtherTheory.MarkedSurface.exists_correspondence` (Theorem
7.11) and no law here.

See more: fomin-shapiro-thurston-triangulated-surfaces p.30
See more: msw-positivity-cluster-algebras p.12
See more: fomin-shapiro-thurston-triangulated-surfaces p.28
Convention: closed surfaces with two punctures are admitted; with one, only plain arcs are labels. The map is the inverse of `γ ↦ x_γ`, for a seed of an ideal triangulation `T` and whichever orientation gives `B(S₀) = B(T)`. Existence, uniqueness and the matrices of all seeds are no laws but proved. -/
structure IsClusterArcCorrespondence {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Type*}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    {M : Finset S} (T : ι → Arc (𝓡∂ 2) M) (S₀ : SemifieldSeed P F ι)
    (label : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M) : Prop where
  /-- `(S, M)` is a bordered surface with marked points, `T` an ideal triangulation of it, and the
  exchange matrix of `S₀` is the signed adjacency matrix of `T`. -/
  isBordered : ∃ o : Manifold.Orientation (𝓡∂ 2) S, IsBordered o M ∧
    IsIdealTriangulation (Set.range T) ∧ IsSignedAdjacencyMatrix o T S₀.B
  /-- The variables of `S₀` are labelled by the tagged versions of the arcs of `T`. -/
  isTaggedVersion : ∀ i z, z.1 = S₀.x i → IsTaggedVersion T i (label z)
  /-- Each tagged arc is the label of exactly one cluster variable; on a closed surface with one
  puncture only the plain arcs are labels. -/
  bijOn : Set.BijOn label Set.univ {γ | (𝓡∂ 2).boundary S = ∅ → M.card = 1 → γ.notched = ∅}
  /-- Cluster variables lie in one cluster exactly when their tagged arcs are compatible. -/
  mem_clusterComplex_iff : ∀ s : Finset {z : F // z ∈ S₀.clusterVariables},
    s ∈ S₀.clusterComplex ↔ s.image label ∈ taggedArcComplex (𝓡∂ 2) M
  /-- The labels of the clusters are the tagged triangulations that consist of labels, and two
  seeds are joined by a mutation exactly when their tagged triangulations are joined by a flip. -/
  exists_exchangeGraph_iso : ∃ ψ : S₀.exchangeGraph ≃g
      (taggedFlipGraph (𝓡∂ 2) M).induce {Δ | Δ.1 ⊆ Set.range label},
    ∀ C, (ψ C).1.1 = label '' C.cluster
  /-- Let a mutation put the variable `z'` in the place of the variable `z` of a seed. A tagged arc
  other than the label of `z` makes up a tagged triangulation with the labels of the other variables
  of the seed, that is, arises from the label of `z` by a flip, exactly when it is the label of
  `z'`. -/
  flip_iff : ∀ U, S₀.Reachable U → ∀ (k : ι) (z z' : {z : F // z ∈ S₀.clusterVariables}),
    z.1 = U.x k → z'.1 = (U.mutate k).x k → ∀ α, α ≠ label z ∧ IsTaggedTriangulation
      (insert α (label '' {w | w.1 ∈ Set.range U.x ∧ w ≠ z})) ↔ α = label z'

end MarkedSurface
