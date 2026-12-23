import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

/-!
# Weighted graded graphs and the index gap

The combinatorial half of Haagerup's index gap. A weighted graded graph is the shape of a
principal graph with its vector of dimensions: vertices with a depth, finitely many of each depth
and a single one of depth `0`, numbers of edges, and weights `≥ 1` that form an eigenvector for
the eigenvalue `d` in the sense that, at each vertex, the weights of the vertices of the two
neighbouring levels, counted with the numbers of edges, add up to `d` times its weight.

Three such graphs with the same `d` are linked in the way the principal graphs of a λ-lattice, of
its dual and of the dual of its dual are: the first levels at which two consecutive graphs stop
being chains agree (`Subfactor.Gap.DimLink`), and at a first branch point with two branches the
second graph induces a second partition of the next level of the first one, which is neither the
partition into the children of the two branches nor that partition with its parts exchanged
(`Subfactor.Gap.TpoLink`, the triple point obstruction).
-/

namespace Subfactor.Gap

/-- The data of a weighted graded graph: a depth, a number of edges, a weight and a base
vertex. -/
structure WGraph (V : Type*) where
  /-- The depth of a vertex. -/
  depth : V → ℕ
  /-- The number of edges between two vertices. -/
  adj : V → V → ℕ
  /-- The weight of a vertex. -/
  wt : V → ℝ
  /-- The base vertex. -/
  base : V

variable {V V₁ V₂ V₃ : Type*}

/-- The laws of a weighted graded graph with eigenvalue `d`: edges are undirected; each depth has
finitely many vertices; the weights are at least `1` and, at each vertex `v`, the weights of the
vertices one level above or below `v`, counted with the number of edges to `v`, add up to `d`
times the weight of `v` (the sum is taken over any finite set that contains all the vertices
whose depth differs from that of `v` by one); the base vertex is the only vertex of depth `0` and
has weight `1`; every other vertex has a neighbour one level below. -/
structure WGraph.IsGraded (G : WGraph V) (d : ℝ) : Prop where
  /-- Edges are undirected. -/
  adj_comm : ∀ v w, G.adj v w = G.adj w v
  /-- Each depth has finitely many vertices. -/
  finite_depth : ∀ k, {v | G.depth v = k}.Finite
  /-- At each vertex `v` the weights of the vertices one level above or below `v`, counted with
  the number of edges to `v`, add up to `d * wt v`; the sum is over any finite set that contains
  all these vertices. -/
  eigen : ∀ (v : V) (u : Finset V),
    (∀ w, G.depth w = G.depth v + 1 ∨ G.depth v = G.depth w + 1 → w ∈ u) →
      ∑ w ∈ u, (G.adj v w : ℝ) * G.wt w = d * G.wt v
  /-- Every weight is at least `1`. -/
  one_le_wt : ∀ v, 1 ≤ G.wt v
  /-- The base vertex has depth `0`. -/
  depth_base : G.depth G.base = 0
  /-- The base vertex is the only vertex of depth `0`. -/
  eq_base : ∀ v, G.depth v = 0 → v = G.base
  /-- The base vertex has weight `1`. -/
  wt_base : G.wt G.base = 1
  /-- Every vertex of positive depth has a neighbour one level below. -/
  exists_parent : ∀ v, G.depth v ≠ 0 → ∃ u, G.depth u + 1 = G.depth v ∧ G.adj u v ≠ 0

/-- `c` is a chain of length `n` of the graph: for `k < n` the vertex `c k` is the only vertex of
depth `k`, and consecutive vertices of the chain are joined by one edge. -/
def WGraph.IsChainOf (G : WGraph V) (n : ℕ) (c : ℕ → V) : Prop :=
  (∀ k, k < n → G.depth (c k) = k ∧ ∀ v, G.depth v = k → v = c k) ∧
    ∀ k, k + 1 < n → G.adj (c k) (c (k + 1)) = 1

/-- The graph is a chain up to depth `n` (excluded): each depth `k < n` has exactly one vertex,
and consecutive ones are joined by one edge. -/
def WGraph.IsChain (G : WGraph V) (n : ℕ) : Prop :=
  ∃ c : ℕ → V, G.IsChainOf n c

/-- The first two graphs branch alike: whenever both are chains up to depth `n ≥ 1`, the sums of
the squares of the numbers of edges from the last vertex of the chain to the vertices of depth
`n` agree. -/
def DimLink (G₁ : WGraph V₁) (G₂ : WGraph V₂) : Prop :=
  ∀ (n : ℕ) (c₁ : ℕ → V₁) (c₂ : ℕ → V₂), 1 ≤ n → G₁.IsChainOf n c₁ → G₂.IsChainOf n c₂ →
    ∀ (u₁ : Finset V₁) (u₂ : Finset V₂), (∀ w, w ∈ u₁ ↔ G₁.depth w = n) →
      (∀ w, w ∈ u₂ ↔ G₂.depth w = n) →
      ∑ w ∈ u₁, G₁.adj (c₁ (n - 1)) w ^ 2 = ∑ w ∈ u₂, G₂.adj (c₂ (n - 1)) w ^ 2

/-- The triple point obstruction between two weighted graded graphs with eigenvalue `d`. Suppose
both are chains up to depth `n ≥ 2`, the first has exactly two vertices `P`, `Q` of depth `n`,
each joined to the end of the chain by one edge, and the second has exactly two such vertices
`P'`, `Q'`. Then there are multiplicities `mP`, `mQ` on the vertices `y` of depth `n + 1` of
the first graph such that `mP y + mQ y` is the number of edges from `y` to `P` and `Q` together,
the weights of `P'` and `Q'` are given by `d * wt P' = wt (c₁ (n - 1)) + ∑ y, mP y * wt y` and
likewise for `Q'`, and the pair `(mP, mQ)` neither follows the pair of the numbers of edges to
`(P, Q)` nor that to `(Q, P)`: some `y` is joined to `P` with `mP y ≠ 0` or to `Q` with
`mQ y ≠ 0`, and some `y` is joined to `P` with `mQ y ≠ 0` or to `Q` with `mP y ≠ 0`. -/
def TpoLink (G₁ : WGraph V₁) (G₂ : WGraph V₂) (d : ℝ) : Prop :=
  ∀ (n : ℕ) (c₁ : ℕ → V₁) (c₂ : ℕ → V₂), 2 ≤ n → G₁.IsChainOf n c₁ → G₂.IsChainOf n c₂ →
    ∀ P Q : V₁, P ≠ Q → (∀ w, G₁.depth w = n ↔ w = P ∨ w = Q) →
      G₁.adj (c₁ (n - 1)) P = 1 → G₁.adj (c₁ (n - 1)) Q = 1 →
    ∀ P' Q' : V₂, P' ≠ Q' → (∀ w, G₂.depth w = n ↔ w = P' ∨ w = Q') →
      G₂.adj (c₂ (n - 1)) P' = 1 → G₂.adj (c₂ (n - 1)) Q' = 1 →
    ∃ mP mQ : V₁ → ℕ,
      (∀ y, G₁.depth y = n + 1 → mP y + mQ y = G₁.adj P y + G₁.adj Q y) ∧
      (∀ u : Finset V₁, (∀ y, y ∈ u ↔ G₁.depth y = n + 1) →
        d * G₂.wt P' = G₁.wt (c₁ (n - 1)) + ∑ y ∈ u, (mP y : ℝ) * G₁.wt y ∧
        d * G₂.wt Q' = G₁.wt (c₁ (n - 1)) + ∑ y ∈ u, (mQ y : ℝ) * G₁.wt y) ∧
      ((∃ y, G₁.depth y = n + 1 ∧ G₁.adj P y * mP y ≠ 0) ∨
        ∃ y, G₁.depth y = n + 1 ∧ G₁.adj Q y * mQ y ≠ 0) ∧
      ((∃ y, G₁.depth y = n + 1 ∧ G₁.adj P y * mQ y ≠ 0) ∨
        ∃ y, G₁.depth y = n + 1 ∧ G₁.adj Q y * mP y ≠ 0)

end Subfactor.Gap
