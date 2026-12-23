/-
Arc complexes and flip graphs, plain and tagged.
-/
import Canon.MarkedSurface.TaggedArc.Tagged
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Arc complexes and their dual graphs

The arc complex of a surface with marked points is the clique complex of compatibility on the
arcs, and the tagged arc complex the clique complex of compatibility on the tagged arcs. Their
dual graphs have the ideal, respectively tagged, triangulations as vertices and the flips as
edges.

## Main definitions

* `MarkedSurface.arcComplex`, `MarkedSurface.taggedArcComplex`.
* `MarkedSurface.flipGraph`, `MarkedSurface.taggedFlipGraph`.
-/

open Set

namespace MarkedSurface

variable {α : Type*}

/-- The clique complex of a relation: its faces are the finite nonempty sets of elements any two
different of which are related. -/
def cliqueFaces (r : α → α → Prop) : AbstractSimplicialComplex α where
  faces := {s | s.Nonempty ∧ (s : Set α).Pairwise r}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.mono (Finset.coe_subset.2 hts)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp⟩

/-- The graph on the sets satisfying `p` in which two sets are joined when each has exactly one
element outside the other. -/
def exchangeNeighbours (p : Set α → Prop) : SimpleGraph {T : Set α // p T} where
  Adj T T' := (T.1 \ T'.1).ncard = 1 ∧ (T'.1 \ T.1).ncard = 1
  symm := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  loopless := ⟨fun T h => by simp at h⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  (M : Finset S)

/-- The *arc complex* `Δ°(S, M)`: the simplicial complex on the arcs whose simplices are the
finite nonempty sets of pairwise compatible arcs.

See more: fomin-shapiro-thurston-triangulated-surfaces p.8
Convention: the empty simplex is not recorded. -/
def arcComplex : AbstractSimplicialComplex (Arc I M) :=
  cliqueFaces Arc.Compatible

/-- The *tagged arc complex* `Δ⋈(S, M)`: the simplicial complex on the tagged arcs whose
simplices are the finite nonempty sets of pairwise compatible tagged arcs.

See more: fomin-shapiro-thurston-triangulated-surfaces p.26
Convention: the empty simplex is not recorded. -/
def taggedArcComplex : AbstractSimplicialComplex (TaggedArc I M) :=
  cliqueFaces TaggedArc.Compatible

/-- The *flip graph* `E°(S, M)`: its vertices are the ideal triangulations, two of which are
joined when they share all arcs but one, that is when they differ by a flip.

See more: fomin-shapiro-thurston-triangulated-surfaces p.10 -/
def flipGraph : SimpleGraph {T : Set (Arc I M) // IsIdealTriangulation T} :=
  exchangeNeighbours IsIdealTriangulation

/-- The graph `E⋈(S, M)` of *tagged flips*: its vertices are the tagged triangulations, two of
which are joined when they share all tagged arcs but one.

See more: fomin-shapiro-thurston-triangulated-surfaces p.26 -/
def taggedFlipGraph : SimpleGraph {T : Set (TaggedArc I M) // IsTaggedTriangulation T} :=
  exchangeNeighbours IsTaggedTriangulation

end MarkedSurface
