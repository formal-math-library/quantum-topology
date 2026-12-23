/-
The ideal triangulation associated with a tagged triangulation, and the signed adjacency matrix
of a tagged triangulation.
-/
import Canon.MarkedSurface.TaggedArc.Realisation
import Canon.MarkedSurface.TaggedArc.Tagged

/-!
# The ideal triangulation of a tagged triangulation

A labelled tagged triangulation gives a labelled ideal triangulation: at a puncture at which all
the ends are notched the tags are made plain, and an arc that is notched at a puncture at which
another arc is plain is replaced by the loop that encloses it and that puncture. The signed
adjacency matrix of the tagged triangulation is that of this ideal triangulation.

## Main definitions

* `MarkedSurface.Arc.IsEnclosingLoop`: a loop encloses an arc and one of its end points.
* `MarkedSurface.pairedNotches`: the notched end points at which another arc is plain.
* `MarkedSurface.IsAssociatedIdealTriangulation`: the labelled arcs `T°` of tagged arcs `T`.
* `MarkedSurface.IsTaggedSignedAdjacencyMatrix`: a matrix is `B(T)` for tagged arcs `T`.
-/

open Set Metric
open scoped Manifold

namespace MarkedSurface

section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {M : Finset S} {ι : Type*}

/-- The arc `l` is a *loop enclosing the arc `a` and its end point `b`*: a representative of `l`
is the boundary circle of an embedded closed disc which contains a representative of `a` and in
which `b` is the only marked point off the boundary circle. On a surface this is the loop based
at the other end point of `a` that is obtained by closely wrapping around `a`.

See more: fomin-shapiro-thurston-triangulated-surfaces p.31
See more: fomin-shapiro-thurston-triangulated-surfaces p.24
Convention: "closely wrapped around" is expressed by the monogon that the loop cuts out containing the arc, with the enclosed end point as its sole puncture. -/
def Arc.IsEnclosingLoop (l a : Arc I M) (b : S) : Prop :=
  b ∈ a.ends ∧ ∃ C C', l.IsRepresentative C ∧ a.IsRepresentative C' ∧
    ∃ e : closedBall (0 : ℂ) 1 → S, Topology.IsEmbedding e ∧
      e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = C ∧ C' ⊆ range e ∧ (range e ∩ ↑M) \ C = {b}

/-- The end points at which the tagged arc labelled `i` is notched while some tagged arc of the
family is plain there. At the other notched end points all the ends of the family are notched. -/
def pairedNotches (T : ι → TaggedArc I M) (i : ι) : Set S :=
  {b | b ∈ (T i).notched ∧ ∃ j, b ∈ (T j).arc.ends ∧ b ∉ (T j).notched}

/-- The labelled arcs `T₀` are the ordinary arcs *associated* with the labelled tagged arcs `T`
(the collection `T°`): tags at punctures at which every end is notched are made plain, and a
tagged arc which is then still notched, at `b`, is replaced by the loop that encloses it and `b`;
labels are kept.

See more: fomin-shapiro-thurston-triangulated-surfaces p.31
See more: fomin-shapiro-thurston-triangulated-surfaces p.33
Convention: a relation between the two labelled families; that a tagged triangulation has exactly one associated family is not built into it. -/
def IsAssociatedIdealTriangulation (T : ι → TaggedArc I M) (T₀ : ι → Arc I M) : Prop :=
  ∀ i, (pairedNotches T i = ∅ → T₀ i = (T i).arc) ∧
    ∀ b ∈ pairedNotches T i, (T₀ i).IsEnclosingLoop (T i).arc b

end

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {M : Finset S} {ι : Type*} [DecidableEq ι]

/-- The matrix `B` is the *signed adjacency matrix* `B(T)` of the labelled tagged arcs `T`: it is
the signed adjacency matrix of the triangles cut out by the associated ordinary arcs `T°`.

See more: fomin-shapiro-thurston-triangulated-surfaces p.33
Convention: a relation between `T` and the matrix, the triangles and the associated arcs being quantified; clockwise is taken for the orientation `o`. -/
def IsTaggedSignedAdjacencyMatrix (o : Manifold.Orientation (𝓡∂ 2) S)
    (T : ι → TaggedArc (𝓡∂ 2) M) (B : Matrix ι ι ℤ) : Prop :=
  ∃ T₀, IsAssociatedIdealTriangulation T T₀ ∧ IsSignedAdjacencyMatrix o T₀ B

end MarkedSurface
