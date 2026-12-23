/-
Tagged arcs of a bordered surface with marked points, their compatibility, tagged triangulations.
-/
import Canon.MarkedSurface.TaggedArc.Arc

/-!
# Tagged arcs and tagged triangulations

A tagged arc is an arc which does not cut out a once-punctured monogon, together with the set of
those of its end points at which it is notched; it is plain at its other ends. Notched ends lie
at punctures. A loop has one end point, so its two ends carry the same tag.

## Main definitions

* `MarkedSurface.Arc.CutsOutOncePuncturedMonogon`: an arc bounds a monogon with one puncture.
* `MarkedSurface.TaggedArc I M`: the tagged arcs.
* `MarkedSurface.TaggedArc.Compatible`: compatibility of tagged arcs.
* `MarkedSurface.IsTaggedTriangulation`: a maximal set of pairwise compatible tagged arcs.
-/

open Set Metric

namespace MarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {M : Finset S}

/-- The arc `a` *cuts out a once-punctured monogon*: one of its representatives is the boundary
circle of an embedded closed disc which holds exactly one marked point off the curve. On a
surface that point is an interior point, so it is a puncture.

See more: fomin-shapiro-thurston-triangulated-surfaces p.24
Convention: a monogon is the image of an embedded closed disc, so an arc with two different end points cuts out none. -/
def Arc.CutsOutOncePuncturedMonogon (a : Arc I M) : Prop :=
  ∃ C, a.IsRepresentative C ∧ ∃ e : closedBall (0 : ℂ) 1 → S, Topology.IsEmbedding e ∧
    e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = C ∧ ((range e ∩ ↑M) \ C).ncard = 1

variable (I M) in
/-- A *tagged arc* of `(S, M)`: an arc that does not cut out a once-punctured monogon, together
with the set of those of its end points at which it is notched. At its other end points it is
plain. Only punctures may be notched, and both ends of a loop, having the same end point, are
tagged alike.

See more: fomin-shapiro-thurston-triangulated-surfaces p.24
Convention: a tag is recorded at the end point of the end, which loses nothing, as two ends at one point belong to a loop and then carry the same tag. -/
@[ext]
structure TaggedArc where
  /-- The untagged version of the tagged arc. -/
  arc : Arc I M
  /-- The end points at which the arc is notched. -/
  notched : Set S
  /-- The notched ends are at end points of the arc which are punctures. -/
  notched_subset : notched ⊆ {p | p ∈ arc.ends ∧ IsPuncture I M p}
  /-- The arc does not cut out a once-punctured monogon. -/
  not_monogon : ¬ arc.CutsOutOncePuncturedMonogon

/-- Two tagged arcs are *compatible*: their untagged versions are compatible; if these are
different, the two tags agree at every end point that they share; if they are the same, the tags
agree at one end point at least.

See more: fomin-shapiro-thurston-triangulated-surfaces p.25
See more: fomin-shapiro-thurston-triangulated-surfaces p.26 -/
def TaggedArc.Compatible (α β : TaggedArc I M) : Prop :=
  α.arc.Compatible β.arc ∧
    (α.arc ≠ β.arc →
      ∀ p ∈ α.arc.ends, p ∈ β.arc.ends → (p ∈ α.notched ↔ p ∈ β.notched)) ∧
    (α.arc = β.arc → ∃ p ∈ α.arc.ends, (p ∈ α.notched ↔ p ∈ β.notched))

/-- A *tagged triangulation* of `(S, M)`: a maximal set of pairwise compatible tagged arcs.

See more: fomin-shapiro-thurston-triangulated-surfaces p.26 -/
def IsTaggedTriangulation (T : Set (TaggedArc I M)) : Prop :=
  T.Pairwise TaggedArc.Compatible ∧ ∀ α, (∀ β ∈ T, α.Compatible β) → α ∈ T

end MarkedSurface
