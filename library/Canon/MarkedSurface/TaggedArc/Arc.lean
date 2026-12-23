/-
Arcs in bordered surfaces with marked points, their compatibility and ideal triangulations.
-/
import Canon.MarkedSurface.CurveDiagram
import Canon.Topology.Surface.MarkedSurface.Puncture

/-!
# Arcs and ideal triangulations of a bordered surface with marked points

An arc of a surface `S` with a finite set `M` of marked points is the class, under isotopies of
`S` that fix every marked point, of a simple curve between marked points which avoids `M` and the
boundary in between and which cuts out neither an unpunctured monogon nor an unpunctured digon.
Curves are recorded by their images, so an arc carries no direction.

## Main definitions

* `MarkedSurface.CutsOutUnpuncturedPolygon I M C`: the curve cuts out an unpunctured monogon or
  digon.
* `MarkedSurface.IsSimpleArcCurve I M C`: the set `C` represents an arc.
* `MarkedSurface.Arc I M`: the arcs.
* `MarkedSurface.Arc.ends`: the end points of an arc.
* `MarkedSurface.Arc.Compatible`: two arcs have representatives meeting only in marked points.
* `MarkedSurface.IsIdealTriangulation T`: a maximal set of pairwise compatible arcs.
-/

open Set Metric

namespace MarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  (M : Finset S)

/-- The curve `C` *cuts out an unpunctured monogon or digon*: some continuous map `e` of the
closed disc into `S`, with the points `1` and `-1` of the circle as vertices, injective except
that the two vertices may be one marked point, sends the circle onto `C` together possibly with
points of the boundary of `S`, and meets no marked point except at the vertices, at ends of `C`.
With the circle sent onto `C` this is a monogon with no marked point inside; with a segment of
the boundary as second side it is a digon, whose two vertices coincide when `C` is a loop. -/
def CutsOutUnpuncturedPolygon (C : Set S) : Prop :=
  ∃ e : closedBall (0 : ℂ) 1 → S, Continuous e ∧
    (∀ z w, e z = e w → z = w ∨
      (e z ∈ M ∧ (((z : ℂ) = 1 ∧ (w : ℂ) = -1) ∨ ((z : ℂ) = -1 ∧ (w : ℂ) = 1)))) ∧
    C ⊆ e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} ∧
    e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} ⊆ C ∪ I.boundary S ∧
    ∀ z, e z ∈ M → ((z : ℂ) = 1 ∨ (z : ℂ) = -1) ∧ e z ∈ C

/-- The subset `C` of `S` *represents an arc* of `(S, M)`: it is the image of a path whose two
ends are marked, which takes no value twice except possibly that its ends coincide, and which
meets neither a marked point nor the boundary of `S` between its ends; and it does not cut out an
unpunctured monogon or an unpunctured digon.

See more: fomin-shapiro-thurston-triangulated-surfaces p.6
Convention: curves are continuous and recorded by their images; a monogon or digon is a closed disc mapped injectively except that the two vertices of a digon may coincide. The isotopy class of such a curve is `MarkedSurface.Arc`. -/
def IsSimpleArcCurve (C : Set S) : Prop :=
  (∃ γ : unitInterval → S, Continuous γ ∧ range γ = C ∧ γ 0 ∈ M ∧ γ 1 ∈ M ∧
      (∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
      ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M ∧ γ t ∉ I.boundary S) ∧
    ¬ CutsOutUnpuncturedPolygon I M C

/-- The *arcs* of `(S, M)`: the curves that represent arcs, up to isotopy of `S` fixing every
marked point.

See more: fomin-shapiro-thurston-triangulated-surfaces p.6
Convention: isotopy is ambient, through homeomorphisms of `S` that fix the marked points; on a compact surface it is the isotopy inside the class of such curves. -/
def Arc : Type _ :=
  Quot fun C C' : {C : Set S // IsSimpleArcCurve I M C} => AmbientIsotopic (↑M) C.1 C'.1

namespace Arc

variable {I M}

/-- The arc represented by the curve `C`. -/
def mk (C : Set S) (hC : IsSimpleArcCurve I M C) : Arc I M :=
  Quot.mk _ ⟨C, hC⟩

/-- The curve `C` is a representative of the arc `a`. -/
def IsRepresentative (a : Arc I M) (C : Set S) : Prop :=
  ∃ hC : IsSimpleArcCurve I M C, mk C hC = a

/-- An isotopy fixing the marked points does not move the marked points of a curve. -/
theorem inter_marked_eq {C C' : Set S} (h : AmbientIsotopic (↑M) C C') :
    C ∩ ↑M = C' ∩ (↑M : Set S) := by
  obtain ⟨h, -, -, hfix, rfl⟩ := h
  ext x
  constructor
  · exact fun hx => ⟨⟨x, hx.1, hfix 1 x hx.2⟩, hx.2⟩
  · rintro ⟨⟨c, hc, rfl⟩, hx⟩
    have : h 1 c = c := (h 1).injective (hfix 1 _ hx)
    exact ⟨this.symm ▸ hc, hx⟩

/-- The *end points* of an arc: the marked points on a representative, one for a loop and two
otherwise.

See more: fomin-shapiro-thurston-triangulated-surfaces p.6 -/
def ends (a : Arc I M) : Set S :=
  Quot.lift (fun C : {C : Set S // IsSimpleArcCurve I M C} => C.1 ∩ ↑M)
    (fun _ _ h => inter_marked_eq h) a

/-- Two arcs are *compatible* when they are equal or have representatives that meet only in
marked points, that is, that do not intersect in the interior of `S`.

See more: fomin-shapiro-thurston-triangulated-surfaces p.6
Convention: that each arc is compatible with itself, as the source notes, is made part of the definition. -/
def Compatible (a b : Arc I M) : Prop :=
  a = b ∨ ∃ C C' : Set S, a.IsRepresentative C ∧ b.IsRepresentative C' ∧ C ∩ C' ⊆ ↑M

end Arc

variable {I M}

/-- An *ideal triangulation* of `(S, M)`: a maximal set of pairwise compatible arcs.

See more: fomin-shapiro-thurston-triangulated-surfaces p.6 -/
def IsIdealTriangulation (T : Set (Arc I M)) : Prop :=
  T.Pairwise Arc.Compatible ∧ ∀ a, (∀ b ∈ T, a.Compatible b) → a ∈ T

end MarkedSurface
