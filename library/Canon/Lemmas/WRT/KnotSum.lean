/-
The sum of Reshetikhin and Turaev of a framed knot does not depend on the diagram.
-/
import Canon.Lemmas.WRT.FramedKnotSum
import Canon.Lemmas.WRT.KnotLevelThree
import Canon.Lemmas.LinkPoly.ColoredJones
import Canon.Lemmas.LinkPoly.ColoredJonesInvariance

/-!
# The sum of a framed knot at every level

The coloured bracket of a framed diagram with one component is a sum of values of the coloured
Jones polynomials of the diagram, in which the framing enters through the twist factors alone
(`WRT.colouredSum_eq_sum_coloredJonesAt`).  The coloured Jones polynomials of a diagram of a
knot depend only on the knot (`LinkPoly.coloredJones_eq_of_isDiagramOfSphere`).  Hence, at every
level, a framed knot in the 3-sphere has exactly one sum.

## Main results

* `WRT.colouredSum_eq_of_isFramedDiagramOfSphere`: two framed diagrams of one framed knot have
  the same coloured bracket, for every set of colours.
* `WRT.IsLinkSum.eq_of_knot`, `WRT.isLinkSum_knot_iff`: the sum of a framed knot at a level
  `r ≥ 2` is the coloured bracket of any of its framed diagrams, and nothing else.
-/

open scoped Manifold ContDiff
open Metric

namespace WRT

open Diagram

/-- Two framed diagrams of one framed knot in the 3-sphere have the same coloured bracket, for
every set of colours and every unit `A` of a commutative ring: the coloured Jones polynomials of
the two diagrams agree. -/
theorem colouredSum_eq_of_isFramedDiagramOfSphere {R : Type*} [CommRing R] (A : Rˣ)
    (s : Finset ℕ) {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {f : D.Component → ℤ}
    {f' : D'.Component → ℤ} (h : D.IsFramedDiagramOfSphere o f L)
    (h' : D'.IsFramedDiagramOfSphere o' f' L) :
    colouredSum A s D o f = colouredSum A s D' o' f' := by
  obtain ⟨u⟩ := h.nonempty_unique
  obtain ⟨u'⟩ := h'.nonempty_unique
  rw [colouredSum_eq_sum_coloredJonesAt, colouredSum_eq_sum_coloredJonesAt, h.apply_eq_framing,
    h'.apply_eq_framing]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← LinkPoly.eval₂_coloredJones A D o, ← LinkPoly.eval₂_coloredJones A D' o',
    LinkPoly.coloredJones_eq_of_isDiagramOfSphere (Knot.Link.IsotopicB.refl _)
      h.isDiagramOfSphere h'.isDiagramOfSphere]

variable {r : ℕ} {A : ℂˣ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {s s' : ℂ}

/-- At every level a framed knot in the 3-sphere has only one sum. -/
theorem IsLinkSum.eq_of_knot (h : IsLinkSum r A L s) (h' : IsLinkSum r A L s') : s = s' := by
  obtain ⟨-, D, o, f, hD, rfl⟩ := h
  obtain ⟨-, D', o', f', hD', rfl⟩ := h'
  exact colouredSum_eq_of_isFramedDiagramOfSphere A _ hD hD'

/-- At a level `r ≥ 2` the sum of a framed knot in the 3-sphere is the coloured bracket of any
of its framed diagrams. -/
theorem isLinkSum_knot_iff {D : PD} {o : D.Orientation} {f : D.Component → ℤ}
    (hD : D.IsFramedDiagramOfSphere o f L) (hr : 2 ≤ r) :
    IsLinkSum r A L s ↔ s = colouredSum A (Finset.range (r - 1)) D o f :=
  ⟨fun h => h.eq_of_knot (isLinkSum_of_isFramedDiagramOfSphere hD hr),
    fun h => h ▸ isLinkSum_of_isFramedDiagramOfSphere hD hr⟩

end WRT
