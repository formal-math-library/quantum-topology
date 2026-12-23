/-
Uniqueness of the invariant of Reshetikhin and Turaev of a framed knot, at every level.
-/
import Canon.WRT.LinkValue
import Canon.Lemmas.WRT.LevelThree
import Canon.Lemmas.WRT.KnotSum
import Canon.Lemmas.WRT.LinkValue

/-!
# A framed knot has one value at every level

The coloured bracket of a framed knot diagram depends only on the framed knot
(`WRT.colouredSum_eq_of_isFramedDiagramOfSphere`), and so does the sign of the framing; hence so
does the surgery formula.

## Main results

* `WRT.IsLinkValue.eq_of_knot`: a framed knot has at most one value at each level.
-/

open scoped Manifold ContDiff
open Metric

namespace WRT

open Diagram

variable {r : ℕ} {A : ℂˣ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {t t' : ℂ}

/-- At each level a framed knot in the 3-sphere has at most one value of the invariant `τ`. -/
theorem IsLinkValue.eq_of_knot (h : IsLinkValue r A L t) (h' : IsLinkValue r A L t') :
    t = t' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hr, D, o, f, hD, rfl⟩
  · exact (isLinkValue_one_iff.1 h').symm
  obtain ⟨D', o', f', hD', rfl⟩ := (isLinkValue_iff_of_two_le hr).1 h'
  obtain ⟨u⟩ := hD.nonempty_unique
  obtain ⟨u'⟩ := hD'.nonempty_unique
  rw [diagramInvariant_of_unique A (by omega), diagramInvariant_of_unique A (by omega),
    colouredSum_eq_of_isFramedDiagramOfSphere A (Finset.range (r - 1)) hD hD',
    hD.apply_eq_framing, hD'.apply_eq_framing]

end WRT
