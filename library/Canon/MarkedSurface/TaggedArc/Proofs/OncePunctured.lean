/-
Realisations on closed surfaces with one puncture.
-/
import Canon.Lemmas.Surface.OncePuncturedTriangulation
import Canon.MarkedSurface.TaggedArc.Realisation

/-!
# Realisations on closed surfaces with one puncture

On a closed surface of genus `g` with a single marked point, the triangles cut out by labelled
arcs have no self-folded one, there is no boundary segment and there are `6 g - 3` labels.

## Main results

* `MarkedSurface.Realisation.not_isFolded_of_oncePunctured`: no label is folded.
* `MarkedSurface.Realisation.card_of_oncePunctured`: there are `6 g - 3` labels.
-/

open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {p : S} {g : ℕ} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) ({p} : Finset S)}

/-- On a closed surface with one marked point no label of a realisation is folded. -/
theorem Realisation.not_isFolded_of_oncePunctured [DecidableEq ι]
    (hS : Surface.IsOfType S g 0 0) (R : Realisation o T) (i : ι) : ¬ R.IsFolded i := by
  rw [Realisation.IsFolded, R.triangulation.foldedCorners_eq_empty_of_oncePunctured hS]
  exact Finset.not_nonempty_empty

/-- On a closed surface of genus `g` with one marked point a realisation has `6 g - 3` labels. -/
theorem Realisation.card_of_oncePunctured (hS : Surface.IsOfType S g 0 0)
    (R : Realisation o T) : Nat.card ι = 6 * g - 3 :=
  (R.triangulation.card_of_oncePunctured hS R.isBoundaryEdge_iff).2

end MarkedSurface
