/-
The film of the turning brane.
-/
import Canon.Geometry.SkeinCount.Brane.Linking
import Canon.Lemmas.SkeinCount.TurningBrane

/-!
# The film of the turning brane

The chain of the flat brane with the radial field comes back to `ℝ³` over the zero of the field
only.  So there is no curve `γ`, and the brane has the empty film.

* `SkeinsOnBranes.Flat.crossing_turning`: there is no curve.
* `SkeinsOnBranes.Flat.turningFilm`: the film.
-/

open Set

noncomputable section

namespace SkeinsOnBranes.Flat

/-- Outside the zero of its field the chain of the turning brane never comes back to `ℝ³`. -/
theorem crossing_turning (s : ℝ) : turning.crossing s = ∅ := by
  refine eq_empty_of_forall_notMem fun q h => ?_
  obtain ⟨p, hp, h, hm⟩ := closure_nonempty_iff.1 ⟨q, h.2⟩
  exact hm (eq_zero_of_turning hp h)

/-- The empty film of the turning brane. -/
def turningFilm : turning.Film :=
  turning.emptyFilm (.const _ (0 : EuclideanSpace ℝ (Fin 3))) (fun _ => Subsingleton.elim _ _)
    crossing_turning

end SkeinsOnBranes.Flat
