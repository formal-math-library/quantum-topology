/-
The plane diagram of a grid diagram of a knot.
-/
import Canon.Lemmas.Grid.PictureCode
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Basic

/-!
# The rounded picture of a grid diagram as a plane diagram

A one-component grid diagram of size `n`, drawn with rounded corners, is a plane diagram of its
standard knot.  Its shadow is the curve of the corner data at the centres of its lines.

## Main results

* `LowDimensionalTopology.isCorners_grid`: the centres of the lines are corner positions.
* `LowDimensionalTopology.exists_planeDiagram_of_grid`: the diagram.
-/

open Real Set Grid Grid.RoundStair Diagram
open scoped Manifold Real

namespace LowDimensionalTopology

variable {n : ℕ} {G : Grid.Diagram n} {i : Fin n}

/-- The centres of the columns met from column `i`. -/
noncomputable def gridColumns (G : Grid.Diagram n) (i : Fin n) (q : ℤ) : ℝ :=
  1 / 2 + G.cornerX i q

/-- The centres of the rows met from column `i`. -/
noncomputable def gridRows (G : Grid.Diagram n) (i : Fin n) (q : ℤ) : ℝ :=
  1 / 2 + G.cornerY i q

/-- The centres of the columns and rows of a one-component grid diagram are corner positions. -/
theorem isCorners_grid (hper : Function.minimalPeriod G.next i = n) :
    IsCorners n n (gridColumns G i) (gridRows G i) := by
  have h := Grid.Diagram.isCorners hper
  refine ⟨fun q => by simp [gridColumns, h.periodic_fst],
    fun q => by simp [gridRows, h.periodic_snd],
    fun q => ?_, fun q => ?_, fun q q' hq => ?_, fun q q' hq => ?_⟩
  · simpa [gridColumns] using h.step_fst q
  · simpa [gridRows] using h.step_snd q
  · exact h.sep_fst q q' (by simpa [gridColumns] using hq)
  · exact h.sep_snd q q' (by simpa [gridRows] using hq)

/-- The shadow of the rounded curve of a grid diagram is the curve over the centres of its
lines. -/
theorem vertProj_roundedCurve (c s : ℝ) :
    vertProj (G.roundedCurve i c s) =
      GridPicture.curve n (gridColumns G i) (gridRows G i) c s := by
  have e : ∀ (f : ℤ → ℝ) (τ : ℝ), stair (fun q => 2⁻¹ + f q) τ = 2⁻¹ + stair f τ :=
    fun f τ => by simp only [stair]; ring
  have hc : gridColumns G i = fun q => 1 / 2 + G.cornerX i q := rfl
  have hr : gridRows G i = fun q => 1 / 2 + G.cornerY i q := rfl
  ext j
  rw [hc, hr]
  fin_cases j <;> simp [vertProj, Grid.Diagram.roundedCurve, GridPicture.curve, e]

/-- **The plane diagram of a one-component grid diagram.**  For a small rounding the rounded
picture is a plane diagram of the standard knot, the projection of a knot isotopic to it. -/
theorem exists_planeDiagram_of_grid (hper : Function.minimalPeriod G.next i = n)
    (hstart : Function.Injective (G.comp ∘ ![i])) :
    ∃ (c : ℝ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (D : PlaneDiagram 1), 0 < c ∧ IsSmall n c ∧
        (∀ j t, L j t = G.roundedCurve i c t) ∧
        (G.gridLink ![i] hstart).IsotopicB L ∧ D.IsProjectionOf L := by
  obtain ⟨c, L, hc', hc, hL, hiso⟩ := Grid.Diagram.exists_roundedLink hper hstart
  have hL' : ∀ j t, L j t = G.roundedCurve i c t := fun j t => by
    rw [Subsingleton.elim j 0, hL t]
  obtain ⟨D, hD⟩ := exists_isProjectionOf_of_isGeneric L (by
    simpa only [hL', vertProj_roundedCurve] using GridPicture.isGeneric_curve
      (GridPicture.isLoose_of_isCorners (isCorners_grid hper)) i.pos hc hc')
  exact ⟨c, L, D, hc', hc, hL', hiso, hD⟩

end LowDimensionalTopology
