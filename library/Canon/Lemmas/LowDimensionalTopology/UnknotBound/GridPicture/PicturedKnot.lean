/-
A pictured grid diagram presents the knot of its picture.
-/
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.MoveLink
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Pictured
import Canon.Lemmas.Grid.GridCurve

/-!
# A pictured grid diagram presents the knot of its picture

Over the same rounded curve the height of the standard knot of a grid diagram and the levels of its
picture both put the vertical part above the horizontal one at every crossing.  So both knots have
the same diagram, and any knot of which the picture is a diagram is presented by the grid diagram.

## Main result

* `LowDimensionalTopology.GridPicture.IsPictured.presents`

This file contains auxiliary lemmas only.
-/

open Real Set Grid Grid.RoundStair Diagram

open scoped Manifold ContDiff

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {G : Grid.Diagram n} {D : PlaneDiagram 1} {i : Fin n}

/-- The rounded diagram of the standard knot is a picture of the grid data. -/
theorem exists_isPicture_isDiagramOf_gridLink (hper : Function.minimalPeriod G.next i = n)
    (hstart : Function.Injective (G.comp ∘ ![i])) :
    ∃ E, IsPicture n (gridColumns G i) (gridRows G i) gridLevel E ∧
      E.IsDiagramOf (G.gridLink ![i] hstart) := by
  obtain ⟨c, L, E, hc', hc, hL, hiso, hE⟩ := exists_planeDiagram_of_grid hper hstart
  have hloose := isLoose_of_isCorners (isCorners_grid hper)
  have hlev := isLevels_gridLevel n (gridColumns G i) (gridRows G i)
  obtain ⟨P, hP⟩ := exists_link hloose hlev i.pos hc hc'
  refine ⟨E, ⟨n, c, P, i.pos, hc', hc, hloose, hlev, hP, fun j s => ?_, fun j k s t hst hne => ?_⟩,
    L, hiso, hE⟩
  · rw [hE.1, vertProj_eq_curve hP]
    rw [hL, vertProj_roundedCurve]
  · rw [hE.2 j k s t hst hne, Subsingleton.elim j 0, Subsingleton.elim k 0, hL, hL, hP, hP]
    have he : curve n (gridColumns G i) (gridRows G i) c s =
        curve n (gridColumns G i) (gridRows G i) c t := by
      rw [hE.1, hE.1, hL, hL, vertProj_roundedCurve, vertProj_roundedCurve] at hst
      exact hst
    rcases sameParam_or_crossingAt hloose i.pos hc hc' he with hk | ⟨q, p, τ, σ, hcase, hx⟩
    · exact absurd ⟨Subsingleton.elim j k, hk⟩ hne
    obtain ⟨l1, l2⟩ := hx.level_eq (lev := gridLevel) hc hc'
    have h1 := (sin_bounds hc hx.mem_vertical).1
    have h2 := (sin_bounds hc (m := p) (x := σ - 1)
      ⟨by linarith [hx.mem_horizontal.1], by linarith [hx.mem_horizontal.2]⟩).2
    rw [sub_add_cancel] at h2
    have h3 := sin_pi_mul_pos hc hc'
    rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      simp only [Grid.Diagram.roundedCurve, PiLp.toLp_apply, Matrix.cons_val, e1, e2, l1, l2,
          gridLevel_two_mul,
        gridLevel_two_mul_add_one] <;> constructor <;> intro <;> linarith

/-- **A pictured grid diagram presents the knot of which its picture is a diagram.** -/
theorem IsPictured.presents (h : IsPictured G D)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hD : D.IsDiagramOf K) : G.Presents K.toSphere := by
  obtain ⟨i, hper, hpic⟩ := h
  have hstart : Function.Bijective (G.comp ∘ ![i]) := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun C => ?_⟩
    obtain ⟨d, rfl⟩ := G.comp_surjective C
    obtain ⟨k, rfl⟩ := exists_zpow_eq hper d
    exact ⟨0, G.comp_eq_comp_iff.2 ⟨k, rfl⟩⟩
  obtain ⟨E, hE, hdia⟩ := exists_isPicture_isDiagramOf_gridLink hper hstart.1
  have hK := hdia.isotopic ((hpic.planeIsotopic hE).isDiagramOf hD)
  exact ((Grid.Diagram.presentsAt_toSphere hstart
    (Grid.Diagram.isGridCurve_gridLink G _ hstart.1)).of_isotopic hK.toSphere).presents

end LowDimensionalTopology.GridPicture
