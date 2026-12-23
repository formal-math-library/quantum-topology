import Canon.Lemmas.Skein.Stated.CornerBlowUp
import Canon.Models.MirrorObstruction.AffineMirror

/-!
# The mirrored contraction is no blow-up

The contraction of a side of the square to a corner, composed with a mirror image, carries an
oriented cube chart to one that no isotopy through tame balls joins to an oriented cube chart.
-/

noncomputable section

open Set Topology Function ThickenedOrientation
open scoped Manifold ContDiff

namespace CornerBlowUp

open SquareEdgeChart (Square mirror mirror_mirror)

attribute [local instance] SquareEdgeChart.fact_finrank SquareEdgeChart.fact_finrank_thick

/-- No oriented cube chart of the thickened square is isotopic through tame balls to the mirror
image of one. -/
theorem noMirrorJoin_square : SphereDiscSizing.owed_noMirrorJoin squareOrientation := by
  refine AffineMirror.noMirrorJoin_ofAffineCharts squareCoord ?_ (fun v w h => ?_) squareOffset
    squareSign extChartAt_thickenedSquare _ SquareOrientedChart.coordsEquiv ?_
  · exact ((toE.continuous.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_fst))).prodMk (toE.continuous.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).prodMk
          (toE.continuous.comp (continuous_subtype_val.comp continuous_snd))
  · have := congrArg SquareOrientedChart.coordsEquiv h
    rw [SquareOrientedChart.coordsEquiv_squareCoord,
      SquareOrientedChart.coordsEquiv_squareCoord] at this
    exact SquareOrientedChart.coord_injective this
  · rw [ThickHalfPlane.orientation_reindex_reindex_symm,
      ManifoldOrientation.orientation_map_map]
    exact SquareOrientedChart.map_squareIso_coordsEquiv

/-- The blow-up followed from the mirrored square reverses the orientation, so it is no blow-up
of the oriented square. -/
theorem not_isBlowUp_mirror (S : ArcMarkedSurface SquareEdgeChart.model Square) :
    ¬ punctured.IsBlowUp S (collapse.comp mirror) squareOrientation squareOrientation := by
  intro h
  let β : C(SkeinCube, ThickenedSquare) := SquareEdgeChart.chart.comp SkeinCube.halfBall
  have hβ : β ∈ SkeinCube.orientedCharts squareOrientation := SquareEdgeChart.chart_halfBall_mem
  obtain ⟨β', hβ', hi⟩ := h.2.2.2.2.2 β hβ (by
    rintro _ ⟨q, rfl⟩
    refine ⟨fun hc => ?_, mem_univ _⟩
    obtain ⟨U, T, -, hsub, -, hT, hTq⟩ := SquareOrientedChart.exists_of_mem hβ
    have hw := (SquareOrientedChart.coord_mem_Ioo ((hT _ (hsub q.2)).1.differentiableAt (by simp))
      (hT _ (hsub q.2)).2).2
    rw [← hTq] at hw
    refine hw.1.ne' (show mirror (β q).1 ∈ bottom from (collapse_eq_corner_iff _).1 ?_)
    simpa [punctured] using hc)
  let γ := (collapse.prodMap (ContinuousMap.id (Icc (-1 : ℝ) 1))).comp
    ((mirror.prodMap (ContinuousMap.id _)).comp (β.comp SkeinCube.reflect))
  have hγ : γ ∈ SkeinCube.orientedCharts squareOrientation :=
    collapse_comp_mem (SquareOrientedChart.mirror_comp_reflect_mem hβ)
  have e : ((collapse.comp mirror).prodMap (ContinuousMap.id _)).comp β =
      γ.comp SkeinCube.reflect := ContinuousMap.ext fun p => by
    show _ = γ (SkeinCube.reflect p)
    simp only [γ, ContinuousMap.comp_apply, SphereDiscSizing.reflect_reflect]
    rfl
  rw [e] at hi
  exact noMirrorJoin_square γ hγ β' hβ' (SphereDiscSizing.isotopicBalls_symm hi)

end CornerBlowUp
