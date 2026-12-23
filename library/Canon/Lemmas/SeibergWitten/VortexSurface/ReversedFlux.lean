/-
The fluxes of the curvatures of paths that are read backwards.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.ClockForm
import Canon.Lemmas.SeibergWitten.VortexSurface.CurvatureFlux
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedLine

/-!
# The fluxes of paths that are read backwards

A path of pairs on a three-manifold that is read backwards has the same flux of the curvature
through a path of one-forms that is read backwards. We write the difference of two fluxes as one
integral.

## Main results

* `SeibergWitten.VortexSurface.isFlowOn_reverseField`: solutions for moving one-forms.
* `SeibergWitten.VortexSurface.integral_timeDeriv_reverseField`: the energy of their velocity.
* `SeibergWitten.VortexSurface.curvatureFlux_reverseField`: the flux.
* `SeibergWitten.VortexSurface.curvatureFlux_sub`: the difference of two fluxes.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {z z' : ℝ → MonopoleFloer.Field Y}

/-- Solutions for moving one-forms, read backwards. -/
theorem isFlowOn_reverseField (h : AreOpposite e e' u u' 0 0) {w : ℝ → Y → Fin 3 → ℝ}
    (hz : IsFlowOn he u (fun t _ => (w t, 0)) univ z) :
    IsFlowOn he' u' (fun t _ => (w (-t), 0)) univ (reverseField z) := by
  have h0 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y => (-p.1, p.2) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact ⟨⟨(hz.1.1.comp h0).neg, hz.1.2.comp h0⟩, fun t _ =>
    timeDeriv_reverseField (areOpposite_form h (w (-t))) (hz.2 (-t) trivial)⟩

variable [MeasurableSpace Y] [BorelSpace Y]

include he in
/-- The velocity of a path read backwards. -/
theorem integral_timeDeriv_reverseField (h : AreOpposite e e' u u' 0 0) (a b : ℝ) :
    ∫ t in a..b, fieldNorm e' 0 (timeDeriv 1 (reverseField z) t) ^ 2 =
      ∫ t in -b..-a, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 := by
  rw [← intervalIntegral.integral_comp_neg]
  refine intervalIntegral.integral_congr fun t _ => congrArg (· ^ 2) ?_
  have h1 : timeDeriv 1 (reverseField z) t = oppositeField (timeDeriv 1 (fun s => z (-s)) t) :=
    congrFun (timeDeriv_turnPath 1 fun s => z (-s)) t
  rw [h1, h.fieldNorm he, timeDeriv_comp_neg, fieldNorm_neg]

/-- The flux of a path read backwards. -/
theorem curvatureFlux_reverseField (h : AreOpposite e e' u u' 0 0) (α : ℝ → Y → Fin 3 → ℝ) :
    curvatureFlux he' u' (fun t => α (-t)) (reverseField z) = curvatureFlux he u α z := by
  have h1 (t : ℝ) : starCurvature he' u' (reverseField z t).1 = starCurvature he u (z (-t)).1 :=
    h.starCurvature he he' _
  simp only [curvatureFlux, h1, h.frameVolume he]
  exact integral_neg_eq_self (fun t => ∫ y, α t y ⬝ᵥ starCurvature he u (z t).1 y ∂frameVolume e)
    volume

/-- The difference of the fluxes of two paths as one integral. -/
theorem curvatureFlux_sub [CompactSpace Y] [T2Space Y]
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {α : ℝ → Y → Fin 3 → ℝ}
    (hα : IsSmoothFunctionFamily α) {R : ℝ} (hR : ∀ t, R < |t| → α t = 0) (hz : IsSmoothFamily z)
    (hz' : IsSmoothFamily z') : curvatureFlux he u α z - curvatureFlux he u α z' =
      ∫ t, ∫ y, α t y ⬝ᵥ (starCurvature he u (z t).1 y - starCurvature he u (z' t).1 y)
        ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  have hi {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
      Integrable (fun p : ℝ × Y => α p.1 p.2 ⬝ᵥ starCurvature he u (z p.1).1 p.2)
        (volume.prod (frameVolume e)) := by
    refine (hα.continuous.dotProduct (continuous_pi fun k => (contMDiff_starCurvature_family he hdir
      hz k).continuous)).integrable_of_hasCompactSupport (.intro
        ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ) fun p hp => ?_)
    have h1 : α p.1 = 0 := hR _ (lt_of_not_ge fun h => hp ⟨abs_le.1 h, mem_univ _⟩)
    simp [h1]
  have h1 := (hi hz).sub (hi hz')
  simp only [dotProduct_sub]
  rw [curvatureFlux, curvatureFlux, ← integral_prod _ (hi hz), ← integral_prod _ (hi hz'),
    ← integral_sub (hi hz) (hi hz')]
  exact integral_prod _ h1

end SeibergWitten.VortexSurface
