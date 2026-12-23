/-
Paths of metrics along which the levels of large perturbations change slowly.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DataPath
import Canon.Lemmas.MonopoleFloer.TameMultiple
import Canon.Lemmas.SeibergWitten.LargeField.FrameBounds

/-!
# Slow paths of metrics

For a large multiple of a one-form the levels are nearly integrals of another one-form over the
curvature.  They change slowly along a path of metrics if the metric and this one-form do, even if
the frames turn fast.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.scale P r`: the path with `r` times the perturbation.
* `FurtherProofs.MonopoleKnot.DataPath.strain P`: the change of the metric.
* `FurtherProofs.MonopoleKnot.DataPath.formSpeed P l`: the change of one-forms.
* `FurtherProofs.MonopoleKnot.DataPath.IsSlow P l K c`: a slow path, with bounds for the frames.
-/

open scoped ContDiff Manifold Matrix
open Set Manifold MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- The path of data with `r` times the perturbation. -/
def scale (P : DataPath Y) (r : ℝ) : DataPath Y where
  __ := P
  form t := r • P.form t
  contMDiff_form := (r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp P.contMDiff_form
  isTame t := by
    borelize Y
    have h := (P.isTame t).smul r
    exact (funext fun _ => Prod.ext rfl (smul_zero r) :
      (r • fun _ => (P.form t, 0) : MonopoleFloer.Field Y → MonopoleFloer.Field Y) =
        fun _ => (r • P.form t, 0)) ▸ h

/-- The change of the metric at the time `t`, in the frame at this time. -/
def strain (P : DataPath Y) (t : ℝ) (y : Y) (i j : Fin 3) : ℝ :=
  (deriv (fun s => frameMatrix (P.isLocalFrameOn t) (P.frame s) y i j) t +
    deriv (fun s => frameMatrix (P.isLocalFrameOn t) (P.frame s) y j i) t) / 2

/-- The change at the time `t` of one-forms with the components `l s` in the frames, in the frame at
this time. -/
def formSpeed (P : DataPath Y) (l : ℝ → Y → Fin 3 → ℝ) (t : ℝ) (y : Y) (k : Fin 3) : ℝ :=
  deriv (fun s => (frameMatrix (P.isLocalFrameOn s) (P.frame t) y *ᵥ l s y) k) t

/-- The one-forms with the components `l s` in the frames have the perturbations as their curls, and
they are `-1` on them.  They and the frames are bounded by `K`, and their changes by `c`. -/
structure IsSlow [MeasurableSpace Y] [BorelSpace Y] (P : DataPath Y) (l : ℝ → Y → Fin 3 → ℝ)
    (K c : ℝ) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => l p.1 p.2
  frameCurl_eq (t : ℝ) (k : Fin 3) (y : Y) :
    frameCurl (P.isLocalFrameOn t) (fun k y => l t y k) k y = P.form t y k
  dotProduct_form (t : ℝ) (y : Y) : l t y ⬝ᵥ P.form t y = -1
  hasFrameBounds (t : ℝ) : LargeField.HasFrameBounds (P.isLocalFrameOn t)
    (fun y => ∑ k, P.direction y k • P.frame t k y) (P.form t) K
  abs_le (t : ℝ) (y : Y) (k : Fin 3) : |l t y k| ≤ K
  abs_strain_le (t : ℝ) (y : Y) (i j : Fin 3) : |P.strain t y i j| ≤ c
  abs_formSpeed_le (t : ℝ) (y : Y) (k : Fin 3) : |P.formSpeed l t y k| ≤ c

theorem IsSlow.mono [MeasurableSpace Y] [BorelSpace Y] {P : DataPath Y} {l : ℝ → Y → Fin 3 → ℝ}
    {K c c' : ℝ} (h : P.IsSlow l K c) (hc : c ≤ c') : P.IsSlow l K c' :=
  { h with
    abs_strain_le := fun t y i j => (h.abs_strain_le t y i j).trans hc
    abs_formSpeed_le := fun t y k => (h.abs_formSpeed_le t y k).trans hc }

end FurtherProofs.MonopoleKnot.DataPath
