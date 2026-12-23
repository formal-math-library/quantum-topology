/-
The Chern-Simons-Dirac functional with any perturbation of its gradient.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Continuation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.GaugeEnergy

/-!
# The value of the perturbed functional

The perturbed Chern-Simons-Dirac functional is given by its gradient up to a constant.  The integral
of the perturbation along the ray from the pair zero is linear in the perturbation.

## Main definition

* `MonopoleFloer.perturbedValue`: the functional which is zero at zero.

## Main results

* `MonopoleFloer.perturbedValue_eq`: the functional in terms of a function with the perturbation as
  its gradient.
* `FurtherProofs.MonopoleKnot.SliceDatum.perturbedValue_perturbation`: the functional of a datum.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The Chern-Simons-Dirac functional with the perturbation `q` of the gradient, normalised to be
zero at zero. -/
def perturbedValue (q : Field Y → Field Y) (x : Field Y) : ℝ :=
  chernSimonsDirac he u x + ∫ s in (0 : ℝ)..1, fieldInner e (q (s • x)) x

variable {he u} [CompactSpace Y] {q : Field Y → Field Y} {x : Field Y}

/-- **The value in terms of a function** with the gradient `q`. -/
theorem perturbedValue_eq {f : Field Y → ℝ} (hf : IsGradientOf e f q) (hq : IsSmoothMap q)
    (hx : IsSmoothField x) :
    perturbedValue he u q x = chernSimonsDirac he u x + (f x - f 0) := by
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hz : IsSmoothFamily fun s : ℝ => s • x := by
    simpa only [zero_add] using isSmoothFamily_add_smul h0 hx
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => hf.hasDerivAt_line h0 hx s) (Continuous.intervalIntegrable
      (continuous_iff_continuousAt.2 fun s => ?_) _ _)
  · simp only [zero_add, one_smul, zero_smul] at h1
    rw [perturbedValue, h1]
  · simp only [zero_add]
    exact (hasDerivAt_fieldInner_path he (hq.isSmoothFamily hz) (isSmoothFamily_const hx)
      s).continuousAt

end MonopoleFloer

/-- **The functional of a datum** as a value. -/
theorem FurtherProofs.MonopoleKnot.SliceDatum.perturbedValue_perturbation (D : SliceDatum)
    {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) :
    perturbedValue D.isLocalFrameOn D.field D.perturbation x = D.functional x - D.functional 0 := by
  have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  have h1 : chernSimonsDirac D.isLocalFrameOn D.field 0 = 0 := by
    rw [chernSimonsDirac_eq _ _ h0]
    simp [functionalDensity]
  rw [perturbedValue_eq D.isTame.exists_gradient.choose_spec.2 D.isTame.smooth hx,
    functional, functional, h1]
  ring
