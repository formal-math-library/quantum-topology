import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lengths on open intervals of the line

A positive smooth speed on an open interval is the derivative of a length counted from any point
of it, and the time as a function of this length is a smooth increasing bijection between open
intervals.

## Main results

* `TangleGeneral.exists_unitTime`: the time as a function of the length.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral

/-- A function continuous on an open interval is there the derivative of its integral from one of
the points. -/
theorem hasDerivAt_integral_of_ordConnected {I : Set ℝ} (hI : IsOpen I) (hc : I.OrdConnected)
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ I) {r₀ r : ℝ} (h₀ : r₀ ∈ I) (hr : r ∈ I) :
    HasDerivAt (fun r ↦ ∫ t in r₀..r, ρ t) (ρ r) r :=
  intervalIntegral.integral_hasDerivAt_right
    ((hρ.mono (hc.uIcc_subset h₀ hr)).intervalIntegrable)
    (hρ.stronglyMeasurableAtFilter hI r hr) (hρ.continuousAt (hI.mem_nhds hr))

/-- **The time as a function of the length.** -/
theorem exists_unitTime {I : Set ℝ} (hI : IsOpen I) (hc : I.OrdConnected) {ρ : ℝ → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ I) (hpos : ∀ r ∈ I, 0 < ρ r) {r₀ : ℝ} (h₀ : r₀ ∈ I) :
    ∃ (D : Set ℝ) (θ : ℝ → ℝ), IsOpen D ∧ D.OrdConnected ∧ (0 : ℝ) ∈ D ∧ θ 0 = r₀ ∧
      ContDiffOn ℝ ∞ θ D ∧ θ '' D = I ∧ StrictMonoOn θ D ∧
      (∀ v ∈ D, HasDerivAt θ (ρ (θ v))⁻¹ v) ∧
      ∀ r ∈ I, ∫ t in r₀..r, ρ t ∈ D ∧ θ (∫ t in r₀..r, ρ t) = r := by
  set V : ℝ → ℝ := fun r ↦ ∫ t in r₀..r, ρ t with hV
  have hd : ∀ r ∈ I, HasDerivAt V (ρ r) r := fun r hr ↦
    hasDerivAt_integral_of_ordConnected hI hc hρ.continuousOn h₀ hr
  have hVc : ContDiffOn ℝ ∞ V I := by
    refine (contDiffOn_infty_iff_deriv_of_isOpen hI).2
      ⟨fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt, ?_⟩
    exact hρ.congr fun r hr ↦ (hd r hr).deriv
  have hmono : StrictMonoOn V I :=
    strictMonoOn_of_deriv_pos hc.convex (fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt)
      fun r hr ↦ (hd r (interior_subset hr)).deriv ▸ hpos r (interior_subset hr)
  have hθ : ∀ r ∈ I, Function.invFunOn V I (V r) = r := fun r hr ↦
    hmono.injOn.leftInvOn_invFunOn hr
  have hD : IsOpen (V '' I) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨r, hr, rfl⟩
    rw [← HasStrictDerivAt.map_nhds_eq ((hVc.contDiffAt (hI.mem_nhds hr)).hasStrictDerivAt'
      (hd r hr) (by simp)) (hpos r hr).ne']
    exact image_mem_map (hI.mem_nhds hr)
  have hmaps : ∀ v ∈ V '' I, Function.invFunOn V I v ∈ I ∧ V (Function.invFunOn V I v) = v :=
    fun v hv ↦ ⟨Function.invFunOn_mem hv, Function.invFunOn_eq hv⟩
  have hθmono : StrictMonoOn (Function.invFunOn V I) (V '' I) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [hθ a ha, hθ b hb]
    exact (hmono.lt_iff_lt ha hb).1 hab
  have himg : Function.invFunOn V I '' (V '' I) = I := by
    rw [image_image]
    exact (image_congr hθ).trans (image_id' I)
  have hθd : ∀ v ∈ V '' I, HasDerivAt (Function.invFunOn V I) (ρ (Function.invFunOn V I v))⁻¹ v :=
    fun v hv ↦ by
      refine HasDerivAt.of_local_left_inverse
        (hθmono.continuousAt_of_image_mem_nhds (hD.mem_nhds hv)
          (by rw [himg]; exact hI.mem_nhds (hmaps v hv).1))
        (hd _ (hmaps v hv).1) (hpos _ (hmaps v hv).1).ne'
        (eventually_of_mem (hD.mem_nhds hv) fun y hy ↦ (hmaps y hy).2)
  have hθc : ContDiffOn ℝ ∞ (Function.invFunOn V I) (V '' I) := by
    refine contDiffOn_infty.2 fun n ↦ ?_
    induction n with
    | zero =>
      exact contDiffOn_zero.2 fun v hv ↦ (hθd v hv).continuousAt.continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hD]
      refine ⟨fun v hv ↦ (hθd v hv).differentiableAt.differentiableWithinAt, fun h ↦ ?_, ?_⟩
      · exact absurd h (by simp)
      refine (((hρ.of_le (mod_cast le_top)).comp ih fun v hv ↦ (hmaps v hv).1).inv
        fun v hv ↦ (hpos _ (hmaps v hv).1).ne').congr fun v hv ↦ (hθd v hv).deriv
  refine ⟨V '' I, Function.invFunOn V I, hD,
    (hc.isPreconnected.image V fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt).ordConnected,
    ⟨r₀, h₀, intervalIntegral.integral_same⟩, ?_, hθc, himg, hθmono, hθd,
    fun r hr ↦ ⟨mem_image_of_mem V hr, hθ r hr⟩⟩
  simpa [hV] using hθ r₀ h₀

end TangleGeneral
