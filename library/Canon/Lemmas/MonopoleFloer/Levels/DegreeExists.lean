/-
Every extended Hessian has a degree.
-/
import Canon.Lemmas.Manifold.FrameHodge.SupBound
import Canon.Lemmas.MonopoleFloer.Levels.Datum
import Canon.Lemmas.SeibergWitten.SpinorFlow.SpinorFlow

/-!
# Degrees exist

There is no spectral flow between the extended Hessians at large constant spinors.  So the flow to
them does not depend on the spinor, and every pair has a degree.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_hasFlow_iff`: the flow does not depend on
  the large constant spinor.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_hasFlow`: the flow to large constant spinors.
-/

open scoped Quaternion
open Filter Manifold MonopoleFloer MeasureTheory FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- **The degree** is the flow to each large constant spinor. -/
theorem exists_forall_hasFlow_iff (D : SliceDatum) : ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ k,
    ∀ T : Lp SpinorPair 2 (frameVolume D.frame) →L[ℝ] Lp SpinorPair 2 (frameVolume D.frame),
      T ∈ symmOps _ → (D.HasFlow T k ↔
        boundedFlow (SeibergWitten.jetValue D.isLocalFrameOn SpinorPair)
          (diracL D.isLocalFrameOn sliceSymbol _ isFrameChange_one) T
            (D.unperturbed.zeroPart (0, fun _ => (t : ℍ[ℝ]))) = k) := by
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
  obtain ⟨o, e, he⟩ := FrameHodge.exists_orientedFrame D.isLocalFrameOn
  have hc (t : ℝ) : IsSmoothField ((0, fun _ => (t : ℍ[ℝ])) : MonopoleFloer.Field D.Slice) :=
    ⟨contMDiff_const, contMDiff_const⟩
  obtain ⟨t₀, h⟩ := SeibergWitten.SpinorFlow.exists_forall_flow_eq D.unperturbed e he rfl (hc 1)
    (hc 1) (by simp) (by simp)
  have ht (t : ℝ) : (t • fun _ : D.unperturbed.Slice => ((1 : ℝ) : ℍ[ℝ])) = fun _ => (t : ℍ[ℝ]) :=
    funext fun _ => by simp [Algebra.smul_def]
  refine ⟨t₀, fun t h1 k T hT => (eventually_congr ?_).trans eventually_const⟩
  filter_upwards [eventually_ge_atTop t₀] with t' h1'
  have h2 : D.unperturbed.flow (0, fun _ => (t : ℍ[ℝ])) (0, fun _ => (t' : ℍ[ℝ])) = 0 := by
    rw [← ht t, ← ht t']
    exact Int.cast_eq_zero.1 ((h t h1 t' h1').trans (sub_self _))
  have h3 := boundedFlow_add (compactResolvent_diracL isCliffordSystem_sliceSymbol _
    isFrameChange_one) hT (zeroPart_mem_symmOps (D := D.unperturbed) (hc t))
      (zeroPart_mem_symmOps (D := D.unperturbed) (hc t'))
  exact Eq.congr_left (h3.symm.trans ((congrArg _ h2).trans (add_zero _)))

/-- **Degrees exist.** -/
theorem exists_hasFlow
    {T : Lp SpinorPair 2 (frameVolume D.frame) →L[ℝ] Lp SpinorPair 2 (frameVolume D.frame)}
    (hT : T ∈ symmOps _) : ∃ k, D.HasFlow T k :=
  D.exists_forall_hasFlow_iff.elim fun t₀ h => ⟨_, (h t₀ le_rfl _ T hT).2 rfl⟩

end FurtherProofs.MonopoleKnot.SliceDatum
