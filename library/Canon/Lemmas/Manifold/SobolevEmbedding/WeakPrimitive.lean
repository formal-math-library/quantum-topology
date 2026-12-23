/-
Functions with smooth weak derivatives.
-/
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.Manifold.SobolevEmbedding.Local

/-!
# Functions with smooth weak derivatives are smooth

A square integrable function on a framed manifold whose weak derivatives along the frame are
smooth is almost everywhere equal to a smooth function with these derivatives.  In particular, on
a connected manifold of infinite volume it vanishes if they do.

## Main results

* `Manifold.exists_contMDiff_ae_eq_of_isWeakFrameDeriv`: smoothness.
* `Manifold.ae_eq_zero_of_isWeakFrameDeriv_zero`: without derivatives on infinite volume.
-/

open scoped Manifold ContDiff
open Set MeasureTheory Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- A square integrable function with smooth weak derivatives is smooth. -/
theorem exists_contMDiff_ae_eq_of_isWeakFrameDeriv {ι : Type*} [Fintype ι]
    {e : ι → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {f : M → ℝ}
    (hf : MemLp f 2 (frameVolume e)) {g : ι → M → ℝ} (hg : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (g i))
    (hfg : ∀ i, IsWeakFrameDeriv he i f (g i)) :
    ∃ f₀ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f₀ ∧ f =ᵐ[frameVolume e] f₀ ∧
      ∀ i x, frameDeriv e i f₀ x = g i x := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have hfi : LocallyIntegrable f (frameVolume e) := hf.locallyIntegrable one_le_two
  have h0 : MemLocFrameL2Sobolev he 0 f := fun θ hθ hθc => by
    obtain ⟨C, hC⟩ := hθc.exists_bound_of_continuous hθ.continuous
    exact hf.of_le_mul (c := C) (hθ.continuous.aestronglyMeasurable.smul hf.1)
      (ae_of_all _ fun x => by
        rw [smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  obtain ⟨f₀, hf₀, hff₀⟩ := exists_contMDiff_ae_eq_of_forall_memLocFrameL2Sobolev he (f := f)
    fun k => by
      cases k with
      | zero => exact h0
      | succ k => exact MemLocFrameL2Sobolev.succ_of_isWeakFrameDeriv h0 hfi hfg fun i =>
          memLocFrameL2Sobolev_of_contMDiff he k (hg i)
  refine ⟨f₀, hf₀, hff₀, fun i x => ?_⟩
  have hd : Continuous (frameDeriv e i f₀) := continuous_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hf₀ (by simp)
  have h := IsWeakFrameDeriv.ae_eq
    (isWeakFrameDeriv_frameDeriv he i (hf₀.of_le (by simp))) ((hfg i).congr hff₀ (ae_eq_refl _))
  exact congrFun ((hd.ae_eq_iff_eq _ (hg i).continuous).1 h) x

/-- On a connected manifold of infinite volume a square integrable function without weak
derivatives vanishes. -/
theorem ae_eq_zero_of_isWeakFrameDeriv_zero [PreconnectedSpace M]
    {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
    (hvol : frameVolume e univ = ⊤) {f : M → ℝ} (hf : MemLp f 2 (frameVolume e))
    (hfd : ∀ i, IsWeakFrameDeriv he i f fun _ => 0) : f =ᵐ[frameVolume e] 0 := by
  obtain ⟨f₀, hf₀, hff₀, hd⟩ :=
    exists_contMDiff_ae_eq_of_isWeakFrameDeriv hf (fun _ => contMDiff_const) hfd
  have hz : ∀ y ∈ (univ : Set M), mfderiv I 𝓘(ℝ) f₀ y = 0 := fun y _ => by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [he.coeff_sum_eq (fun _ => v) (mem_univ y), map_sum]
    exact Finset.sum_eq_zero fun l _ => by
      rw [map_smul]
      exact (congrArg (fun z : ℝ => he.coeff l y v * z) (hd l y)).trans (mul_zero _)
  rcases isEmpty_or_nonempty M with h | ⟨⟨x₀⟩⟩
  · exact Eventually.of_forall fun x => isEmptyElim x
  have hc : f₀ = fun _ => f₀ x₀ := funext fun x => eq_of_mfderiv_eq_zero_of_isPreconnected
    (I := I) isOpen_univ PreconnectedSpace.isPreconnected_univ
    (fun y _ => hf₀.mdifferentiableAt (by simp)) hz (mem_univ x) (mem_univ x₀)
  have h2 : MemLp (fun _ : M => f₀ x₀) 2 (frameVolume e) := hc ▸ hf.ae_eq hff₀
  rcases (memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top).1 h2 with h | h
  · exact hff₀.trans (Eventually.of_forall fun x => (congrFun hc x).trans h)
  · simp [hvol] at h

end Manifold
