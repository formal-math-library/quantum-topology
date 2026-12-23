/-
The Sobolev space of jets on a manifold with a frame is a closed subspace of the space `L²` of
jets, hence complete, and a Hilbert space up to an equivalent norm.
-/
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.MeasureTheory.LpHilbertEquiv
import Canon.Manifold.SobolevJets

/-!
# The Sobolev space of jets is closed in `L²`

On a manifold without boundary with a smooth frame `e`, the space
`Manifold.frameSobolevJets V he` of the jets of the functions of class `L²_1` is a closed linear
subspace of the space `L²` of functions with values in `V × (ι → V)` for the volume of the frame:
the conditions that define a weak derivative are the vanishing of linear functionals, the
pairings with test functions, which are continuous for the `L²` norm because a continuous
function with compact support is square integrable.

## Main results

* `MeasureTheory.Lp.continuous_integral_smul_comp`: the pairing of a square integrable function
  with a continuous function with compact support is continuous on `L²`.
* `Manifold.isClosed_frameSobolevJets`, `Manifold.completeSpace_frameSobolevJets`: the space of
  jets is closed in `L²` and complete.
* `Manifold.exists_hilbert_continuousLinearEquiv_frameSobolevJets`: for finite-dimensional `V`
  the space of jets is linearly homeomorphic to a real Hilbert space.
-/

open scoped Manifold ContDiff
open MeasureTheory Set

noncomputable section

namespace MeasureTheory.Lp

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A continuous real function with compact support times a linear image of a square integrable
function is integrable, for a measure that is finite on compact sets. -/
theorem integrable_smul_comp {c : X → ℝ} (hc : Continuous c) (hcs : HasCompactSupport c)
    (φ : W →L[ℝ] V) (K : Lp W 2 μ) : Integrable (fun q => c q • φ (K q)) μ := by
  have hcL : MemLp c 2 μ := hc.memLp_of_hasCompactSupport hcs
  have hK : MemLp (fun q => φ (K q)) 2 μ := φ.comp_memLp' (Lp.memLp K)
  exact memLp_one_iff_integrable.1 (hK.smul hcL)

/-- The pairing with a continuous real function with compact support is bounded on `L²`. -/
theorem norm_integral_smul_comp_le {c : X → ℝ} (hc : Continuous c) (hcs : HasCompactSupport c)
    (φ : W →L[ℝ] V) (K : Lp W 2 μ) :
    ‖∫ q, c q • φ (K q) ∂μ‖ ≤ ((eLpNorm c 2 μ).toReal * ‖φ‖) * ‖K‖ := by
  have hcL : MemLp c 2 μ := hc.memLp_of_hasCompactSupport hcs
  have hK : MemLp (fun q => φ (K q)) 2 μ := φ.comp_memLp' (Lp.memLp K)
  have hint := integrable_smul_comp hc hcs φ K
  have h1 : ‖∫ q, c q • φ (K q) ∂μ‖ ≤ (eLpNorm (c • fun q => φ (K q)) 1 μ).toReal := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [integral_norm_eq_lintegral_enorm hint.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_enorm]
    rfl
  have h2 : eLpNorm (c • fun q => φ (K q)) 1 μ ≤ eLpNorm c 2 μ * eLpNorm (fun q => φ (K q)) 2 μ :=
    eLpNorm_smul_le_mul_eLpNorm hK.1 hcL.1
  have h3 : eLpNorm (fun q => φ (K q)) 2 μ = eLpNorm (φ.compLp K) 2 μ :=
    (eLpNorm_congr_ae (φ.coeFn_compLp' K)).symm
  have h4 : (eLpNorm (φ.compLp K) 2 μ).toReal ≤ ‖φ‖ * ‖K‖ := by
    rw [← Lp.norm_def]
    exact φ.norm_compLp_le K
  calc ‖∫ q, c q • φ (K q) ∂μ‖ ≤ (eLpNorm (c • fun q => φ (K q)) 1 μ).toReal := h1
    _ ≤ (eLpNorm c 2 μ * eLpNorm (fun q => φ (K q)) 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hcL.eLpNorm_ne_top hK.eLpNorm_ne_top) h2
    _ = (eLpNorm c 2 μ).toReal * (eLpNorm (φ.compLp K) 2 μ).toReal := by
        rw [ENNReal.toReal_mul, h3]
    _ ≤ (eLpNorm c 2 μ).toReal * (‖φ‖ * ‖K‖) :=
        mul_le_mul_of_nonneg_left h4 ENNReal.toReal_nonneg
    _ = ((eLpNorm c 2 μ).toReal * ‖φ‖) * ‖K‖ := by ring

/-- The pairing of a linear image of a square integrable function with a continuous real
function with compact support is a continuous function on `L²`, for a measure that is finite on
compact sets. -/
theorem continuous_integral_smul_comp {c : X → ℝ} (hc : Continuous c)
    (hcs : HasCompactSupport c) (φ : W →L[ℝ] V) :
    Continuous fun K : Lp W 2 μ => ∫ q, c q • φ (K q) ∂μ := by
  refine continuous_of_linear_of_bound (𝕜 := ℝ) (fun K K' => ?_) (fun a K => ?_)
    (norm_integral_smul_comp_le hc hcs φ)
  · rw [← integral_add (integrable_smul_comp hc hcs φ K) (integrable_smul_comp hc hcs φ K')]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add K K'] with q hq
    rw [hq, Pi.add_apply, map_add, smul_add]
  · rw [← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul a K] with q hq
    rw [hq, Pi.smul_apply, map_smul, smul_comm]

end MeasureTheory.Lp

namespace Manifold

universe uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The Sobolev space of jets is a closed subspace of the space `L²` of jets: a limit in `L²` of
jets of functions of class `L²_1` is such a jet. -/
theorem isClosed_frameSobolevJets (he : IsLocalFrameOn I E ∞ e univ) :
    IsClosed (frameSobolevJets V he : Set (Lp (V × (ι → V)) 2 (frameVolume e))) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hcont : ∀ (i : ι) (w : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ w →
      Continuous fun x => frameDeriv e i w x + frameDivergence he i x * w x := fun i w hw =>
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hw
      (by simp)).add ((continuous_frameDivergence he i).mul hw.continuous)
  have hsupp : ∀ (i : ι) (w : M → ℝ), HasCompactSupport w →
      HasCompactSupport fun x => frameDeriv e i w x + frameDivergence he i x * w x :=
    fun i w hc => by
      refine hc.mono' fun x hx => ?_
      by_contra hxn
      refine hx ?_
      simp only
      rw [frameDeriv_eq_zero_of_notMem_tsupport e i hxn, image_eq_zero_of_notMem_tsupport hxn,
        mul_zero, add_zero]
  have hset : (frameSobolevJets V he : Set (Lp (V × (ι → V)) 2 (frameVolume e))) =
      ⋂ (i : ι) (w : {w : M → ℝ // ContMDiff I 𝓘(ℝ) ∞ w ∧ HasCompactSupport w}),
        {J | ∫ x, w.1 x • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => V) i).comp
              (ContinuousLinearMap.snd ℝ V (ι → V))) (J x) ∂frameVolume e =
          -∫ x, (frameDeriv e i w.1 x + frameDivergence he i x * w.1 x) •
            (ContinuousLinearMap.fst ℝ V (ι → V)) (J x) ∂frameVolume e} := by
    ext J
    simp only [SetLike.mem_coe, mem_iInter, mem_ofPred_eq]
    constructor
    · intro hJ i w
      exact (hJ i w.1 w.2.1 w.2.2).2.2
    · intro h i w hw hc
      exact ⟨Lp.integrable_smul_comp hw.continuous hc
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => V) i).comp
            (ContinuousLinearMap.snd ℝ V (ι → V))) J,
        Lp.integrable_smul_comp (hcont i w hw) (hsupp i w hc)
          (ContinuousLinearMap.fst ℝ V (ι → V)) J, h i ⟨w, hw, hc⟩⟩
  rw [hset]
  refine isClosed_iInter fun i => isClosed_iInter fun w => isClosed_eq ?_ (Continuous.neg ?_)
  · exact Lp.continuous_integral_smul_comp w.2.1.continuous w.2.2 _
  · exact Lp.continuous_integral_smul_comp (hcont i w.1 w.2.1) (hsupp i w.1 w.2.2) _

/-- The Sobolev space of jets is complete for the norm of `L²`, the norm of a function together
with its derivatives along the frame. -/
theorem completeSpace_frameSobolevJets (he : IsLocalFrameOn I E ∞ e univ) :
    CompleteSpace (frameSobolevJets V he) :=
  (isClosed_frameSobolevJets he).completeSpace_coe

/-- For a finite-dimensional space `V` of values the Sobolev space of jets is a real Hilbert
space up to an equivalent norm: it is linearly homeomorphic to a complete real inner product
space. -/
theorem exists_hilbert_continuousLinearEquiv_frameSobolevJets [FiniteDimensional ℝ V]
    (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ (H : Type uM) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      Nonempty (frameSobolevJets V he ≃L[ℝ] H) :=
  Lp.exists_hilbert_continuousLinearEquiv_of_isClosed (frameVolume e) (frameSobolevJets V he)
    (isClosed_frameSobolevJets he)

end Manifold
