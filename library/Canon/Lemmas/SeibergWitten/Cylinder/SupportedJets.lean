/-
Jets supported in a set, and their approximation by smooth triples supported near it.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.PrincipalEstimate
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.SmoothTriples

/-!
# Jets supported in a set

A jet vanishing outside a compact set has representatives vanishing there, and is a limit of jets
of smooth triples with compact support in any open neighbourhood of the set.

## Main definition

* `SeibergWitten.Cylinder.supportedJets`: jets vanishing outside a set.

## Main results

* `SeibergWitten.Cylinder.exists_rep_of_supportedJets`: representatives vanishing outside a
  compact set.
* `SeibergWitten.Cylinder.exists_seq_smooth_tendsto`: the approximation.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- The jets which vanish outside a set. -/
def supportedJets (he : IsLocalFrameOn I E ∞ e univ) (S : Set M) :
    Submodule ℝ ↥(frameSobolevJets V₈ he) where
  carrier := {J | ∀ᵐ x ∂frameVolume e, x ∉ S → J.1 x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (V₈ × (Fin 3 → V₈)) 2 (frameVolume e)] with x hx _ using hx
  add_mem' := fun {J K} hJ hK => by
    filter_upwards [hJ, hK, Lp.coeFn_add J.1 K.1] with x h1 h2 h3 hx
    rw [Submodule.coe_add, h3, Pi.add_apply, h1 hx, h2 hx, add_zero]
  smul_mem' := fun c J hJ => by
    filter_upwards [hJ, Lp.coeFn_smul c J.1] with x h1 h2 hx
    rw [Submodule.coe_smul, h2, Pi.smul_apply, h1 hx, smul_zero]

variable [T2Space M]

/-- A jet vanishing outside a compact set has representatives vanishing there. -/
theorem exists_rep_of_supportedJets {K : Set M} (hK : IsCompact K) {J : ↥(frameSobolevJets V₈ he)}
    (hJ : J ∈ supportedJets he K) :
    ∃ (f : M → V₈) (g : Fin 3 → M → V₈), MemLp f 2 (frameVolume e) ∧
      (∀ i, MemLp (g i) 2 (frameVolume e)) ∧ (∀ i, IsWeakFrameDeriv he i f (g i)) ∧
      (∀ x ∉ K, f x = 0) ∧ (∀ i, ∀ x ∉ K, g i x = 0) ∧
      ∀ᵐ x ∂frameVolume e, J.1 x = (f x, fun i => g i x) := by
  refine ⟨K.indicator fun x => (J.1 x).1, fun i => K.indicator fun x => (J.1 x).2 i,
    ((ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp' (Lp.memLp J.1)).indicator
      hK.isClosed.measurableSet,
    fun i => ((ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ V₈ (Fin 3 → V₈)).comp_memLp'
      (Lp.memLp J.1)).indicator hK.isClosed.measurableSet, fun i => (J.2 i).congr ?_ ?_,
    fun x hx => indicator_of_notMem hx _, fun i x hx => indicator_of_notMem hx _, ?_⟩
  · filter_upwards [show ∀ᵐ x ∂frameVolume e, x ∉ K → J.1 x = 0 from hJ] with x hx
    by_cases h : x ∈ K
    · rw [indicator_of_mem h]
    · simp [indicator_of_notMem h, hx h]
  · filter_upwards [show ∀ᵐ x ∂frameVolume e, x ∉ K → J.1 x = 0 from hJ] with x hx
    by_cases h : x ∈ K
    · rw [indicator_of_mem h]
    · simp [indicator_of_notMem h, hx h]
  · filter_upwards [show ∀ᵐ x ∂frameVolume e, x ∉ K → J.1 x = 0 from hJ] with x hx
    by_cases h : x ∈ K
    · simp [indicator_of_mem h]
    · simp only [indicator_of_notMem h, hx h]
      rfl

variable [SigmaCompactSpace M]

/-- **A jet with compact support in an open set is a limit of jets of smooth triples with compact
support there.** -/
theorem exists_seq_smooth_tendsto {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {J : ↥(frameSobolevJets V₈ he)} (hJ : J ∈ supportedJets he K) :
    ∃ (Jn : ℕ → ↥(frameSobolevJets V₈ he)) (w : ℕ → M → V₈),
      (∀ n, ContMDiff I 𝓘(ℝ, V₈) ∞ (w n)) ∧ (∀ n, HasCompactSupport (w n)) ∧
      (∀ n, tsupport (w n) ⊆ U) ∧
      (∀ n, ∀ᵐ x ∂frameVolume e, (Jn n).1 x = (w n x, fun i => frameDeriv e i (w n) x)) ∧
      Tendsto Jn atTop (𝓝 J) := by
  obtain ⟨f, g, hf, hg, hfg, hf0, hg0, hJfg⟩ := exists_rep_of_supportedJets hK hJ
  obtain ⟨w, hw, hwc, hwU, hw2, hdw⟩ := exists_approx he hU hK hKU hf hg hfg hf0 hg0
  choose Jn hJn using fun n => exists_jet_of_hasCompactSupport he (hw n) (hwc n)
  have h := convergesInMean_jetMap (ContinuousLinearMap.id ℝ (V₈ × (Fin 3 → V₈))) hw2 hdw
  refine ⟨Jn, w, hw, hwc, hwU, hJn, ?_⟩
  rw [tendsto_subtype_rng, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine h.2.2.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [hJn n, hJfg] with x h1 h2
  simp only [Pi.sub_apply, ContinuousLinearMap.id_apply, h1, h2]

end SeibergWitten.Cylinder
