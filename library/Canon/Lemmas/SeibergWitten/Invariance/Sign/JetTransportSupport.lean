/-
Fields of linear maps of compact support between jets on a manifold which need not be compact.
-/
import Canon.Lemmas.SeibergWitten.Invariance.Sign.JetTransport

/-!
# Linear fields of compact support between jets

On a manifold which need not be compact a smooth field of linear maps of compact support carries
functions of class `L²_1` of one frame boundedly to those of another, and square integrable
functions to square integrable ones, if the volume of the second frame is at most a multiple of
that of the first.

## Main results

* `SeibergWitten.exists_transportLp_of_norm_le`: bounded fields on square integrable functions.
* `SeibergWitten.exists_jetTransport_of_hasCompactSupport`: fields of compact support on jets.
-/

open MeasureTheory Set Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace SeibergWitten

/-- A bounded continuous field of linear maps between square integrable functions of two
measures, the second bounded by a multiple of the first. -/
theorem exists_transportLp_of_norm_le {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [SecondCountableTopology M] {ν ν' : Measure M} {C : ℝ≥0}
    (hν : ν' ≤ C • ν) {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : M → V →L[ℝ] W} (hA : Continuous A) {c : ℝ} (hc : ∀ x, ‖A x‖ ≤ c) :
    ∃ T : Lp V 2 ν →L[ℝ] Lp W 2 ν', ∀ f, ⇑(T f) =ᵐ[ν'] fun x => A x (f x) := by
  have hac : ν' ≪ ν := (Measure.absolutelyContinuous_of_le hν).trans
    (Measure.absolutelyContinuous_of_le_smul le_rfl)
  have hν' : ν' ≤ (C : ℝ≥0∞) • ν := hν
  set K : ℝ≥0∞ := (C : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal
  have hK : K ≠ (⊤ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top
  have hm : ∀ f : Lp V 2 ν, MemLp (fun x => A x (f x)) 2 ν' ∧
      eLpNorm (fun x => A x (f x)) 2 ν' ≤ ENNReal.ofReal c * (K * eLpNorm f 2 ν) := fun f => by
    have hf : MemLp f 2 ν' := (Lp.memLp f).of_measure_le_smul ENNReal.coe_ne_top hν'
    have hb : ∀ x, ‖A x (f x)‖ ≤ c * ‖f x‖ := fun x =>
      (A x).le_of_opNorm_le (hc x) (f x)
    refine ⟨hf.of_le_mul (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      hA.aestronglyMeasurable hf.1) (ae_of_all _ hb),
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ hb) 2).trans
        (mul_le_mul_right ((eLpNorm_mono_measure _ hν').trans (le_of_eq ?_)) _)⟩
    rw [eLpNorm_smul_measure_of_ne_top (by norm_num), smul_eq_mul]
  let T : Lp V 2 ν →ₗ[ℝ] Lp W 2 ν' :=
    { toFun := fun f => (hm f).1.toLp
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [hac.ae_eq (Lp.coeFn_add f g)] with x hx
        simp only [Pi.add_apply] at hx ⊢
        rw [hx, map_add]
      map_smul' := fun a f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [hac.ae_eq (Lp.coeFn_smul a f)] with x hx
        simp only [Pi.smul_apply] at hx ⊢
        rw [hx, map_smul] }
  refine ⟨T.mkContinuous ((ENNReal.ofReal c).toReal * K.toReal) fun f => ?_,
    fun f => (hm f).1.coeFn_toLp⟩
  show ‖(hm f).1.toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def, mul_assoc, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hK (Lp.eLpNorm_ne_top _))) (hm f).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **A smooth field of linear maps of compact support between the jets of two frames.** -/
theorem exists_jetTransport_of_hasCompactSupport (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {C : ℝ≥0} (hC : frameVolume e' ≤ C • frameVolume e)
    {B : M → V →L[ℝ] W} (hB : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ B) (hsupp : HasCompactSupport B) :
    ∃ T : ↥(frameSobolevJets V he) →L[ℝ] ↥(frameSobolevJets W he'),
      ∀ J, ∀ᵐ x ∂frameVolume e', (T J).1 x = jetTransportAt he e' B x (J.1 x) := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let ev : ∀ x, V × (Fin 3 → V) →L[ℝ] W × (Fin 3 → W) := fun x =>
    ((B x) ∘L .fst ℝ V (Fin 3 → V)).prod (ContinuousLinearMap.pi fun i =>
      B x ∘L (∑ k, frameMatrix he e' x i k • (.proj k ∘L .snd ℝ V (Fin 3 → V)))
        + frameDeriv e' i B x ∘L .fst ℝ V (Fin 3 → V))
  have hev : ∀ x J, ev x J = jetTransportAt he e' B x J := fun x J => by
    refine Prod.ext rfl (funext fun i => ?_)
    simp [ev, jetTransportAt]
  have hd : ∀ i, Continuous (frameDeriv e' i B) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he' i).continuous hB
      (m := ∞) (by exact_mod_cast le_top)
  have hA : ∀ i k, Continuous fun x => frameMatrix he e' x i k := fun i k =>
    (contMDiff_frameMatrix he he' i k).continuous
  have hevc : Continuous ev := continuous_toContinuousLinearMap fun J => by
    have h : (fun x => ev x J) = fun x => jetTransportAt he e' B x J := funext fun x => hev x J
    show Continuous fun x => ev x J
    rw [h]
    simp only [jetTransportAt]
    exact (hB.continuous.clm_apply continuous_const).prodMk (continuous_pi fun i =>
      (hB.continuous.clm_apply (continuous_finsetSum _ fun k _ =>
        (hA i k).smul continuous_const)).add ((hd i).clm_apply continuous_const))
  have hevs : HasCompactSupport ev := HasCompactSupport.intro hsupp fun x hx => by
    refine ContinuousLinearMap.ext fun J => ?_
    have h0 : ∀ i, frameDeriv e' i B x = 0 := fun i =>
      frameDeriv_eq_zero_of_notMem_tsupport e' i hx
    simp [hev, jetTransportAt, image_eq_zero_of_notMem_tsupport hx, h0, Prod.ext_iff, funext_iff]
  obtain ⟨c, hc⟩ := hevs.exists_bound_of_continuous hevc
  obtain ⟨T, hT⟩ := exists_transportLp_of_norm_le hC hevc hc
  have hmem : ∀ J : ↥(frameSobolevJets V he), T J.1 ∈ frameSobolevJets W he' := fun J i => by
    have hm : MemLp (fun x => (J.1 x).1) 2 (frameVolume e) := (Lp.memLp J.1).fst
    have hloc : LocallyIntegrable (fun x => (J.1 x).1) (frameVolume e') :=
      have := isLocallyFiniteMeasure_frameVolume he'
      (hm.of_measure_le_smul (c := (C : ℝ≥0∞)) ENNReal.coe_ne_top hC).locallyIntegrable one_le_two
    refine ((IsWeakFrameDeriv.of_frames he he' (g := fun k x => (J.1 x).2 k) J.2 i).bilin_left
      (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hB hloc).congr ?_ ?_
    all_goals filter_upwards [hT J.1] with x hx
    all_goals rw [hx, hev]
    all_goals simp [jetTransportAt]
  exact ⟨(T.comp (frameSobolevJets V he).subtypeL).codRestrict _ hmem, fun J => by
    filter_upwards [hT J.1] with x hx
    exact hx.trans (hev x _)⟩

end SeibergWitten

end
