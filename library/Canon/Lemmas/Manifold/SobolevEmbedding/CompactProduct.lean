/-
The Sobolev multiplication is compact.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Coefficients
import Canon.Lemmas.Manifold.SobolevEmbedding.Rellich
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Compactness of the Sobolev multiplication

On a three-manifold with a frame the norm of `L⁴` is bounded by powers of those of `L²` and `L⁶`,
so by Rellich a bounded sequence of `L²_1` which vanishes outside a compact set, any bounded
sequence if the manifold is closed, has a subsequence which converges in `L⁴`, and a bounded field
of bilinear maps takes it to a convergent sequence of `L²`.

## Main results

* `Manifold.SobolevEmbedding.eLpNorm_four_le_interpolation`: the interpolation.
* `Manifold.SobolevEmbedding.exists_subseq_tendsto_eLpNorm_four_of_compact`: the compact embedding
  in `L⁴` in a compact set; `exists_subseq_tendsto_eLpNorm_four`: on a closed manifold.
* `Manifold.SobolevEmbedding.tendsto_eLpNorm_bilin_sub`: products of limits in `L⁴`.
* `Manifold.SobolevEmbedding.exists_subseq_tendsto_bilin`: the compactness of the multiplication.
-/

open MeasureTheory Set Module Filter
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace Manifold.SobolevEmbedding

/-- The norm of `L⁴` between those of `L²` and `L⁶`. -/
theorem eLpNorm_four_le_interpolation {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {ν : Measure X} {f : X → V} (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 4 ν ≤ eLpNorm f 2 ν ^ (1 / 4 : ℝ) * eLpNorm f 6 ν ^ (3 / 4 : ℝ) := by
  have hol := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (f := fun x => ‖f x‖ₑ) (g := fun x => ‖f x‖ₑ ^ (3 : ℝ))
    hf.enorm (hf.enorm.pow_const _)
  simp only [← ENNReal.rpow_mul, Pi.mul_apply] at hol
  have hl : ∀ x, ‖f x‖ₑ ^ (4 : ℝ) = ‖f x‖ₑ * ‖f x‖ₑ ^ (3 : ℝ) := fun x => by
    conv_rhs => arg 1; rw [← ENNReal.rpow_one ‖f x‖ₑ]
    rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by norm_num)]
    norm_num
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (show (4 : ℝ≥0∞) ≠ 0 by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (show (2 : ℝ≥0∞) ≠ 0 by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (show (6 : ℝ≥0∞) ≠ 0 by norm_num) (by norm_num),
    ENNReal.toReal_ofNat, hl, ← ENNReal.rpow_mul]
  refine (ENNReal.rpow_le_rpow hol (by norm_num)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  refine le_of_eq ?_
  norm_num

/-- **Products of limits in `L⁴`.**  A bounded field of bilinear maps takes two sequences which
converge in `L⁴` to one which converges in `L²`. -/
theorem tendsto_eLpNorm_bilin_sub {X V V' W : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [NormedAddCommGroup W] [NormedSpace ℝ W] {B : X → V →L[ℝ] V' →L[ℝ] W}
    (hBm : AEStronglyMeasurable B ν) {C : ℝ} (hC : ∀ x, ‖B x‖ ≤ C) {a : ℕ → X → V}
    {b : ℕ → X → V'} {F : X → V} {G : X → V'} (ha : ∀ n, AEStronglyMeasurable (a n) ν)
    (hb : ∀ n, AEStronglyMeasurable (b n) ν) (hF : MemLp F 4 ν) (hG : MemLp G 4 ν)
    (haF : Tendsto (fun n => eLpNorm (a n - F) 4 ν) atTop (𝓝 0))
    (hbG : Tendsto (fun n => eLpNorm (b n - G) 4 ν) atTop (𝓝 0)) :
    MemLp (fun x => B x (F x) (G x)) 2 ν ∧
      Tendsto (fun n => eLpNorm ((fun x => B x (a n x) (b n x)) - fun x => B x (F x) (G x)) 2 ν)
        atTop (𝓝 0) := by
  refine ⟨⟨isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂ hBm hF.1) hG.1,
    (eLpNorm_bilin_coeff_le hC hF.1 hG.1).trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hF.eLpNorm_lt_top) hG.eLpNorm_lt_top)⟩, ?_⟩
  have hb4 : Tendsto (fun n => eLpNorm (a n - F) 4 ν *
      (eLpNorm (b n - G) 4 ν + eLpNorm G 4 ν)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul haF (Or.inr (by simpa using hG.eLpNorm_ne_top))
      (hbG.add (tendsto_const_nhds (x := eLpNorm G 4 ν))) (Or.inr ENNReal.zero_ne_top)
  have h2 : Tendsto (fun n => (C.toNNReal : ℝ≥0∞) * (eLpNorm (a n - F) 4 ν *
      (eLpNorm (b n - G) 4 ν + eLpNorm G 4 ν))
        + C.toNNReal * eLpNorm F 4 ν * eLpNorm (b n - G) 4 ν) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul hb4 (Or.inr ENNReal.coe_ne_top)).add
      (ENNReal.Tendsto.const_mul hbG (Or.inr (ENNReal.mul_ne_top (ENNReal.coe_ne_top
        (r := C.toNNReal)) hF.eLpNorm_ne_top)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun n => ?_
  have hm₁ := (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable₂
    ((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable₂
      hBm ((ha n).sub hF.1)) (hb n)
  have hm₂ := (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable₂
    ((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable₂
      hBm hF.1) ((hb n).sub hG.1)
  refine le_trans (le_of_eq (eLpNorm_congr_ae (ae_of_all _ fun x => ?_)))
    ((eLpNorm_add_le hm₁ hm₂ one_le_two).trans
      (add_le_add ((eLpNorm_bilin_coeff_le hC ((ha n).sub hF.1) (hb n)).trans ?_)
        (eLpNorm_bilin_coeff_le hC hF.1 ((hb n).sub hG.1))))
  · simp [Pi.sub_apply]
  · rw [mul_assoc]
    refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
    calc eLpNorm (b n) 4 ν = eLpNorm ((b n - G) + G) 4 ν := by rw [sub_add_cancel]
      _ ≤ _ := eLpNorm_add_le ((hb n).sub hG.1) hG.1 (by norm_num)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The compact embedding of `L²_1` in `L⁴` in a compact set.** -/
theorem exists_subseq_tendsto_eLpNorm_four_of_compact (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) {K : Set M} (hK : IsCompact K) {f : ℕ → M → V}
    {g : ℕ → ι → M → V} (hf : ∀ n, MemLp (f n) 2 (frameVolume e))
    (hg : ∀ n i, MemLp (g n i) 2 (frameVolume e))
    (hfg : ∀ n i, IsWeakFrameDeriv he i (f n) (g n i)) (hf0 : ∀ n, ∀ x ∉ K, f n x = 0) {A : ℝ≥0}
    (hfA : ∀ n, eLpNorm (f n) 2 (frameVolume e) + ∑ i, eLpNorm (g n i) 2 (frameVolume e) ≤ A) :
    ∃ (φ : ℕ → ℕ) (F : M → V), StrictMono φ ∧ MemLp F 4 (frameVolume e) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - F) 4 (frameVolume e)) atTop (𝓝 0) := by
  obtain ⟨φ, F, hφ, hF, hlim⟩ := exists_subseq_tendsto_eLpNorm_of_compact he hK hf hg hfg hf0 hfA
  obtain ⟨C, hC⟩ := exists_eLpNorm_six_le_of_compact (V := V) hE he hK
  -- the limit is of class `L⁶`, with the same bound
  have h6 : ∀ n, eLpNorm (f n) 6 (frameVolume e) ≤ C * A := fun n =>
    (hC _ _ (hf n) (hg n) (hfg n) (hf0 n)).trans (mul_le_mul' le_rfl (hfA n))
  have hmeas : ∀ n, AEStronglyMeasurable (f (φ n)) (frameVolume e) := fun n => (hf _).1
  obtain ⟨χ, hχ, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hmeas hF.1 hlim).exists_seq_tendsto_ae
  have hF6 : eLpNorm F 6 (frameVolume e) ≤ C * A :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hf _).1) F hae).trans
      ((liminf_le_liminf (Eventually.of_forall fun n => h6 _)).trans (liminf_const _).le)
  have hlim4 : Tendsto (fun n => eLpNorm (f (φ n) - F) 4 (frameVolume e)) atTop (𝓝 0) := by
    set S := ((C : ℝ≥0∞) * A + C * A) ^ (3 / 4 : ℝ)
    have hS : S ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top,
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top⟩)
    have h1 : Tendsto (fun n =>
        eLpNorm (f (φ n) - F) 2 (frameVolume e) ^ (1 / 4 : ℝ) * S) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const ((ENNReal.continuous_rpow_const.tendsto 0).comp hlim)
        (Or.inr hS) (a := (0 : ℝ≥0∞) ^ (1 / 4 : ℝ))
      rwa [ENNReal.zero_rpow_of_pos (by norm_num), zero_mul] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => (eLpNorm_four_le_interpolation ((hmeas n).sub hF.1)).trans
        (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ((eLpNorm_sub_le (hmeas n) hF.1
          (by norm_num)).trans (add_le_add (h6 _) hF6)) (by norm_num)))
  refine ⟨φ, F, hφ, ⟨hF.1, ?_⟩, hlim4⟩
  refine lt_of_le_of_lt (eLpNorm_four_le_interpolation hF.1) (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hF.2.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top ?_ hF6)))
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top

variable [CompactSpace M]

omit [SigmaCompactSpace M] in
/-- **The compact embedding of `L²_1` in `L⁴`** on a closed three-manifold with a frame. -/
theorem exists_subseq_tendsto_eLpNorm_four (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) {J : ℕ → ↥(frameSobolevJets V he)} {R : ℝ}
    (hJ : ∀ n, ‖J n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (F : M → V), StrictMono φ ∧ MemLp F 4 (frameVolume e) ∧
      Tendsto (fun n => eLpNorm ((fun x => ((J (φ n)).1 x).1) - F) 4 (frameVolume e)) atTop
        (𝓝 0) := by
  have hR : ∀ n, eLpNorm (J n).1 2 (frameVolume e) ≤ ENNReal.ofReal R := fun n => by
    rw [← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hJ n)
  have hf : ∀ n, MemLp (fun x => ((J n).1 x).1) 2 (frameVolume e) := fun n =>
    (ContinuousLinearMap.fst ℝ V (ι → V)).comp_memLp' (Lp.memLp (J n).1)
  have hg : ∀ n i, MemLp (fun x => ((J n).1 x).2 i) 2 (frameVolume e) := fun n i =>
    ((ContinuousLinearMap.proj i : (ι → V) →L[ℝ] V).comp
      (ContinuousLinearMap.snd ℝ V (ι → V))).comp_memLp' (Lp.memLp (J n).1)
  refine exists_subseq_tendsto_eLpNorm_four_of_compact (f := fun n x => ((J n).1 x).1)
    (g := fun n i x => ((J n).1 x).2 i) (A := (1 + Fintype.card ι) * R.toNNReal) hE he
    isCompact_univ hf hg (fun n i => (J n).2 i) (fun _ x hx => absurd (mem_univ x) hx) fun n => ?_
  push_cast
  rw [add_mul, one_mul]
  refine add_le_add ((eLpNorm_mono fun x => norm_fst_le _).trans (hR n)) ?_
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal R) fun i _ =>
    (eLpNorm_mono fun x => (norm_le_pi_norm _ i).trans (norm_snd_le _)).trans (hR n)).trans
    (le_of_eq ?_)
  simp [ENNReal.ofReal]

omit [SigmaCompactSpace M] in
/-- **The Sobolev multiplication is compact.**  A continuous field of bilinear maps takes two
bounded sequences of `L²_1`, after passing to a subsequence, to a convergent sequence of `L²`. -/
theorem exists_subseq_tendsto_bilin (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) {B : M → V →L[ℝ] V' →L[ℝ] W} (hB : Continuous B)
    {T : ↥(frameSobolevJets V he) →L[ℝ] ↥(frameSobolevJets V' he) →L[ℝ] Lp W 2 (frameVolume e)}
    (hT : ∀ J K, ⇑(T J K) =ᵐ[frameVolume e] fun x => B x (J.1 x).1 (K.1 x).1)
    {J : ℕ → ↥(frameSobolevJets V he)} {K : ℕ → ↥(frameSobolevJets V' he)} {R : ℝ}
    (hJ : ∀ n, ‖J n‖ ≤ R) (hK : ∀ n, ‖K n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (L : Lp W 2 (frameVolume e)), StrictMono φ ∧
      Tendsto (fun n => T (J (φ n)) (K (φ n))) atTop (𝓝 L) := by
  obtain ⟨φ₁, F, hφ₁, hF, hF'⟩ := exists_subseq_tendsto_eLpNorm_four hE he hJ
  obtain ⟨φ₂, G, hφ₂, hG, hG'⟩ :=
    exists_subseq_tendsto_eLpNorm_four hE he (fun n => hK (φ₁ n))
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖B x‖ ≤ C := by
    have hn : Continuous fun x => ‖B x‖ :=
      (continuous_norm (E := V →L[ℝ] V' →L[ℝ] W)).comp hB
    obtain ⟨C, hC⟩ := (isCompact_range hn).bddAbove
    exact ⟨C, fun x => hC ⟨x, rfl⟩⟩
  obtain ⟨hmem, hlim⟩ := tendsto_eLpNorm_bilin_sub hB.aestronglyMeasurable hC
    (a := fun n x => ((J (φ₁ (φ₂ n))).1 x).1) (b := fun n x => ((K (φ₁ (φ₂ n))).1 x).1)
    (fun n => ((ContinuousLinearMap.fst ℝ V (ι → V)).comp_memLp' (Lp.memLp (J _).1)).1)
    (fun n => ((ContinuousLinearMap.fst ℝ V' (ι → V')).comp_memLp' (Lp.memLp (K _).1)).1)
    hF hG (hF'.comp hφ₂.tendsto_atTop) hG'
  refine ⟨φ₁ ∘ φ₂, hmem.toLp, hφ₁.comp hφ₂, tendsto_iff_edist_tendsto_0.2 (hlim.congr fun n => ?_)⟩
  rw [Lp.edist_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hT (J (φ₁ (φ₂ n))) (K (φ₁ (φ₂ n))), hmem.coeFn_toLp] with x h1 h2
  simp [Pi.sub_apply, h1, h2]

end Manifold.SobolevEmbedding
