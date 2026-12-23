/-
The product rule for weak derivatives of functions of class `L²_1` and the Sobolev multiplication.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Density
import Canon.Lemmas.Manifold.SobolevEmbedding.Embedding
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Products of functions of class `L²_1`

On a manifold with a frame the rule of Leibniz holds for a bilinear expression in two functions
with square integrable weak derivatives, the first of compact support: the expression and the
products in the rule are integrable, and the smooth case passes to the limit in `L¹`.  On a closed
three-manifold the expression is square integrable, both functions being of class `L⁴`.

## Main results

* `Manifold.SobolevEmbedding.isWeakFrameDeriv_bilin_of_compact`: the rule of Leibniz.
* `Manifold.SobolevEmbedding.isWeakFrameDeriv_bilin`: the rule of Leibniz on a closed manifold.
* `Manifold.SobolevEmbedding.exists_eLpNorm_bilin_le`: the multiplication `L²_1 × L²_1 → L²`.
-/

open MeasureTheory Set Module Function Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace Manifold.SobolevEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ V'] [FiniteDimensional ℝ W] in
/-- The bound of Hölder for a bilinear expression. -/
theorem eLpNorm_bilin_le {ν : Measure M} (B : V →L[ℝ] V' →L[ℝ] W) {p q r : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] {a : M → V} {b : M → V'} (ha : AEStronglyMeasurable a ν)
    (hb : AEStronglyMeasurable b ν) :
    eLpNorm (fun x => B (a x) (b x)) r ν ≤ ‖B‖₊ * eLpNorm a p ν * eLpNorm b q ν :=
  eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm ha hb (fun v w => B v w) ‖B‖₊
    (ae_of_all _ fun x => NNReal.coe_le_coe.1 (by simpa using B.le_opNorm₂ (a x) (b x)))

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ W] in
/-- Integrals against a bounded continuous function are continuous for convergence in mean. -/
theorem tendsto_integral_smul_of_bound {ν : Measure M} {a : M → ℝ} (ha : Continuous a) {R : ℝ}
    (hR : ∀ x, ‖a x‖ ≤ R) {F : ℕ → M → W} {G : M → W} (hF : ∀ n, AEStronglyMeasurable (F n) ν)
    (hG : AEStronglyMeasurable G ν) (hGi : Integrable G ν)
    (h : Tendsto (fun n => eLpNorm (F n - G) 1 ν) atTop (𝓝 0)) :
    Integrable (fun x => a x • G x) ν ∧
      Tendsto (fun n => ∫ x, a x • F n x ∂ν) atTop (𝓝 (∫ x, a x • G x ∂ν)) := by
  have hint : Integrable (fun x => a x • G x) ν :=
    hGi.bdd_smul R ha.aestronglyMeasurable (ae_of_all _ hR)
  refine ⟨hint, ?_⟩
  have hlim : Tendsto (fun n => (R.toNNReal : ℝ≥0∞) * eLpNorm (F n - G) 1 ν) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := R.toNNReal)))
  have hb : ∀ n, eLpNorm (fun x => a x • F n x - a x • G x) 1 ν ≤
      (R.toNNReal : ℝ≥0∞) * eLpNorm (F n - G) 1 ν := fun n => by
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := F n - G) (c := R.toNNReal)
      (ae_of_all _ fun x => ?_) _).trans (le_of_eq rfl)
    rw [← smul_sub, nnnorm_smul, ← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_mul, coe_nnnorm]
    exact mul_le_mul_of_nonneg_right ((hR x).trans (Real.le_coe_toNNReal R)) (NNReal.coe_nonneg _)
  have hev : ∀ᶠ n in atTop, Integrable (fun x => a x • F n x) ν := by
    filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 from zero_lt_one))] with n hn
    have : MemLp (fun x => a x • F n x - a x • G x) 1 ν :=
      ⟨(ha.aestronglyMeasurable.smul (hF n)).sub (ha.aestronglyMeasurable.smul hG),
        (hb n).trans_lt (hn.trans ENNReal.one_lt_top)⟩
    exact ((memLp_one_iff_integrable.1 this).add hint).congr
      (ae_of_all _ fun x => sub_add_cancel _ _)
  refine tendsto_integral_of_L1 _ hint.1 hev ?_
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    hb).congr fun n => ?_
  rw [eLpNorm_one_eq_lintegral_enorm]

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ W] in
/-- Integrals against a test function are continuous for convergence in mean. -/
theorem tendsto_integral_smul [CompactSpace M] {ν : Measure M} {a : M → ℝ} (ha : Continuous a)
    {F : ℕ → M → W} {G : M → W} (hF : ∀ n, AEStronglyMeasurable (F n) ν)
    (hG : AEStronglyMeasurable G ν) (hGi : Integrable G ν)
    (h : Tendsto (fun n => eLpNorm (F n - G) 1 ν) atTop (𝓝 0)) :
    Integrable (fun x => a x • G x) ν ∧
      Tendsto (fun n => ∫ x, a x • F n x ∂ν) atTop (𝓝 (∫ x, a x • G x ∂ν)) := by
  obtain ⟨R, hR⟩ := (HasCompactSupport.of_compactSpace a).exists_bound_of_continuous ha
  exact tendsto_integral_smul_of_bound ha hR hF hG hGi h

/-- **The rule of Leibniz.**  A bilinear expression in two functions with square integrable weak
derivatives, the first vanishing with its derivatives outside a compact set, has the weak
derivative given by the rule of Leibniz. -/
theorem isWeakFrameDeriv_bilin_of_compact (he : IsLocalFrameOn I E ∞ e univ)
    (B : V →L[ℝ] V' →L[ℝ] W) {K : Set M} (hK : IsCompact K)
    {f : M → V} {g : ι → M → V} (hf : MemLp f 2 (frameVolume e))
    (hg : ∀ i, MemLp (g i) 2 (frameVolume e)) (hfg : ∀ i, IsWeakFrameDeriv he i f (g i))
    (hf0 : ∀ x ∉ K, f x = 0) (hg0 : ∀ i, ∀ x ∉ K, g i x = 0)
    {f' : M → V'} {g' : M → V'} (hf' : MemLp f' 2 (frameVolume e))
    (hg' : MemLp g' 2 (frameVolume e)) {i : ι} (hfg' : IsWeakFrameDeriv he i f' g') :
    IsWeakFrameDeriv he i (fun x => B (f x) (f' x))
      (fun x => B (g i x) (f' x) + B (f x) (g' x)) := by
  obtain ⟨w, hw, hwc, hw2, hdw⟩ :=
    exists_seq_contMDiff_tendsto_of_compact he hK hf hg hfg hf0 hg0
  have := isLocallyFiniteMeasure_frameVolume he
  set ν := frameVolume e
  have hwm : ∀ n, AEStronglyMeasurable (w n) ν := fun n => (hw n).continuous.aestronglyMeasurable
  have hdwm : ∀ n, AEStronglyMeasurable (frameDeriv e i (w n)) ν := fun n =>
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (hw n)
      (by simp)).aestronglyMeasurable
  -- limits in mean of the products
  have hlim : ∀ {a : ℕ → M → V} {A : M → V} {b : M → V'}, (∀ n, AEStronglyMeasurable (a n) ν) →
      MemLp A 2 ν → MemLp b 2 ν → Tendsto (fun n => eLpNorm (a n - A) 2 ν) atTop (𝓝 0) →
      Integrable (fun x => B (A x) (b x)) ν ∧
        Tendsto (fun n => eLpNorm ((fun x => B (a n x) (b x)) - fun x => B (A x) (b x)) 1 ν) atTop
          (𝓝 0) := by
    intro a A b ha hA hb h
    refine ⟨memLp_one_iff_integrable.1 ⟨B.aestronglyMeasurable_comp₂ hA.1 hb.1, ?_⟩, ?_⟩
    · refine (eLpNorm_bilin_le (p := 2) (q := 2) (r := 1) B hA.1 hb.1).trans_lt ?_
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hA.eLpNorm_lt_top)
        hb.eLpNorm_lt_top
    · have h0 : Tendsto (fun n => (‖B‖₊ : ℝ≥0∞) * eLpNorm (a n - A) 2 ν * eLpNorm b 2 ν) atTop
          (𝓝 0) := by
        simpa using ENNReal.Tendsto.mul_const
          (ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := ‖B‖₊))))
          (Or.inr hb.eLpNorm_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
        fun n => ?_
      refine le_of_eq_of_le ?_
        (eLpNorm_bilin_le (p := 2) (q := 2) (r := 1) B ((ha n).sub hA.1) hb.1)
      congr 1
      funext x
      simp
  obtain ⟨hi0, ht0⟩ := hlim hwm hf hf' hw2
  obtain ⟨hi1, ht1⟩ := hlim hdwm (hg i) hf' (hdw i)
  obtain ⟨hi2, ht2⟩ := hlim hwm hf hg' hw2
  intro φ hφ hφc
  have hD : Continuous fun x => frameDeriv e i φ x + frameDivergence he i x * φ x :=
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hφ
      (by simp)).add ((continuous_frameDivergence he i).mul hφ.continuous)
  have hp : ∀ (n : ℕ) {b : M → V'}, MemLp b 2 ν →
      AEStronglyMeasurable (fun x => B (w n x) (b x)) ν :=
    fun n _ hb => B.aestronglyMeasurable_comp₂ (hwm n) hb.1
  obtain ⟨R₁, hR₁⟩ := hφc.exists_bound_of_continuous hφ.continuous
  obtain ⟨R₂, hR₂⟩ :=
    ((hasCompactSupport_frameDeriv e i hφc).add hφc.mul_left).exists_bound_of_continuous hD
  obtain ⟨hI0, hL0⟩ :=
    tendsto_integral_smul_of_bound hD hR₂ (fun n => hp n hf') hi0.1 hi0 ht0
  obtain ⟨hI1, hL1⟩ := tendsto_integral_smul_of_bound hφ.continuous hR₁
    (fun n => B.aestronglyMeasurable_comp₂ (hdwm n) hf'.1) hi1.1 hi1 ht1
  obtain ⟨hI2, hL2⟩ :=
    tendsto_integral_smul_of_bound hφ.continuous hR₁ (fun n => hp n hg') hi2.1 hi2 ht2
  refine ⟨(hI1.add hI2).congr (ae_of_all _ fun x => (smul_add _ _ _).symm), hI0, ?_⟩
  simp only [smul_add]
  rw [integral_add hI1 hI2]
  refine tendsto_nhds_unique (hL1.add hL2) (hL0.neg.congr fun n => ?_)
  have hint : ∀ {a : M → V} {b : M → V'}, MemLp a 2 ν → MemLp b 2 ν →
      Integrable (fun x => φ x • B (a x) (b x)) ν := fun ha hb =>
    (memLp_one_iff_integrable.1 ⟨B.aestronglyMeasurable_comp₂ ha.1 hb.1,
      (eLpNorm_bilin_le (p := 2) (q := 2) (r := 1) B ha.1 hb.1).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ha.eLpNorm_lt_top)
          hb.eLpNorm_lt_top)⟩).bdd_smul R₁ hφ.continuous.aestronglyMeasurable (ae_of_all _ hR₁)
  have hwL : MemLp (w n) 2 ν := (hw n).continuous.memLp_of_hasCompactSupport (hwc n)
  have hdwL : MemLp (frameDeriv e i (w n)) 2 ν :=
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (hw n)
      (by simp)).memLp_of_hasCompactSupport (hasCompactSupport_frameDeriv e i (hwc n))
  obtain ⟨-, -, h3⟩ := hfg'.bilin_left B (hw n) (hf'.locallyIntegrable one_le_two) φ hφ hφc
  simp only [smul_add] at h3
  rw [integral_add (hint hwL hg') (hint hdwL hf')] at h3
  rw [← h3, add_comm]

variable [CompactSpace M]

omit [SigmaCompactSpace M] in
/-- **The rule of Leibniz on a closed manifold.** -/
theorem isWeakFrameDeriv_bilin (he : IsLocalFrameOn I E ∞ e univ) (B : V →L[ℝ] V' →L[ℝ] W)
    {f : M → V} {g : ι → M → V} (hf : MemLp f 2 (frameVolume e))
    (hg : ∀ i, MemLp (g i) 2 (frameVolume e)) (hfg : ∀ i, IsWeakFrameDeriv he i f (g i))
    {f' : M → V'} {g' : M → V'} (hf' : MemLp f' 2 (frameVolume e))
    (hg' : MemLp g' 2 (frameVolume e)) {i : ι} (hfg' : IsWeakFrameDeriv he i f' g') :
    IsWeakFrameDeriv he i (fun x => B (f x) (f' x))
      (fun x => B (g i x) (f' x) + B (f x) (g' x)) :=
  isWeakFrameDeriv_bilin_of_compact he B isCompact_univ hf hg hfg
    (fun x hx => absurd (mem_univ x) hx) (fun _ x hx => absurd (mem_univ x) hx) hf' hg' hfg'

omit [SigmaCompactSpace M] [FiniteDimensional ℝ W] in
/-- **The Sobolev multiplication.**  On a closed three-manifold with a frame a bilinear expression
in two functions with square integrable weak derivatives is square integrable. -/
theorem exists_eLpNorm_bilin_le (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (B : V →L[ℝ] V' →L[ℝ] W) :
    ∃ C : ℝ≥0, ∀ (f : M → V) (g : ι → M → V) (f' : M → V') (g' : ι → M → V'),
      MemLp f 2 (frameVolume e) → (∀ i, MemLp (g i) 2 (frameVolume e)) →
      (∀ i, IsWeakFrameDeriv he i f (g i)) → MemLp f' 2 (frameVolume e) →
      (∀ i, MemLp (g' i) 2 (frameVolume e)) → (∀ i, IsWeakFrameDeriv he i f' (g' i)) →
      MemLp (fun x => B (f x) (f' x)) 2 (frameVolume e) ∧
        eLpNorm (fun x => B (f x) (f' x)) 2 (frameVolume e) ≤
          C * (eLpNorm f 2 (frameVolume e) + ∑ i, eLpNorm (g i) 2 (frameVolume e)) *
            (eLpNorm f' 2 (frameVolume e) + ∑ i, eLpNorm (g' i) 2 (frameVolume e)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_sobolev (V := V) hE he (p := 4) (by norm_num)
  obtain ⟨C', hC'⟩ := exists_eLpNorm_le_sobolev (V := V') hE he (p := 4) (by norm_num)
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  refine ⟨‖B‖₊ * C * C', fun f g f' g' hf hg hfg hf' hg' hfg' => ?_⟩
  obtain ⟨h4, hle⟩ := hC f g hf hg hfg
  obtain ⟨h4', hle'⟩ := hC' f' g' hf' hg' hfg'
  have h := eLpNorm_bilin_le (p := 4) (q := 4) (r := 2) B h4.1 h4'.1
  refine ⟨⟨B.aestronglyMeasurable_comp₂ h4.1 h4'.1, h.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top h4.eLpNorm_lt_top) h4'.eLpNorm_lt_top)⟩,
    h.trans ((mul_le_mul' (mul_le_mul' le_rfl hle) hle').trans (le_of_eq ?_))⟩
  push_cast
  ring

end Manifold.SobolevEmbedding
