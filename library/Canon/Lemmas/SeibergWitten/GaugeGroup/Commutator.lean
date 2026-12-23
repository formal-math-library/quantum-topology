/-
Second weak derivatives along a frame commute up to the structure functions.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Product
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac

/-!
# The commutator of second weak derivatives

On a closed manifold with a smooth frame `e`, let `g` be the square integrable weak derivatives
of a square integrable function `f` along the frame and let the functions `g₂ i j` be weak
derivatives of `g j` along `e i`.  Then `g₂ i j - g₂ j i = ∑ k, c i j k • g k` almost everywhere,
with the structure functions `c` of the frame: this holds for the smooth functions which
approximate `f` together with its first derivatives.

## Main results

* `Manifold.weakFrameDeriv_commutator`: the commutator identity.
-/

open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The commutator of second weak derivatives.**  On a closed manifold with a smooth frame, if
`g` are the square integrable weak derivatives of the square integrable function `f` and `g₂ i j`
is a square integrable weak derivative of `g j` along `e i`, then almost everywhere
`g₂ i j - g₂ j i = ∑ k, c i j k • g k`, with `c` the structure functions of the frame. -/
theorem weakFrameDeriv_commutator (he : IsLocalFrameOn I E ∞ e univ) {f : M → W}
    {g : ι → M → W} {g₂ : ι → ι → M → W} (hf : MemLp f 2 (frameVolume e))
    (hg : ∀ i, MemLp (g i) 2 (frameVolume e)) (hfg : ∀ i, IsWeakFrameDeriv he i f (g i))
    (hg₂ : ∀ i j, MemLp (g₂ i j) 2 (frameVolume e))
    (hgg : ∀ i j, IsWeakFrameDeriv he i (g j) (g₂ i j)) (i j : ι) :
    ∀ᵐ x ∂frameVolume e,
      g₂ i j x - g₂ j i x = ∑ k, structureFunction he i j k x • g k x := by
  have hμ := isLocallyFiniteMeasure_frameVolume he
  have hμf : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨fn, hfn, -, hdfn⟩ := SobolevEmbedding.exists_seq_contMDiff_tendsto he hf hg hfg
  have hei : ∀ k, ContMDiff I I.tangent ∞ fun x => (⟨x, e k x⟩ : TangentBundle I M) := fun k =>
    contMDiff_totalSpace_of_isLocalFrameOn he k
  have hc : ∀ k, Continuous (structureFunction he i j k) := fun k =>
    (contMDiff_structureFunction he i j k).continuous
  have hsm : ∀ k n, ContMDiff I 𝓘(ℝ, W) ∞ (frameDeriv e k (fn n)) := fun k n =>
    contMDiff_frameDeriv (hei k) (hfn n)
  have hL2 : ∀ (p : M → W), Continuous p → MemLp p 2 (frameVolume e) := fun p hp =>
    hp.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace p)
  have hcont : ∀ (a : M → ℝ) (p : M → W), Continuous a → MemLp p 2 (frameVolume e) →
      MemLp (fun x => a x • p x) 2 (frameVolume e) := by
    intro a p ha hp
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
    refine MemLp.of_le_mul (c := C) hp (ha.aestronglyMeasurable.smul hp.1)
      (ae_of_all _ fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x (mem_univ x)) (norm_nonneg _)
  have hint : ∀ (a : M → ℝ) (p : M → W), Continuous a → MemLp p 2 (frameVolume e) →
      Integrable (fun x => a x • p x) (frameVolume e) := fun a p ha hp =>
    (hcont a p ha hp).integrable one_le_two
  set R : M → W := fun x => g₂ i j x - g₂ j i x - ∑ k, structureFunction he i j k x • g k x
  have hRloc : LocallyIntegrable R (frameVolume e) :=
    (((hg₂ i j).sub (hg₂ j i)).sub
      (memLp_finsetSum _ fun k _ => hcont _ _ (hc k) (hg k))).locallyIntegrable one_le_two
  have key : ∀ᵐ x ∂frameVolume e, R x = 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hRloc fun w hw hwc => ?_
    -- the transpose of the derivative along a frame field
    set D : ι → M → ℝ := fun k x => frameDeriv e k w x + frameDivergence he k x * w x
    have hD : ∀ k, Continuous (D k) := fun k =>
      (contMDiff_frameDeriv (hei k) hw).continuous.add
        ((continuous_frameDivergence he k).mul hw.continuous)
    have hwC : ∀ k, Continuous fun x => w x * structureFunction he i j k x := fun k =>
      hw.continuous.mul (hc k)
    have hsmooth : ∀ n, (∑ k, ∫ x, (w x * structureFunction he i j k x) •
          frameDeriv e k (fn n) x ∂frameVolume e) =
        -∫ x, D i x • frameDeriv e j (fn n) x ∂frameVolume e +
          ∫ x, D j x • frameDeriv e i (fn n) x ∂frameVolume e := by
      intro n
      obtain ⟨a1, -, a3⟩ := isWeakFrameDeriv_frameDeriv he i ((hsm j n).of_le (by simp)) w hw hwc
      obtain ⟨b1, -, b3⟩ := isWeakFrameDeriv_frameDeriv he j ((hsm i n).of_le (by simp)) w hw hwc
      rw [← integral_finsetSum _ fun k _ => hint _ _ (hwC k) (hL2 _ (hsm k n).continuous)]
      have h4 : (fun x => ∑ k, (w x * structureFunction he i j k x) • frameDeriv e k (fn n) x) =
          fun x => w x • frameDeriv e i (frameDeriv e j (fn n)) x
            - w x • frameDeriv e j (frameDeriv e i (fn n)) x := by
        funext x
        rw [← smul_sub, frameDeriv_frameDeriv_sub he i j (hfn n) x, Finset.smul_sum]
        simp only [mul_smul]
      rw [h4, integral_sub a1 b1, a3, b3, sub_neg_eq_add]
    have hL1 : ∀ k, Tendsto (fun n =>
        eLpNorm (frameDeriv e k (fn n) - g k) 1 (frameVolume e)) atTop (𝓝 0) := fun k => by
      have hK : (frameVolume e univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h := fun n => eLpNorm (frameDeriv e k (fn n) - g k) 2 (frameVolume e) *
          frameVolume e univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal))
        (by simpa using ENNReal.Tendsto.mul_const (hdfn k) (Or.inr hK)) (fun _ => zero_le)
        fun n => ?_
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
        ((hsm k n).continuous.aestronglyMeasurable.sub (hg k).1)
    have hlim : ∀ (a : M → ℝ) k, Continuous a →
        Tendsto (fun n => ∫ x, a x • frameDeriv e k (fn n) x ∂frameVolume e) atTop
          (𝓝 (∫ x, a x • g k x ∂frameVolume e)) := fun a k ha =>
      (SobolevEmbedding.tendsto_integral_smul ha (fun n => (hL2 _ (hsm k n).continuous).1) (hg k).1
        ((hg k).integrable one_le_two) (hL1 k)).2
    have hl : Tendsto (fun n => ∑ k, ∫ x, (w x * structureFunction he i j k x) •
          frameDeriv e k (fn n) x ∂frameVolume e) atTop
        (𝓝 (∑ k, ∫ x, (w x * structureFunction he i j k x) • g k x ∂frameVolume e)) :=
      tendsto_finsetSum _ fun k _ => hlim _ k (hwC k)
    have hr : Tendsto (fun n => -∫ x, D i x • frameDeriv e j (fn n) x ∂frameVolume e +
          ∫ x, D j x • frameDeriv e i (fn n) x ∂frameVolume e) atTop
        (𝓝 (-∫ x, D i x • g j x ∂frameVolume e + ∫ x, D j x • g i x ∂frameVolume e)) :=
      (hlim _ j (hD i)).neg.add (hlim _ i (hD j))
    have heq := tendsto_nhds_unique (hl.congr hsmooth) hr
    obtain ⟨c1, -, c3⟩ := hgg i j w hw hwc
    obtain ⟨d1, -, d3⟩ := hgg j i w hw hwc
    have hR : (fun x => w x • R x) = fun x => (w x • g₂ i j x - w x • g₂ j i x)
        - ∑ k, (w x * structureFunction he i j k x) • g k x := by
      funext x
      simp only [R, smul_sub, Finset.smul_sum, mul_smul]
    rw [hR, integral_sub (f := fun x => w x • g₂ i j x - w x • g₂ j i x) (c1.sub d1)
        (integrable_finsetSum _ fun k _ => hint _ _ (hwC k) (hg k)),
      integral_sub c1 d1, integral_finsetSum _ fun k _ => hint _ _ (hwC k) (hg k), c3, d3, heq]
    abel
  filter_upwards [key] with x hx
  exact sub_eq_zero.mp hx

end Manifold
