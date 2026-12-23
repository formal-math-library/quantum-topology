/-
The reading in a chart of a function of class `L²_1` cut off in that chart.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.ChartDeriv
import Canon.Lemmas.Manifold.SobolevEmbedding.Euclidean
import Canon.Lemmas.Manifold.WeakFrameLeibniz

/-!
# The reading of a cut off function of class `L²_1`

Let `χ` be a smooth function with compact support in the domain of a chart.  For a real function
`f` with square integrable weak derivatives `g i` along a smooth frame, the reading `W` of `χ f` is
square integrable with compact support, and so is the combination `G` of the readings of the
`χ g i + (e i χ) f` that is its weak derivative along a given vector, with norms bounded by those
of `f` and the `g i`.

## Main result

* `Manifold.SobolevEmbedding.exists_reading`: the properties of `W` and `G`.
-/

open MeasureTheory Set Module Function Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace Manifold.SobolevEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The function that replaces the weak derivative `g i` after multiplication of `f` by `χ`. -/
def cutoffDeriv (e : ι → (x : M) → TangentSpace I x) (χ f : M → ℝ) (g : ι → M → ℝ) (i : ι)
    (x : M) : ℝ :=
  χ x * g i x + frameDeriv e i χ x * f x

omit [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [IsManifold I ∞ M] [Fintype ι]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cut off derivatives vanish outside the support of the cut-off. -/
theorem cutoffDeriv_eq_zero (χ f : M → ℝ) (g : ι → M → ℝ) (i : ι) {x : M} (hx : x ∉ tsupport χ) :
    cutoffDeriv e χ f g i x = 0 := by
  simp [cutoffDeriv, image_eq_zero_of_notMem_tsupport hx,
    frameDeriv_eq_zero_of_notMem_tsupport e i hx]

/-- A continuous function with compact support times a function in `Lᵖ`, with a uniform bound. -/
theorem exists_eLpNorm_mul_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ν : Measure X) {a : X → ℝ} (ha : Continuous a)
    (hc : HasCompactSupport a) (p : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ f : X → ℝ, AEStronglyMeasurable f ν →
      AEStronglyMeasurable (fun x => a x * f x) ν ∧
        eLpNorm (fun x => a x * f x) p ν ≤ C * eLpNorm f p ν := by
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuous ha
  refine ⟨R.toNNReal, fun f hf => ⟨ha.aestronglyMeasurable.mul hf, ?_⟩⟩
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := R.toNNReal) (ae_of_all _ fun x => ?_) p).trans
    (le_of_eq (by rw [ENNReal.ofReal_coe_nnreal]))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hR x).trans (Real.le_coe_toNNReal R)) (norm_nonneg _)

/-- For a cut-off `χ` in a chart and a vector `v`, with `c i` smooth functions with compact
support that are, near the support, the coefficients of `v` in the frame read in the chart: the
reading of `χ f` has the combination of the readings of the cut off derivatives as weak derivative
along `v`, and both are bounded in square mean by `f` and its derivatives. -/
theorem exists_reading [T2Space M] (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ (chartAt H x₀).source) (v : E) :
    ∃ (c : ι → E → ℝ) (C : ℝ≥0), (∀ i, ContDiff ℝ ∞ (c i) ∧ HasCompactSupport (c i)) ∧
      (∀ y ∈ extChartAt I x₀ '' tsupport χ, ∑ i, c i y • chartVectorField (e i) x₀ y = v) ∧
      ∀ (f : M → ℝ) (g : ι → M → ℝ), MemLp f 2 (frameVolume e) →
        (∀ i, MemLp (g i) 2 (frameVolume e)) → (∀ i, IsWeakFrameDeriv he i f (g i)) →
        MemLp (chartExtend I x₀ fun x => χ x * f x) 2 (finBasis ℝ E).addHaar ∧
        MemLp (fun y => ∑ i, c i y * chartExtend I x₀ (cutoffDeriv e χ f g i) y) 2
          (finBasis ℝ E).addHaar ∧
        eLpNorm (fun y => ∑ i, c i y * chartExtend I x₀ (cutoffDeriv e χ f g i) y) 2
            (finBasis ℝ E).addHaar ≤
          C * (eLpNorm f 2 (frameVolume e) + ∑ i, eLpNorm (g i) 2 (frameVolume e)) ∧
        ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          ∫ y, fderiv ℝ ψ y v * chartExtend I x₀ (fun x => χ x * f x) y ∂(finBasis ℝ E).addHaar =
            -∫ y, ψ y * ∑ i, c i y * chartExtend I x₀ (cutoffDeriv e χ f g i) y
              ∂(finBasis ℝ E).addHaar := by
  classical
  have := isLocallyFiniteMeasure_frameVolume he
  set μ := (finBasis ℝ E).addHaar
  have hTo := isOpen_extChartAt_target_of_boundaryless (I := I) x₀
  have hχs' : tsupport χ ⊆ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hK : IsCompact (extChartAt I x₀ '' tsupport χ) :=
    hχc.isCompact.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hχs')
  have hKT : extChartAt I x₀ '' tsupport χ ⊆ (extChartAt I x₀).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt I x₀).map_source (hχs' hx)
  obtain ⟨θ, hθ, hθc, hθT, -, W, hW, hKW, hθW⟩ := DiracSystem.exists_cutoff hK hTo hKT
  obtain ⟨c₀, hc₀, hc₀v⟩ := exists_coordinates he x₀ v
  set c : ι → E → ℝ := fun i y => θ y • c₀ i y
  have hc : ∀ i, ContDiff ℝ ∞ (c i) ∧ HasCompactSupport (c i) := fun i =>
    ⟨DiracSystem.contDiff_smul_of_contDiffOn hTo hθ hθT (hc₀ i), hθc.smul_right⟩
  have hθ1 : ∀ y ∈ extChartAt I x₀ '' tsupport χ, ∀ i, c i y = c₀ i y := fun y hy i => by
    simp [c, hθW y (hKW hy)]
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_chartExtend (V := ℝ) he x₀ hχc.isCompact hχs
    (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_mul_le (frameVolume e) hχ.continuous hχc 2
  have hdχ : ∀ i, Continuous (frameDeriv e i χ) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hχ (by simp)
  choose C₃ hC₃ using fun i => exists_eLpNorm_mul_le (frameVolume e) (hdχ i)
    (hasCompactSupport_frameDeriv e i hχc) 2
  choose C₄ hC₄ using fun i => exists_eLpNorm_mul_le μ (hc i).1.continuous (hc i).2 2
  refine ⟨c, ∑ i, C₄ i * C₁ * (C₂ + C₃ i), hc,
    fun y hy => by simp only [hθ1 y hy, hc₀v y (hKT hy)], fun f g hf hg hfg => ?_⟩
  have hq0 : ∀ i, ∀ x ∉ tsupport χ, cutoffDeriv e χ f g i x = 0 := fun i x hx =>
    cutoffDeriv_eq_zero χ f g i hx
  have hf0 : ∀ x ∉ tsupport χ, χ x * f x = 0 := fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hqm : ∀ i, AEStronglyMeasurable (cutoffDeriv e χ f g i) (frameVolume e) := fun i =>
    (hC₂ (g i) (hg i).1).1.add (hC₃ i f hf.1).1
  set A := eLpNorm f 2 (frameVolume e) + ∑ i, eLpNorm (g i) 2 (frameVolume e) with hA
  have hAtop : A < ⊤ :=
    ENNReal.add_lt_top.2 ⟨hf.eLpNorm_lt_top, ENNReal.sum_lt_top.2 fun i _ => (hg i).eLpNorm_lt_top⟩
  have hAf : eLpNorm f 2 (frameVolume e) ≤ A := le_self_add
  have hAg : ∀ i, eLpNorm (g i) 2 (frameVolume e) ≤ A := fun i =>
    le_add_left (Finset.single_le_sum (f := fun i => eLpNorm (g i) 2 (frameVolume e))
      (fun _ _ => zero_le) (Finset.mem_univ i))
  have hterm : ∀ i, AEStronglyMeasurable
      (fun y => c i y * chartExtend I x₀ (cutoffDeriv e χ f g i) y) μ ∧
      eLpNorm (fun y => c i y * chartExtend I x₀ (cutoffDeriv e χ f g i) y) 2 μ ≤
        (C₄ i * C₁ * (C₂ + C₃ i) : ℝ≥0) * A := by
    intro i
    obtain ⟨hm, h1, -⟩ := hC₁ _ (hqm i) (hq0 i)
    obtain ⟨hm', h2⟩ := hC₄ i _ hm
    refine ⟨hm', h2.trans ?_⟩
    have h3 : eLpNorm (cutoffDeriv e χ f g i) 2 (frameVolume e) ≤ (C₂ + C₃ i : ℝ≥0) * A := by
      refine (eLpNorm_add_le (hC₂ (g i) (hg i).1).1 (hC₃ i f hf.1).1 one_le_two).trans ?_
      rw [ENNReal.coe_add, add_mul]
      exact add_le_add ((hC₂ (g i) (hg i).1).2.trans (mul_le_mul' le_rfl (hAg i)))
        ((hC₃ i f hf.1).2.trans (mul_le_mul' le_rfl hAf))
    calc (C₄ i : ℝ≥0∞) * eLpNorm (chartExtend I x₀ (cutoffDeriv e χ f g i)) 2 μ
        ≤ C₄ i * (C₁ * ((C₂ + C₃ i : ℝ≥0) * A)) :=
          mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl h3))
      _ = _ := by push_cast; ring
  have hGm : AEStronglyMeasurable
      (fun y => ∑ i, c i y * chartExtend I x₀ (cutoffDeriv e χ f g i) y) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hterm i).1
  have hG : eLpNorm (fun y => ∑ i, c i y * chartExtend I x₀ (cutoffDeriv e χ f g i) y) 2 μ ≤
      (∑ i, C₄ i * C₁ * (C₂ + C₃ i) : ℝ≥0) * A := by
    rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => (hterm i).2)
    refine le_of_eq_of_le ?_ (eLpNorm_sum_le (fun i _ => (hterm i).1) one_le_two)
    congr 1
    funext y
    simp
  refine ⟨?_, ⟨hGm, hG.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hAtop)⟩, hG, fun ψ hψ _ => ?_⟩
  · obtain ⟨hm, h1, -⟩ := hC₁ _ (hC₂ f hf.1).1 hf0
    refine ⟨hm, h1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)⟩
    exact (hC₂ f hf.1).2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)
  · rw [integral_fderiv_mul_chartExtend he x₀ hχc.isCompact hχs hf0 hq0 (fun i => ?_) hc₀ hc₀v hψ]
    · congr 1
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hy : y ∈ extChartAt I x₀ '' tsupport χ
      · simp only [hθ1 y hy]
      · simp [chartExtend_eq_zero x₀ (hq0 _) hy]
    · exact (hfg i).smul_left hχ (hdχ i) (hf.locallyIntegrable one_le_two)

end Manifold.SobolevEmbedding
