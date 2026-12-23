/-
Compactness of the solutions of bounded energy on a manifold with an end.
-/
import Canon.Lemmas.Analysis.LongNeck.EndCompactness
import Canon.Lemmas.Manifold.FrameSobolevJetsClosed
import Canon.Lemmas.Manifold.SobolevEmbedding.CompactProduct
import Canon.Lemmas.SeibergWitten.Cylinder.EndEstimate
import Canon.Lemmas.SeibergWitten.Cylinder.TotallyBounded

/-!
# Compactness of the solutions on a manifold with an end

The monopole equations at a bounded configuration `c` are `T_c J + q (J, J) = Y` for a
continuous field `q` of bilinear maps, read almost everywhere, so they make sense without a
multiplication on the whole manifold.  Bounded solutions, for right-hand sides which converge,
converge on every compact piece after passing to a subsequence, by the elliptic estimate and the
compactness of the multiplication there.  If their tails along the end are uniformly small they
converge in `L²_1`, and the solutions form a compact set.

## Main results

* `SeibergWitten.Cylinder.isBoundedCutoff_of_hasCompactSupport`: cut-offs with compact support.
* `SeibergWitten.Cylinder.exists_subseq_cauchySeq_cut`: convergence on a compact piece.
* `SeibergWitten.Cylinder.exists_subseq_tendsto_of_tail`: convergence with small tails.
* `SeibergWitten.Cylinder.isClosed_setOf_endEquation`: the equation is closed.
* `SeibergWitten.Cylinder.isCompact_setOf_endEquation`: the compact set of solutions.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Quaternion Manifold MeasureTheory Module Filter Manifold.SobolevEmbedding

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- A sequence is Cauchy if its differences are bounded by those of two Cauchy sequences. -/
theorem cauchySeq_of_norm_sub_le {X Y Z : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z] {x : ℕ → X} {y : ℕ → Y} {z : ℕ → Z}
    (hy : CauchySeq y) (hz : CauchySeq z) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m n, ‖x m - x n‖ ≤ C * (‖y m - y n‖ + ‖z m - z n‖)) : CauchySeq x := by
  rw [Metric.cauchySeq_iff] at hy hz ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hy (ε / (2 * C + 1)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hz (ε / (2 * C + 1)) (by positivity)
  refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
  have e1 := hN₁ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  have e2 := hN₂ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  simp only [dist_eq_norm] at e1 e2 ⊢
  calc ‖x m - x n‖ ≤ C * (ε / (2 * C + 1) + ε / (2 * C + 1)) :=
        (h m n).trans (mul_le_mul_of_nonneg_left (add_le_add e1.le e2.le) hC)
    _ < ε := by
        rw [← two_mul, ← mul_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith

section Fields

variable {X U V W : Type*} [MeasurableSpace X] {ν : Measure X}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The image of a convergent sequence under a bounded field is Cauchy. -/
private theorem cauchySeq_of_ae_eq_field {A : X → V →L[ℝ] W} (hA : MemLp A ∞ ν)
    {v : ℕ → Lp V 2 ν} {v₀ : Lp V 2 ν} (hv : Tendsto v atTop (𝓝 v₀)) {u : ℕ → Lp W 2 ν}
    (h : ∀ n, u n =ᵐ[ν] fun x => A x (v n x)) : CauchySeq u :=
  ((((fieldMulL ν A hA).continuous.tendsto _).comp hv).congr fun n => Lp.ext
    ((coeFn_fieldMulL hA (v n)).trans (h n).symm)).cauchySeq

/-- A sequence made of the images of convergent sequences under bounded fields and of a sequence
converging in square mean is Cauchy. -/
private theorem cauchySeq_of_ae_eq_fields [CompleteSpace W] {A : X → U →L[ℝ] W} (hA : MemLp A ∞ ν)
    {P : X → V →L[ℝ] W} (hP : MemLp P ∞ ν) {y : ℕ → Lp U 2 ν} {y₀ : Lp U 2 ν}
    (hy : Tendsto y atTop (𝓝 y₀)) {v : ℕ → Lp V 2 ν} {v₀ : Lp V 2 ν}
    (hv : Tendsto v atTop (𝓝 v₀)) {b : ℕ → X → W} {b₀ : X → W} (hb₀ : MemLp b₀ 2 ν)
    (hb : Tendsto (fun n => eLpNorm (b n - b₀) 2 ν) atTop (𝓝 0)) {u : ℕ → Lp W 2 ν}
    (h : ∀ n, u n =ᵐ[ν] fun x => A x (y n x) - b n x + P x (v n x)) : CauchySeq u := by
  set g : ℕ → Lp W 2 ν := fun n => fieldMulL ν A hA (y n) + fieldMulL ν P hP (v n) - u n
  have hg : ∀ n, g n =ᵐ[ν] b n := fun n => by
    filter_upwards [Lp.coeFn_sub (fieldMulL ν A hA (y n) + fieldMulL ν P hP (v n)) (u n),
      Lp.coeFn_add (fieldMulL ν A hA (y n)) (fieldMulL ν P hP (v n)),
      coeFn_fieldMulL hA (y n), coeFn_fieldMulL hP (v n), h n] with x h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, h4, h5]
    abel
  have hlim : Tendsto g atTop (𝓝 (hb₀.toLp b₀)) := by
    refine tendsto_iff_edist_tendsto_0.2 (hb.congr fun n => ?_)
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((hg n).symm.sub hb₀.coeFn_toLp.symm)
  refine ((((((fieldMulL ν A hA).continuous.tendsto _).comp hy).add
    (((fieldMulL ν P hP).continuous.tendsto _).comp hv)).sub hlim).congr fun n => ?_).cauchySeq
  simp only [g, Function.comp_apply, sub_sub_cancel]

variable [TopologicalSpace X] [BorelSpace X] {θ : X → ℝ}

/-- A continuous field vanishing outside a compact set is bounded. -/
private theorem memLp_top_of_compact [SecondCountableTopology (V →L[ℝ] W)] {A : X → V →L[ℝ] W}
    (hA : Continuous A) {K : Set X} (hK : IsCompact K) (hs : ∀ x ∉ K, A x = 0) :
    MemLp A ∞ ν := by
  obtain ⟨C, hC⟩ := (hK.image hA.norm).bddAbove
  refine memLp_top_of_bound hA.aestronglyMeasurable (max C 0) (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ K
  · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · rw [hs x hx, norm_zero]
    exact le_max_right _ _

/-- A cut-off times a fixed map is a bounded field. -/
private theorem memLp_top_smul_const [SecondCountableTopology (V →L[ℝ] W)] (hθ : Continuous θ)
    (hθc : HasCompactSupport θ) (A : V →L[ℝ] W) : MemLp (fun x => θ x • A) ∞ ν :=
  memLp_top_of_compact (hθ.smul continuous_const) hθc.isCompact fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

/-- The quadratic part cut off converges. -/
private theorem tendsto_cut_bilin [SecondCountableTopology (V →L[ℝ] V →L[ℝ] W)]
    (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    {q : X → V →L[ℝ] V →L[ℝ] W} (hq : Continuous q) {f : ℕ → X → V} {F : X → V}
    (hf : ∀ n, AEStronglyMeasurable (f n) ν) (hF : MemLp F 4 ν)
    (hlim : Tendsto (fun n => eLpNorm (f n - F) 4 ν) atTop (𝓝 0)) :
    MemLp (fun x => θ x • q x (F x) (F x)) 2 ν ∧
      Tendsto (fun n => eLpNorm ((fun x => θ x • q x (f n x) (f n x)) -
        fun x => θ x • q x (F x) (F x)) 2 ν) atTop (𝓝 0) := by
  set K := tsupport θ
  have hKm : MeasurableSet K := (isClosed_tsupport θ).measurableSet
  obtain ⟨C, hC'⟩ := (hθc.isCompact.image
    ((continuous_norm (E := V →L[ℝ] V →L[ℝ] W)).comp hq)).bddAbove
  have hC : ∀ x ∈ K, ‖q x‖ ≤ C := fun x hx => hC' ⟨x, hx, rfl⟩
  obtain ⟨D, hD⟩ := hθc.exists_bound_of_continuous hθ
  have hB : ∀ x v w, K.indicator q x (θ x • v) w = θ x • q x v w := fun x v w => by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, map_smul, smul_apply]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_apply,
        zero_apply]
      exact (zero_smul ℝ _).symm
  have hCB : ∀ x, ‖K.indicator q x‖ ≤ max C 0 := fun x => by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact (hC x hx).trans (le_max_left _ _)
    · rw [indicator_of_notMem hx]
      exact (norm_zero (E := V →L[ℝ] V →L[ℝ] W)).le.trans (le_max_right _ _)
  have hF' : MemLp (fun x => θ x • F x) 4 ν := MemLp.of_le_mul (c := D) hF
    (hθ.aestronglyMeasurable.smul hF.1) (ae_of_all _ fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _))
  have hlim' : Tendsto (fun n => eLpNorm ((fun x => θ x • f n x) - fun x => θ x • F x) 4 ν) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n => (D.toNNReal : ℝ≥0∞) * eLpNorm (f n - F) 4 ν) ?_ (fun _ => zero_le) fun n => ?_
    · simpa using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.coe_ne_top)
    · refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := D.toNNReal)
        (ae_of_all _ fun x => NNReal.coe_le_coe.1 ?_) _
      simp only [coe_nnnorm, NNReal.coe_mul, Pi.sub_apply]
      rw [← smul_sub, norm_smul]
      exact mul_le_mul_of_nonneg_right ((hD x).trans (Real.le_coe_toNNReal D)) (norm_nonneg _)
  obtain ⟨h1, h2⟩ := tendsto_eLpNorm_bilin_sub (B := fun x => K.indicator q x)
    (hq.stronglyMeasurable.indicator hKm).aestronglyMeasurable hCB
    (a := fun n x => θ x • f n x) (b := f) (F := fun x => θ x • F x) (G := F)
    (fun n => hθ.aestronglyMeasurable.smul (hf n)) hf hF' hF hlim' hlim
  simp only [hB] at h1 h2
  exact ⟨h1, h2⟩

end Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {c : M → C₇}
  (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
  {q : M → V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace}

omit [SigmaCompactSpace M] in
/-- The function of a cut-off jet, with its representative which vanishes outside the support. -/
theorem exists_cut_rep {θ : M → ℝ} (hθ : IsBoundedCutoff e θ) (J : ↥(frameSobolevJets V₈ he)) :
    MemLp (fun x => θ x • (J.1 x).1) 2 (frameVolume e) ∧
      (∀ i, MemLp (fun x => ((jetSmul he hθ J).1 x).2 i) 2 (frameVolume e)) ∧
      (∀ i, IsWeakFrameDeriv he i (fun x => θ x • (J.1 x).1)
        fun x => ((jetSmul he hθ J).1 x).2 i) ∧
      eLpNorm (fun x => θ x • (J.1 x).1) 2 (frameVolume e) +
          ∑ i, eLpNorm (fun x => ((jetSmul he hθ J).1 x).2 i) 2 (frameVolume e) ≤
        4 * ENNReal.ofReal (‖jetSmul he hθ J‖) := by
  set P := (jetSmul he hθ J).1
  have hae : (fun x => θ x • (J.1 x).1) =ᵐ[frameVolume e] fun x => (P x).1 := by
    filter_upwards [coeFn_jetSmul he hθ J] with x hx
    rw [hx]
  have hP : eLpNorm P 2 (frameVolume e) = ENNReal.ofReal ‖jetSmul he hθ J‖ := by
    rw [← Lp.enorm_def, ← ofReal_norm]
    rfl
  refine ⟨(memLp_congr_ae hae).2
      ((ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp' (Lp.memLp P)),
    fun i => ((ContinuousLinearMap.proj i : (Fin 3 → V₈) →L[ℝ] V₈).comp
      (ContinuousLinearMap.snd ℝ V₈ (Fin 3 → V₈))).comp_memLp' (Lp.memLp P),
    fun i => ((jetSmul he hθ J).2 i).congr hae.symm EventuallyEq.rfl, ?_⟩
  rw [← hP, eLpNorm_congr_ae hae]
  refine (add_le_add (eLpNorm_mono fun x => norm_fst_le _) (Finset.sum_le_sum fun i _ =>
    eLpNorm_mono fun x => (norm_le_pi_norm _ i).trans (norm_snd_le _))).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

omit [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
include he in
/-- A smooth function with compact support is a cut-off. -/
theorem isBoundedCutoff_of_hasCompactSupport {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hθc : HasCompactSupport θ) : IsBoundedCutoff e θ := by
  have hd : ∀ i, Continuous (frameDeriv e i θ) := fun i => continuous_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hθ (by simp)
  have hcs : HasCompactSupport (fun x => |θ x| + ∑ i, |frameDeriv e i θ x|) := by
    refine HasCompactSupport.intro hθc.isCompact fun x hx => ?_
    simp [image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e _ hx]
  obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous
    (hθ.continuous.abs.add (continuous_finsetSum _ fun i _ => (hd i).abs))
  refine ⟨hθ, C, fun x => ?_⟩
  have h := (Real.norm_eq_abs _).symm.trans_le (hC x)
  rw [abs_of_nonneg (by positivity)] at h
  have hs : ∀ i, |frameDeriv e i θ x| ≤ ∑ i, |frameDeriv e i θ x| := fun i =>
    Finset.single_le_sum (f := fun i => |frameDeriv e i θ x|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
  exact ⟨(le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)).trans h,
    fun i => ((hs i).trans (le_add_of_nonneg_left (abs_nonneg _))).trans h⟩

/-- The symbol of the differential of a cut-off, on the values. -/
private def cutSymbol (e : Fin 3 → (x : M) → TangentSpace I x) (θ : M → ℝ) (x : M) :
    V₈ →L[ℝ] TripleSpace :=
  principalCLM ∘L (ContinuousLinearMap.inr ℝ V₈ (Fin 3 → V₈)).comp
    (ContinuousLinearMap.pi fun i => frameDeriv e i θ x • ContinuousLinearMap.id ℝ V₈)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] in
private theorem cutSymbol_apply (θ : M → ℝ) (x : M) (v : V₈) :
    cutSymbol e θ x v = principalCLM ((0 : V₈), fun i => frameDeriv e i θ x • v) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem cutSymbol_continuous (he : IsLocalFrameOn I E ∞ e univ) {θ : M → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) : Continuous (cutSymbol e θ) :=
  continuous_clm_apply.2 fun v => by
    simp only [cutSymbol_apply]
    exact principalCLM.continuous.comp (continuous_const.prodMk (continuous_pi fun i =>
      (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hθ
        (by simp)).smul continuous_const))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] in
private theorem cutSymbol_eq_zero {θ : M → ℝ} {x : M} (hx : x ∉ tsupport θ) :
    cutSymbol e θ x = 0 :=
  ContinuousLinearMap.ext fun v => by
    rw [cutSymbol_apply, zero_apply, show (fun i => frameDeriv e i θ x • v) = 0 from
      funext fun i => by simp [frameDeriv_eq_zero_of_notMem_tsupport e _ hx]]
    exact map_zero principalCLM

omit [SigmaCompactSpace M] in
include hc in
/-- A solution cut off: the operator on it in terms of a larger cut-off. -/
private theorem boundedLinearization_cut_eq {θ θ' : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (hθθ' : ∀ x ∈ tsupport θ, θ' x = 1) (J : ↥(frameSobolevJets V₈ he))
    {y : M → TripleSpace}
    (heq : ∀ᵐ x ∂frameVolume e,
      boundedLinearization he u c hc J x + q x (J.1 x).1 (J.1 x).1 = y x) :
    boundedLinearization he u c hc (jetSmul he hθ J) =ᵐ[frameVolume e] fun x =>
      θ x • y x - θ x • q x (θ' x • (J.1 x).1) (θ' x • (J.1 x).1)
        + cutSymbol e θ x (θ' x • (J.1 x).1) := by
  filter_upwards [coeFn_boundedLinearization_jetSmul hc hθ J, heq] with x h1 h2
  rw [h1, ← h2]
  by_cases hx : x ∈ tsupport θ
  · rw [hθθ' x hx, one_smul, cutSymbol_apply, smul_add, add_sub_cancel_right]
  · rw [image_eq_zero_of_notMem_tsupport hx, cutSymbol_eq_zero hx]
    simp only [zero_smul, zero_apply, sub_zero, zero_add]
    rw [← cutSymbol_apply, cutSymbol_eq_zero hx, zero_apply]

omit [SigmaCompactSpace M] in
/-- The value of a cut-off in terms of a larger cut-off. -/
private theorem tripleIncl_cut_eq {θ θ' : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (hθθ' : ∀ x ∈ tsupport θ, θ' x = 1) (J : ↥(frameSobolevJets V₈ he)) :
    tripleIncl he (jetSmul he hθ J) =ᵐ[frameVolume e] fun x =>
      θ x • tripleEquiv (θ' x • (J.1 x).1) := by
  filter_upwards [coeFn_tripleIncl he (jetSmul he hθ J), coeFn_jetSmul he hθ J] with x h1 h2
  rw [h1, h2, map_smul]
  by_cases hx : x ∈ tsupport θ
  · rw [hθθ' x hx, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]

omit [SigmaCompactSpace M] in
include hc in
/-- The operator and the value of solutions cut off converge if the larger cut-offs do. -/
private theorem cauchySeq_cut_fields {θ θ' : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (hθc : HasCompactSupport θ) (hθθ' : ∀ x ∈ tsupport θ, θ' x = 1) (hq : Continuous q)
    {J : ℕ → ↥(frameSobolevJets V₈ he)}
    {Y : ℕ → Lp TripleSpace 2 (frameVolume e)} {Y₀ : Lp TripleSpace 2 (frameVolume e)}
    (hY : Tendsto Y atTop (𝓝 Y₀))
    (heq : ∀ n, ∀ᵐ x ∂frameVolume e,
      boundedLinearization he u c hc (J n) x + q x ((J n).1 x).1 ((J n).1 x).1 = Y n x)
    (hf : ∀ n, MemLp (fun x => θ' x • ((J n).1 x).1) 2 (frameVolume e))
    {F₁ F : M → V₈} (hF₁ : MemLp F₁ 2 (frameVolume e)) (hF : MemLp F 4 (frameVolume e))
    (hlim₁ : Tendsto (fun n => eLpNorm ((fun x => θ' x • ((J n).1 x).1) - F₁) 2 (frameVolume e))
      atTop (𝓝 0))
    (hlim : Tendsto (fun n => eLpNorm ((fun x => θ' x • ((J n).1 x).1) - F) 4 (frameVolume e))
      atTop (𝓝 0)) :
    CauchySeq (fun n => boundedLinearization he u c hc (jetSmul he hθ (J n))) ∧
      CauchySeq fun n => tripleIncl he (jetSmul he hθ (J n)) := by
  have hW : Tendsto (fun n => (hf n).toLp _) atTop (𝓝 (hF₁.toLp F₁)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf F₁ hF₁).2 hlim₁
  obtain ⟨hBmem, hBlim⟩ :=
    tendsto_cut_bilin hθ.contMDiff.continuous hθc hq (fun n => (hf n).1) hF hlim
  have hPm : MemLp (cutSymbol e θ) ∞ (frameVolume e) :=
    memLp_top_of_compact (cutSymbol_continuous he hθ.contMDiff) hθc.isCompact
      fun x hx => cutSymbol_eq_zero hx
  constructor
  · refine cauchySeq_of_ae_eq_fields
      (memLp_top_smul_const hθ.contMDiff.continuous hθc (ContinuousLinearMap.id ℝ TripleSpace))
      hPm hY hW hBmem hBlim fun n => ?_
    filter_upwards [boundedLinearization_cut_eq hc hθ hθθ' (J n) (heq n), (hf n).coeFn_toLp]
      with x h1 h2
    rw [h1, h2]
    rfl
  · refine cauchySeq_of_ae_eq_field
      (memLp_top_smul_const hθ.contMDiff.continuous hθc (tripleEquiv : V₈ →L[ℝ] TripleSpace))
      hW fun n => ?_
    filter_upwards [tripleIncl_cut_eq hθ hθθ' (J n), (hf n).coeFn_toLp] with x h1 h2
    rw [h1, h2]
    rfl

include hc in
/-- **Convergence on a compact piece.**  Bounded solutions for converging right-hand sides have,
after cutting off with compact support, a convergent subsequence. -/
theorem exists_subseq_cauchySeq_cut (hE : finrank ℝ E = 3) (hq : Continuous q) {θ : M → ℝ}
    (hθ : IsBoundedCutoff e θ) (hθc : HasCompactSupport θ)
    {J : ℕ → ↥(frameSobolevJets V₈ he)} {R : ℝ} (hJ : ∀ n, ‖J n‖ ≤ R)
    {Y : ℕ → Lp TripleSpace 2 (frameVolume e)} {Y₀ : Lp TripleSpace 2 (frameVolume e)}
    (hY : Tendsto Y atTop (𝓝 Y₀))
    (heq : ∀ n, ∀ᵐ x ∂frameVolume e,
      boundedLinearization he u c hc (J n) x + q x ((J n).1 x).1 ((J n).1 x).1 = Y n x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq fun n => jetSmul he hθ (J (φ n)) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L₀, hL₀, hKL⟩ := exists_compact_superset hθc.isCompact
  obtain ⟨θ', hθ'1, hθ'0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I
    (n := (⊤ : ℕ∞)) (isClosed_tsupport θ) hKL
  have hθ' : IsBoundedCutoff e θ' := isBoundedCutoff_of_hasCompactSupport (he := he)
    θ'.contMDiff (HasCompactSupport.intro hL₀ hθ'0)
  have hθθ' : ∀ x ∈ tsupport θ, θ' x = 1 := fun x hx =>
    (hθ'1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  have hrep := fun n => exists_cut_rep (he := he) hθ' (J n)
  set A : ℝ := ‖jetSmul (V := V₈) he hθ'‖ * R
  have hbound : ∀ n, eLpNorm (fun x => θ' x • ((J n).1 x).1) 2 (frameVolume e) +
      ∑ i, eLpNorm (fun x => ((jetSmul he hθ' (J n)).1 x).2 i) 2 (frameVolume e) ≤
        ((4 * A.toNNReal : ℝ≥0) : ℝ≥0∞) := fun n => by
    refine (hrep n).2.2.2.trans ?_
    push_cast
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (((jetSmul he hθ').le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hJ n) (ContinuousLinearMap.opNorm_nonneg _))))
  have hf0 : ∀ n, ∀ x ∉ L₀, (fun x => θ' x • ((J n).1 x).1) x = 0 := fun n x hx => by
    simp [hθ'0 x hx]
  obtain ⟨φ₁, F₁, hφ₁, hF₁, hlim₁⟩ := exists_subseq_tendsto_eLpNorm_of_compact he hL₀
    (fun n => (hrep n).1) (fun n => (hrep n).2.1) (fun n => (hrep n).2.2.1) hf0 hbound
  obtain ⟨φ₂, F, hφ₂, hF, hlim⟩ := exists_subseq_tendsto_eLpNorm_four_of_compact hE he hL₀
    (fun n => (hrep (φ₁ n)).1) (fun n => (hrep (φ₁ n)).2.1) (fun n => (hrep (φ₁ n)).2.2.1)
    (fun n => hf0 _) (fun n => hbound _)
  obtain ⟨hT, hI⟩ := cauchySeq_cut_fields hc hθ hθc hθθ' hq
    (J := fun n => J (φ₁ (φ₂ n))) (hY.comp (hφ₁.comp hφ₂).tendsto_atTop) (fun n => heq _)
    (fun n => (hrep _).1) hF₁ hF (hlim₁.comp hφ₂.tendsto_atTop) hlim
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_isCompact he hc hθc.isCompact
  have hmem : ∀ n, jetSmul he hθ (J n) ∈ supportedJets he (tsupport θ) := fun n => by
    filter_upwards [coeFn_jetSmul he hθ (J n)] with x hx hxK
    rw [hx]
    simp [image_eq_zero_of_notMem_tsupport hxK, frameDeriv_eq_zero_of_notMem_tsupport e _ hxK]
    rfl
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, cauchySeq_of_norm_sub_le hT hI hC0 fun m n => ?_⟩
  have h := hC _ (Submodule.sub_mem _ (hmem (φ₁ (φ₂ m))) (hmem (φ₁ (φ₂ n))))
  rw [map_sub, map_sub] at h
  exact h

omit [T2Space M] [SigmaCompactSpace M] in
include hc in
/-- **The equation is closed**: limits of solutions solve the limiting equation. -/
theorem endEquation_of_tendsto {J : ℕ → ↥(frameSobolevJets V₈ he)}
    {J₀ : ↥(frameSobolevJets V₈ he)} (hJ : Tendsto J atTop (𝓝 J₀))
    {Y : ℕ → Lp TripleSpace 2 (frameVolume e)} {Y₀ : Lp TripleSpace 2 (frameVolume e)}
    (hY : Tendsto Y atTop (𝓝 Y₀))
    (heq : ∀ n, ∀ᵐ x ∂frameVolume e,
      boundedLinearization he u c hc (J n) x + q x ((J n).1 x).1 ((J n).1 x).1 = Y n x) :
    ∀ᵐ x ∂frameVolume e,
      boundedLinearization he u c hc J₀ x + q x (J₀.1 x).1 (J₀.1 x).1 = Y₀ x := by
  have h : Tendsto (fun n => ((J n).1, boundedLinearization he u c hc (J n), Y n)) atTop
      (𝓝 (J₀.1, boundedLinearization he u c hc J₀, Y₀)) :=
    ((continuous_subtype_val.tendsto _).comp hJ).prodMk_nhds
      ((((boundedLinearization he u c hc).continuous.tendsto _).comp hJ).prodMk_nhds hY)
  obtain ⟨φ₁, hφ₁, h1⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((continuous_fst.tendsto _).comp h)).exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂, h2⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((continuous_fst.comp continuous_snd).tendsto _).comp
      (h.comp hφ₁.tendsto_atTop))).exists_seq_tendsto_ae
  obtain ⟨φ₃, hφ₃, h3⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((continuous_snd.comp continuous_snd).tendsto _).comp
      ((h.comp hφ₁.tendsto_atTop).comp hφ₂.tendsto_atTop))).exists_seq_tendsto_ae
  filter_upwards [h1, h2, h3, ae_all_iff.2 heq] with x hx1 hx2 hx3 hx
  have hJx := ((continuous_fst.tendsto (J₀.1 x)).comp
    ((hx1.comp hφ₂.tendsto_atTop).comp hφ₃.tendsto_atTop))
  refine tendsto_nhds_unique (((hx2.comp hφ₃.tendsto_atTop)).add
    (((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.tendsto _).comp
      ((((q x).continuous.tendsto _).comp hJx).prodMk_nhds hJx))) (hx3.congr fun n => ?_)
  exact (hx _).symm

omit [T2Space M] [SigmaCompactSpace M] in
include hc in
/-- The solutions form a closed set. -/
theorem isClosed_setOf_endEquation
    (a : Lp TripleSpace 2 (frameVolume e)) :
    IsClosed {J : ↥(frameSobolevJets V₈ he) | ∀ᵐ x ∂frameVolume e,
      boundedLinearization he u c hc J x + q x (J.1 x).1 (J.1 x).1 = a x} :=
  IsSeqClosed.isClosed fun _ _ hx hlim => endEquation_of_tendsto hc hlim tendsto_const_nhds hx

include hc in
/-- **Convergence with small tails**: bounded solutions for converging right-hand sides whose
tails go to zero uniformly have a subsequence converging to a solution. -/
theorem exists_subseq_tendsto_of_tail (hE : finrank ℝ E = 3) (hq : Continuous q)
    {θ : ℕ → M → ℝ} (hθ : ∀ k, IsBoundedCutoff e (θ k)) (hθc : ∀ k, HasCompactSupport (θ k))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    {J : ℕ → ↥(frameSobolevJets V₈ he)} {R : ℝ} (hJ : ∀ n, ‖J n‖ ≤ R)
    (htail : ∀ n k, ‖J n - jetSmul he (hθ k) (J n)‖ ≤ r k)
    {Y : ℕ → Lp TripleSpace 2 (frameVolume e)} {Y₀ : Lp TripleSpace 2 (frameVolume e)}
    (hY : Tendsto Y atTop (𝓝 Y₀))
    (heq : ∀ n, ∀ᵐ x ∂frameVolume e,
      boundedLinearization he u c hc (J n) x + q x ((J n).1 x).1 ((J n).1 x).1 = Y n x) :
    ∃ (φ : ℕ → ℕ) (J₀ : ↥(frameSobolevJets V₈ he)), StrictMono φ ∧
      Tendsto (J ∘ φ) atTop (𝓝 J₀) ∧ ∀ᵐ x ∂frameVolume e,
        boundedLinearization he u c hc J₀ x + q x (J₀.1 x).1 (J₀.1 x).1 = Y₀ x := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have hYc := hY.isCompact_insert_range
  have hpiece : ∀ k, TotallyBounded (jetSmul he (hθ k) '' range J) := fun k => by
    refine totallyBounded_of_forall_subseq_cauchySeq fun y hy => ?_
    choose m hm using fun j => exists_range_iff.1 (hy j)
    obtain ⟨Y₁, -, ψ, hψ, hYψ⟩ := hYc.tendsto_subseq (x := Y ∘ m) fun j =>
      mem_insert_of_mem _ (mem_range_self _)
    obtain ⟨χ, hχ, hcau⟩ := exists_subseq_cauchySeq_cut hc hE hq (hθ k) (hθc k)
      (J := fun j => J (m (ψ j))) (fun j => hJ _) hYψ fun j => heq _
    refine ⟨ψ ∘ χ, hψ.comp hχ, ?_⟩
    have hy' : y ∘ (ψ ∘ χ) = fun j => jetSmul he (hθ k) (J (m (ψ (χ j)))) := funext fun j =>
      (hm _).symm
    rw [hy']
    exact hcau
  have htb : TotallyBounded (range J) := LongNeck.totallyBounded_of_pieces
    (fun k => jetSmul he (hθ k)) (fun _ => ContinuousLinearMap.id ℝ _) hpiece hr
    fun x hx k => by
      obtain ⟨n, rfl⟩ := hx
      exact htail n k
  obtain ⟨J₀, -, φ, hφ, hlim⟩ := (htb.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
    (x := J) fun n => subset_closure (mem_range_self n)
  exact ⟨φ, J₀, hφ, hlim, endEquation_of_tendsto hc hlim (hY.comp hφ.tendsto_atTop)
    fun n => heq (φ n)⟩

include hc in
/-- **Compactness of the solutions**: the solutions of norm at most `R` with tails at most `r`
form a compact set. -/
theorem isCompact_setOf_endEquation (hE : finrank ℝ E = 3) (hq : Continuous q)
    {θ : ℕ → M → ℝ} (hθ : ∀ k, IsBoundedCutoff e (θ k)) (hθc : ∀ k, HasCompactSupport (θ k))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (R : ℝ) (a : Lp TripleSpace 2 (frameVolume e)) :
    IsCompact {J : ↥(frameSobolevJets V₈ he) | ‖J‖ ≤ R ∧
      (∀ k, ‖J - jetSmul he (hθ k) J‖ ≤ r k) ∧ ∀ᵐ x ∂frameVolume e,
        boundedLinearization he u c hc J x + q x (J.1 x).1 (J.1 x).1 = a x} := by
  refine IsSeqCompact.isCompact fun J hJ => ?_
  obtain ⟨φ, J₀, hφ, hlim, h0⟩ := exists_subseq_tendsto_of_tail hc hE hq hθ hθc hr
    (fun n => (hJ n).1) (fun n => (hJ n).2.1) tendsto_const_nhds fun n => (hJ n).2.2
  refine ⟨J₀, ⟨le_of_tendsto' hlim.norm fun n => (hJ _).1, fun k => ?_, h0⟩, φ, hφ, hlim⟩
  exact le_of_tendsto' ((hlim.sub (((jetSmul he (hθ k)).continuous.tendsto _).comp hlim)).norm)
    fun n => (hJ _).2.1 k

end SeibergWitten.Cylinder
