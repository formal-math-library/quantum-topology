/-
The elliptic estimate of the principal part of the linearised monopole operator, with a constant
from a bound on the structure functions.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.Linearisation
import Canon.Lemmas.SeibergWitten.Compactness.MeanConvergence
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Operator
import Canon.Lemmas.Manifold.FrameDiracType.Garding

/-!
# The elliptic estimate of the principal part

On a framed three-manifold, compact or not, triples of class `L²_1` with compact support in an
open set on which the structure functions are bounded have derivatives bounded in square mean by
the principal part `P` of the linearised operator and the triple, with a constant which depends
on the bound alone: so it is uniform along a cylindrical end.

## Main results

* `SeibergWitten.Cylinder.exists_approx`: approximation by smooth triples with support in the
  open set.
* `SeibergWitten.Cylinder.integral_sq_deriv_le_principal`: the estimate, with the constant
  `principalConstant`.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {U : Set M}

/-- The square of the Euclidean norm of a triple. -/
theorem norm_sq_tripleEquiv (v : V₈) : ‖tripleEquiv v‖ ^ 2 = tripleSq v := by
  rw [← real_inner_self_eq_norm_sq, inner_tripleEquiv 0]
  simp [tripleSq, spinorInner, dotProduct, sq]

/-- Doubling the function does not decrease the norm. -/
theorem norm_le_norm_doubleFunction (p : TripleSpace) : ‖p‖ ≤ ‖doubleFunction p‖ := by
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective p
  refine pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 ?_
  simp only [doubleFunction, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, scaleFunction_apply, norm_sq_tripleEquiv, tripleSq]
  nlinarith [sq_nonneg v.2.2]

/-- Doubling the function at most doubles the norm. -/
theorem norm_doubleFunction_le (p : TripleSpace) : ‖doubleFunction p‖ ≤ 2 * ‖p‖ := by
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective p
  refine pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.1 ?_
  simp only [doubleFunction, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, scaleFunction_apply, mul_pow, norm_sq_tripleEquiv,
    tripleSq]
  nlinarith [sq_nonneg v.1.re, sq_nonneg v.1.imI, sq_nonneg v.1.imJ, sq_nonneg v.1.imK,
    Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => sq_nonneg (v.2.1 k)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

variable {K : Set M} {f : M → V₈} {g : Fin 3 → M → V₈}

/-- Approximation by smooth triples supported in an open set. -/
theorem exists_approx (he : IsLocalFrameOn I E ∞ e univ) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : MemLp f 2 (frameVolume e)) (hg : ∀ i, MemLp (g i) 2 (frameVolume e))
    (hfg : ∀ i, IsWeakFrameDeriv he i f (g i)) (hf0 : ∀ x ∉ K, f x = 0)
    (hg0 : ∀ i, ∀ x ∉ K, g i x = 0) :
    ∃ w : ℕ → M → V₈, (∀ n, ContMDiff I 𝓘(ℝ, V₈) ∞ (w n)) ∧ (∀ n, HasCompactSupport (w n)) ∧
      (∀ n, tsupport (w n) ⊆ U) ∧ ConvergesInMean 2 (frameVolume e) w f ∧
      ∀ i, ConvergesInMean 2 (frameVolume e) (fun n => frameDeriv e i (w n)) (g i) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨θ, hθ1, hθ0, hθI⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hK.isClosed hKL
  obtain ⟨v, hv, hvc, hv2, hdv⟩ :=
    SobolevEmbedding.exists_seq_contMDiff_tendsto_of_compact he hK hf hg hfg hf0 hg0
  have hθv : ∀ n, tsupport (fun x => θ x • v n x) ⊆ L := fun n =>
    closure_minimal (fun x hx => by_contra fun hxL => hx (by simp [hθ0 x hxL])) hL.isClosed
  have hw : ∀ n, ContMDiff I 𝓘(ℝ, V₈) ∞ fun x => θ x • v n x := fun n => θ.contMDiff.smul (hv n)
  have hwc : ∀ n, HasCompactSupport fun x => θ x • v n x := fun n => hL.of_isClosed_subset
    (isClosed_tsupport _) (hθv n)
  have hmem : ∀ {a : M → V₈}, Continuous a → HasCompactSupport a → MemLp a 2 (frameVolume e) :=
    fun ha hac => ha.memLp_of_hasCompactSupport hac
  have hdc : ∀ n i, Continuous (frameDeriv e i (v n)) := fun n i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (hv n) (by simp)
  have hθK : ∀ x ∈ K, (θ : M → ℝ) =ᶠ[𝓝 x] fun _ => 1 := fun x hx =>
    hθ1.filter_mono (nhds_le_nhdsSet hx)
  have hθd : ∀ i, Continuous (frameDeriv e i θ) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous θ.contMDiff
      (by simp)
  refine ⟨fun n x => θ x • v n x, hw, hwc, fun n => (hθv n).trans hLU,
    ⟨fun n => hmem (hw n).continuous (hwc n), hf, ?_⟩, fun i => ⟨fun n => hmem
      (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (hw n)
        (by simp)) (hasCompactSupport_frameDeriv e i (hwc n)), hg i, ?_⟩⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv2 (fun n => zero_le)
      fun n => eLpNorm_mono fun x => ?_
    show ‖θ x • v n x - f x‖ ≤ ‖v n x - f x‖
    by_cases hx : x ∈ K
    · rw [(hθK x hx).self_of_nhds, one_smul]
    · rw [hf0 x hx, sub_zero, sub_zero, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by
        rw [Real.norm_eq_abs, abs_of_nonneg (hθI x).1]; exact (hθI x).2)
  · obtain ⟨C, hC⟩ := (hasCompactSupport_frameDeriv e i (HasCompactSupport.intro hL hθ0)
      ).exists_bound_of_continuous (hθd i)
    have hlim : Tendsto (fun n => eLpNorm (frameDeriv e i (v n) - g i) 2 (frameVolume e) +
        ENNReal.ofReal C * eLpNorm (v n - f) 2 (frameVolume e)) atTop (𝓝 0) := by
      simpa using (hdv i).add (ENNReal.Tendsto.const_mul hv2 (Or.inr ENNReal.ofReal_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
      fun n => ?_
    have heq : (fun x => frameDeriv e i (fun y => θ y • v n y) x) - g i =
        (fun x => θ x • (frameDeriv e i (v n) x - g i x)) +
          fun x => frameDeriv e i θ x • (v n x - f x) := funext fun x => by
      simp only [Pi.sub_apply, Pi.add_apply, smul_sub]
      rw [frameDeriv_fun_smul e i (θ.contMDiff.mdifferentiableAt (by simp))
        ((hv n).mdifferentiableAt (by simp))]
      by_cases hx : x ∈ K
      · have h0 : frameDeriv e i θ x = 0 := by
          unfold frameDeriv
          rw [(hθK x hx).mfderiv_eq, mfderiv_const]
          rfl
        simp [h0, (hθK x hx).self_of_nhds]
      · simp [hf0 x hx, hg0 i x hx]
    show eLpNorm ((fun x => frameDeriv e i (fun y => θ y • v n y) x) - g i) 2 _ ≤ _
    rw [heq]
    refine (eLpNorm_add_le (θ.contMDiff.continuous.aestronglyMeasurable.smul
      ((hdc n i).aestronglyMeasurable.sub (hg i).1))
      ((hθd i).aestronglyMeasurable.smul ((hv n).continuous.aestronglyMeasurable.sub hf.1))
      one_le_two).trans (add_le_add (eLpNorm_mono fun x => ?_) ?_)
    · simp only [Pi.smul_apply', Pi.sub_apply, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by
        rw [Real.norm_eq_abs, abs_of_nonneg (hθI x).1]; exact (hθI x).2)
    · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => by
        simp only [Pi.smul_apply', Pi.sub_apply, norm_smul]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)) _

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Integrals of squared norms pass to limits in mean. -/
theorem tendsto_integral_sq {F : ℕ → M → TripleSpace} {h : M → TripleSpace}
    (hF : ConvergesInMean 2 (frameVolume e) F h) :
    Tendsto (fun n => ∫ x, ‖F n x‖ ^ 2 ∂frameVolume e) atTop
      (𝓝 (∫ x, ‖h x‖ ^ 2 ∂frameVolume e)) := by
  simpa only [real_inner_self_eq_norm_sq] using (hF.tendsto_integral_inner hF).2.2

/-- A linear map on jets is the sum of its values on the components. -/
private theorem clm_jet_eq {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V × (Fin 3 → V) →L[ℝ] W) (a : V)
    (b : Fin 3 → V) :
    L (a, b) = L (a, 0) + L (0, Pi.single 0 (b 0)) + L (0, Pi.single 1 (b 1)) +
      L (0, Pi.single 2 (b 2)) := by
  simp only [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine congrArg (fun c => L (a, c)) (funext fun i => ?_)
  fin_cases i <;> simp

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- A linear map on jets passes to limits in mean. -/
theorem convergesInMean_jetMap {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V × (Fin 3 → V) →L[ℝ] W)
    {w : ℕ → M → V} {dw : Fin 3 → ℕ → M → V} {f : M → V} {g : Fin 3 → M → V}
    (hw : ConvergesInMean 2 (frameVolume e) w f)
    (hdw : ∀ i, ConvergesInMean 2 (frameVolume e) (dw i) (g i)) :
    ConvergesInMean 2 (frameVolume e) (fun n x => L (w n x, fun i => dw i n x))
      fun x => L (f x, fun i => g i x) :=
  ((((hw.clm (L ∘L ContinuousLinearMap.inl ℝ V _)).add
      ((hdw 0).clm (L ∘L ContinuousLinearMap.inr ℝ V _ ∘L ContinuousLinearMap.single ℝ _ 0))).add
      ((hdw 1).clm (L ∘L ContinuousLinearMap.inr ℝ V _ ∘L ContinuousLinearMap.single ℝ _ 1))).add
      ((hdw 2).clm (L ∘L ContinuousLinearMap.inr ℝ V _ ∘L ContinuousLinearMap.single ℝ _ 2))).congr
    (fun n => ae_of_all _ fun x => (clm_jet_eq L (w n x) fun i => dw i n x).symm)
    (ae_of_all _ fun x => (clm_jet_eq L (f x) fun i => g i x).symm)

/-- The constant of the elliptic estimate of the principal part for the bound `N` of the structure
functions; it does not depend on the manifold or the frame. -/
def principalConstant (N : ℝ) : ℝ :=
  4 * FrameDiracType.gardingConstant frameClifford N

/-- It is not negative. -/
theorem principalConstant_nonneg (N : ℝ) : 0 ≤ principalConstant N :=
  mul_nonneg zero_le_four (FrameDiracType.gardingConstant_nonneg _ N)

/-- The elliptic estimate for smooth triples. -/
private theorem integral_sq_deriv_le_smooth (he : IsLocalFrameOn I E ∞ e univ) {N : ℝ}
    {w : M → V₈} (hw : ContMDiff I 𝓘(ℝ, V₈) ∞ w) (hwc : HasCompactSupport w)
    (hN : ∀ x ∈ tsupport w, ∀ i j k, |structureFunction he i j k x| ≤ N) :
    ∫ x, ∑ i, ‖tripleEquiv (frameDeriv e i w x)‖ ^ 2 ∂frameVolume e ≤
      2 * ∫ x, ‖principalCLM (w x, fun i => frameDeriv e i w x)‖ ^ 2 ∂frameVolume e
        + principalConstant N * ∫ x, ‖tripleEquiv (w x)‖ ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  rw [principalConstant]
  set C := FrameDiracType.gardingConstant frameClifford N with hCdef
  have hC0 : 0 ≤ C := FrameDiracType.gardingConstant_nonneg _ N
  set D : V₈ →L[ℝ] TripleSpace := doubleFunction ∘L (tripleEquiv : V₈ →L[ℝ] TripleSpace)
  have hu : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ fun x => D (w x) := D.contMDiff.comp hw
  have huc : HasCompactSupport fun x => D (w x) := hwc.comp_left (map_zero D)
  have hd : ∀ i x, frameDeriv e i (fun y => D (w y)) x =
      doubleFunction (tripleEquiv (frameDeriv e i w x)) := fun i x =>
    frameDeriv_clm_apply e i D (hw.mdifferentiableAt (by simp))
  have h := FrameDiracType.integral_sq_frameDeriv_le_of_bound he (σ := frameClifford)
    inner_frameClifford frameClifford_anticomm hu huc
    fun x hx => hN x (tsupport_comp_subset (map_zero D) w hx)
  rw [← hCdef] at h
  simp only [hd] at h
  have hdw : ∀ i, Continuous (frameDeriv e i w) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hw (by simp)
  have hint : ∀ {G : M → ℝ}, Continuous G → (∀ x ∉ tsupport w, G x = 0) →
      Integrable G (frameVolume e) := fun hG hG0 =>
    hG.integrable_of_hasCompactSupport (HasCompactSupport.intro hwc hG0)
  have hwc' : Continuous w := hw.continuous
  have hw0 : ∀ x ∉ tsupport w, w x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hd0 : ∀ i, ∀ x ∉ tsupport w, frameDeriv e i w x = 0 := fun i x hx =>
    frameDeriv_eq_zero_of_notMem_tsupport e i hx
  have h1 : ∫ x, ∑ i, ‖tripleEquiv (frameDeriv e i w x)‖ ^ 2 ∂frameVolume e ≤
      ∫ x, ∑ i, ‖doubleFunction (tripleEquiv (frameDeriv e i w x))‖ ^ 2 ∂frameVolume e :=
    integral_mono (hint (by fun_prop) fun x hx => by simp [hd0 _ x hx])
      (hint (by fun_prop) fun x hx => by simp [hd0 _ x hx]) fun x =>
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_doubleFunction _) 2
  have h2 : ∫ x, ‖∑ i, frameClifford i (doubleFunction (tripleEquiv (frameDeriv e i w x)))‖ ^ 2
      ∂frameVolume e ≤
        ∫ x, ‖principalCLM (w x, fun i => frameDeriv e i w x)‖ ^ 2 ∂frameVolume e :=
    integral_mono (hint (by fun_prop) fun x hx => by simp [hd0 _ x hx])
      (hint ((principalCLM.continuous.comp (hwc'.prodMk (continuous_pi hdw))).norm.pow 2)
        fun x hx => by simp [principalCLM_apply, hd0 _ x hx])
      fun x => by
        simp only [principalCLM_apply, ← map_sum]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_doubleFunction _) 2
  have h3 : ∫ x, ‖D (w x)‖ ^ 2 ∂frameVolume e ≤
      4 * ∫ x, ‖tripleEquiv (w x)‖ ^ 2 ∂frameVolume e := by
    rw [← integral_const_mul]
    refine integral_mono (hint ((D.continuous.comp hwc').norm.pow 2) fun x hx => by simp [hw0 x hx])
      (hint (((tripleEquiv.continuous.comp hwc').norm.pow 2).const_mul 4)
        fun x hx => by simp [hw0 x hx]) fun x => ?_
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_doubleFunction_le (tripleEquiv (w x))) 2).trans_eq
      (by ring)
  nlinarith [mul_le_mul_of_nonneg_left h3 hC0]

/-- **The elliptic estimate of the principal part.**  The constant depends only on the bound. -/
theorem integral_sq_deriv_le_principal (he : IsLocalFrameOn I E ∞ e univ) {N : ℝ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hN : ∀ x ∈ U, ∀ i j k, |structureFunction he i j k x| ≤ N) (hf : MemLp f 2 (frameVolume e))
    (hg : ∀ i, MemLp (g i) 2 (frameVolume e)) (hfg : ∀ i, IsWeakFrameDeriv he i f (g i))
    (hf0 : ∀ x ∉ K, f x = 0) (hg0 : ∀ i, ∀ x ∉ K, g i x = 0) :
    ∑ i, ∫ x, ‖tripleEquiv (g i x)‖ ^ 2 ∂frameVolume e ≤
      2 * ∫ x, ‖principalCLM (f x, fun i => g i x)‖ ^ 2 ∂frameVolume e
        + principalConstant N * ∫ x, ‖tripleEquiv (f x)‖ ^ 2 ∂frameVolume e := by
  obtain ⟨w, hw, hwc, hwU, hwf, hdw⟩ := exists_approx he hU hK hKU hf hg hfg hf0 hg0
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_integral_sq ((hdw i).clm (tripleEquiv : V₈ →L[ℝ] TripleSpace)))
    (((tendsto_integral_sq (convergesInMean_jetMap principalCLM
        (dw := fun i n => frameDeriv e i (w n)) hwf hdw)).const_mul 2).add
      ((tendsto_integral_sq (hwf.clm (tripleEquiv : V₈ →L[ℝ] TripleSpace))).const_mul (principalConstant N)))
    fun n => ?_
  rw [← integral_finsetSum _ fun i _ => ((hdw i).clm
    (tripleEquiv : V₈ →L[ℝ] TripleSpace)).1 n |>.norm.integrable_sq]
  exact integral_sq_deriv_le_smooth he (hw n) (hwc n) fun x hx => hN x (hwU n hx)


end SeibergWitten.Cylinder
