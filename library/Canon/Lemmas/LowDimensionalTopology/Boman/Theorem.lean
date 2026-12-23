/-
Boman's theorem in finite dimension.
-/
import Canon.Lemmas.LowDimensionalTopology.Boman.LineDerivatives
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Boman's theorem

A real function on an open subset of a finite-dimensional space is smooth when its composite with
every smooth curve in that set is smooth.

For a compactly supported function the pure derivatives along an orthonormal basis are bounded
and measurable, so their integrals bound every power of the frequency times the Fourier
transform; Fourier inversion then gives the smoothness.

## Main results

* `LowDimensionalTopology.Boman.contDiff_of_curves`: compactly supported functions.
* `LowDimensionalTopology.Boman.contDiffOn_of_curves`: functions on an open set.
-/

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff FourierTransform RealInnerProductSpace Real

namespace LowDimensionalTopology.Boman

variable {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ}

/-- The function of frequency `w`: `x ↦ exp (-2πi⟪x, w⟫)`. -/
def character (w x : EuclideanSpace ℝ ι) : ℂ :=
  Complex.exp (((-2 * π * ⟪x, w⟫ : ℝ) : ℂ) * Complex.I)

/-- The character is continuous. -/
theorem continuous_character (w : EuclideanSpace ℝ ι) : Continuous (character w) := by
  unfold character
  fun_prop

/-- The derivative of the character along a line. -/
theorem hasLineDerivAt_character (w x v : EuclideanSpace ℝ ι) :
    HasLineDerivAt ℝ (character w)
      (((-2 * π * ⟪v, w⟫ : ℝ) : ℂ) * Complex.I * character w x) x v := by
  have h1 : HasDerivAt (fun t : ℝ => -2 * π * ⟪x + t • v, w⟫) (-2 * π * ⟪v, w⟫) 0 := by
    have h : (fun t : ℝ => -2 * π * ⟪x + t • v, w⟫) =
        fun t => -2 * π * ⟪x, w⟫ + t * (-2 * π * ⟪v, w⟫) := by
      funext t
      rw [inner_add_left, real_inner_smul_left]
      ring
    rw [h]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-2 * π * ⟪v, w⟫)).const_add (-2 * π * ⟪x, w⟫)
  have h2 := (h1.ofReal_comp.mul_const Complex.I).cexp
  refine h2.congr_deriv ?_
  simp only [character, zero_smul, add_zero]
  rw [mul_comm]

variable (hf : ∀ c : ℝ → EuclideanSpace ℝ ι, ContDiff ℝ ∞ c → ContDiff ℝ ∞ (f ∘ c))
  (hfs : HasCompactSupport f)

include hf hfs in
/-- The pure derivatives are bounded and supported in the support of the function, hence
integrable. -/
theorem integrable_pureDeriv (v : EuclideanSpace ℝ ι) (j : ℕ) :
    Integrable fun x => (pureDeriv f v j x : ℂ) := by
  obtain ⟨C, hC⟩ := exists_bound_pureDeriv hf v j hfs
  have hsupp : support (fun x => (pureDeriv f v j x : ℂ)) ⊆ tsupport f := fun x hx => by
    by_contra h
    exact hx (by simp [pureDeriv_eq_zero_of_notMem_tsupport v j h])
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  exact Measure.integrableOn_of_bounded hfs.measure_lt_top.ne
    (Complex.measurable_ofReal.comp (measurable_pureDeriv hf v j)).aestronglyMeasurable
    ((ae_restrict_mem (isClosed_tsupport f).measurableSet).mono fun x hx => by
      simpa [Complex.norm_real] using hC x hx)

include hf hfs in
/-- The Fourier transform of the derivative along a line. -/
theorem fourier_pureDeriv_succ (v w : EuclideanSpace ℝ ι) (j : ℕ) :
    𝓕 (fun x => (pureDeriv f v (j + 1) x : ℂ)) w =
      ((2 * π * ⟪v, w⟫ : ℝ) : ℂ) * Complex.I * 𝓕 (fun x => (pureDeriv f v j x : ℂ)) w := by
  have hb : ∀ x, ‖character w x‖ ≤ 1 := fun x =>
    le_of_eq (Complex.norm_exp_ofReal_mul_I _)
  have hint : ∀ i, Integrable fun x => (pureDeriv f v i x : ℂ) * character w x := fun i =>
    (integrable_pureDeriv hf hfs v i).mul_bdd (continuous_character w).aestronglyMeasurable
      (Eventually.of_forall hb)
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (B := ContinuousLinearMap.mul ℝ ℂ)
    (f := fun x => (pureDeriv f v j x : ℂ)) (f' := fun x => (pureDeriv f v (j + 1) x : ℂ))
    (g := character w)
    (g' := fun x => ((-2 * π * ⟪v, w⟫ : ℝ) : ℂ) * Complex.I * character w x) (v := v)
    (hint (j + 1)) ?_ (hint j)
    (fun x _ => (hasLineDerivAt_pureDeriv hf v j x).ofReal_comp)
    (fun x _ => hasLineDerivAt_character w x v)
  · simp only [Real.fourier_eq', smul_eq_mul]
    change ∫ x, character w x * _ = _ * ∫ x, character w x * _
    simp only [mul_comm (character w _)]
    simp only [ContinuousLinearMap.mul_apply'] at hibp
    rw [← neg_neg (∫ x, (pureDeriv f v (j + 1) x : ℂ) * character w x), ← hibp,
      ← integral_neg, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by push_cast; ring)
  · refine ((hint j).const_mul (((-2 * π * ⟪v, w⟫ : ℝ) : ℂ) * Complex.I)).congr
      (.of_forall fun x => ?_)
    simp only [ContinuousLinearMap.mul_apply']
    ring

include hf hfs in
/-- Powers of a coordinate of the frequency times the Fourier transform are bounded. -/
theorem exists_bound_inner_pow_mul_fourier (v : EuclideanSpace ℝ ι) (j : ℕ) :
    ∃ C, ∀ w, |⟪v, w⟫| ^ j * ‖𝓕 (fun x => (f x : ℂ)) w‖ ≤ C := by
  refine ⟨(∫ x, ‖(pureDeriv f v j x : ℂ)‖) / (2 * π) ^ j, fun w => ?_⟩
  have key : ∀ i, 𝓕 (fun x => (pureDeriv f v i x : ℂ)) w =
      (((2 * π * ⟪v, w⟫ : ℝ) : ℂ) * Complex.I) ^ i * 𝓕 (fun x => (f x : ℂ)) w := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [fourier_pureDeriv_succ hf hfs, ih, pow_succ]; ring
  rw [le_div_iff₀ (by positivity)]
  have hle : ‖𝓕 (fun x => (pureDeriv f v j x : ℂ)) w‖ ≤ ∫ x, ‖(pureDeriv f v j x : ℂ)‖ := by
    rw [Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae ?_))
    exact .of_forall fun x => Circle.norm_smul _ _
  refine le_trans (le_of_eq ?_) hle
  rw [key, norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos, mul_pow]
  ring

include hf hfs in
/-- The Fourier transform decreases faster than every power. -/
theorem exists_bound_norm_pow_mul_fourier (m : ℕ) :
    ∃ C, ∀ w, (1 + ‖w‖) ^ m * ‖𝓕 (fun x => (f x : ℂ)) w‖ ≤ C := by
  classical
  set b := EuclideanSpace.basisFun ι ℝ with hb
  choose C hC using fun i => exists_bound_inner_pow_mul_fourier hf hfs (b i) m
  obtain ⟨C₀, hC₀⟩ := exists_bound_inner_pow_mul_fourier hf hfs 0 0
  refine ⟨(2 * (Fintype.card ι : ℝ) + 2) ^ m * (C₀ + ∑ i, |C i|), fun w => ?_⟩
  set F := ‖𝓕 (fun x => (f x : ℂ)) w‖ with hF
  have hF0 : 0 ≤ F := norm_nonneg _
  have h0 : F ≤ C₀ := by simpa using hC₀ w
  have hnorm : ‖w‖ ≤ ∑ i, |⟪b i, w⟫| := by
    conv_lhs => rw [← b.sum_repr' w]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]
  have hsum : 0 ≤ ∑ i, |C i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  by_cases hcase : ‖w‖ ≤ 1
  · calc (1 + ‖w‖) ^ m * F ≤ (2 * (Fintype.card ι : ℝ) + 2) ^ m * C₀ :=
          mul_le_mul (pow_le_pow_left₀ (by positivity)
            (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card ι)]) m) h0 hF0 (by positivity)
      _ ≤ _ := by
          gcongr
          linarith
  · push Not at hcase
    have hne : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hnorm
      linarith
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |⟪b i, w⟫|)
      Finset.univ_nonempty
    have hwi : ‖w‖ ≤ (Fintype.card ι : ℝ) * |⟪b i, w⟫| := by
      refine hnorm.trans ?_
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ =>
        hi k (Finset.mem_univ k)
    calc (1 + ‖w‖) ^ m * F ≤ ((2 * (Fintype.card ι : ℝ) + 2) * |⟪b i, w⟫|) ^ m * F :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
            (by nlinarith [abs_nonneg ⟪b i, w⟫]) m) hF0
      _ = (2 * (Fintype.card ι : ℝ) + 2) ^ m * (|⟪b i, w⟫| ^ m * F) := by rw [mul_pow]; ring
      _ ≤ (2 * (Fintype.card ι : ℝ) + 2) ^ m * C i :=
          mul_le_mul_of_nonneg_left (hC i w) (by positivity)
      _ ≤ _ := by
          gcongr
          have h1 : |C i| ≤ ∑ k, |C k| :=
            Finset.single_le_sum (fun k _ => abs_nonneg (C k)) (Finset.mem_univ i)
          linarith [le_abs_self (C i)]

include hf hfs in
/-- **Boman's theorem for compactly supported functions.** -/
theorem contDiff_of_curves : ContDiff ℝ ∞ f := by
  set F := fun x => (f x : ℂ) with hF
  have hFc : Continuous F := Complex.continuous_ofReal.comp (continuous_of_curves hf)
  have hFi : Integrable F := by simpa using integrable_pureDeriv hf hfs 0 0
  have hmom : ∀ n : ℕ, Integrable fun w => ‖w‖ ^ n * ‖𝓕 F w‖ := fun n => by
    set d := Module.finrank ℝ (EuclideanSpace ℝ ι) with hd
    obtain ⟨C, hC⟩ := exists_bound_norm_pow_mul_fourier hf hfs (n + (d + 1))
    have hint : Integrable fun w : EuclideanSpace ℝ ι =>
        C * (1 + ‖w‖) ^ (-((d + 1 : ℕ) : ℝ)) :=
      (integrable_one_add_norm (by push_cast; linarith)).const_mul C
    refine hint.mono' ((continuous_norm.pow n).mul (VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar continuous_inner hFi).norm).aestronglyMeasurable
      (.of_forall fun w => ?_)
    have hpos : 0 < 1 + ‖w‖ := by positivity
    rw [norm_mul, norm_pow, norm_norm, norm_norm, Real.rpow_neg hpos.le, Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos _)]
    calc ‖w‖ ^ n * ‖𝓕 F w‖ * (1 + ‖w‖) ^ (d + 1)
        ≤ (1 + ‖w‖) ^ n * ‖𝓕 F w‖ * (1 + ‖w‖) ^ (d + 1) := by gcongr; linarith
      _ = (1 + ‖w‖) ^ (n + (d + 1)) * ‖𝓕 F w‖ := by rw [pow_add]; ring
      _ ≤ C := hC w
  have hFhat : Integrable (𝓕 F) := by
    refine (hmom 0).congr' (VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar continuous_inner hFi).aestronglyMeasurable
      (.of_forall fun w => ?_)
    simp
  have hinv : ∀ x, F x = 𝓕 (𝓕 F) (-x) := fun x => by
    rw [← Real.fourierInv_eq_fourier_neg]
    exact (congrFun (hFc.fourierInv_fourier_eq hFi hFhat) x).symm
  have hsm : ContDiff ℝ ∞ F := by
    rw [funext hinv]
    exact (Real.contDiff_fourier (N := ⊤) fun n _ => hmom n).comp contDiff_neg
  exact Complex.reCLM.contDiff.comp hsm

omit hf hfs in
/-- **Boman's theorem on an open set.** -/
theorem contDiffOn_of_curves {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    (h : ∀ c : ℝ → EuclideanSpace ℝ ι, ContDiff ℝ ∞ c → (∀ t, c t ∈ U) →
      ContDiff ℝ ∞ (f ∘ c)) :
    ContDiffOn ℝ ∞ f U := by
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hU x hx
  set χ : ContDiffBump x := ⟨R / 3, R / 2, by positivity, by linarith⟩ with hχ
  have hsub : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show R / 2 < R by linarith)).trans hball
  have hcurves : ∀ c : ℝ → EuclideanSpace ℝ ι, ContDiff ℝ ∞ c →
      ContDiff ℝ ∞ ((fun y => χ y * f y) ∘ c) := by
    intro c hc
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases hct : c t ∈ U
    · obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 (hU.preimage hc.continuous) t hct
      set ψ : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩ with hψ
      set τ : ℝ → ℝ := fun s => t + (s - t) * ψ (s - t) with hτ
      have hτd : ContDiff ℝ ∞ τ := contDiff_const.add
        ((contDiff_id.sub contDiff_const).mul (ψ.contDiff.comp (contDiff_id.sub contDiff_const)))
      have hτU : ∀ s, c (τ s) ∈ U := fun s => by
        refine hδU ?_
        rw [Metric.mem_ball, Real.dist_eq, hτ, add_sub_cancel_left, abs_mul,
          abs_of_nonneg ψ.nonneg]
        rcases le_or_gt (δ / 2) |s - t| with h2 | h2
        · rw [ψ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero]), mul_zero]
          exact hδ
        · calc |s - t| * ψ (s - t) ≤ |s - t| * 1 := by gcongr; exact ψ.le_one
            _ < δ := by linarith
      have hev : (fun y => χ y * f y) ∘ c =ᶠ[𝓝 t]
          fun s => χ (c s) * (f ∘ c ∘ τ) s := by
        filter_upwards [Metric.ball_mem_nhds t (by positivity : 0 < δ / 4)] with s hs
        have hτs : τ s = s := by
          simp only [hτ]
          rw [ψ.one_of_mem_closedBall, mul_one, add_sub_cancel]
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
          rw [Metric.mem_ball, Real.dist_eq] at hs
          exact hs.le
        simp [hτs]
      exact ((χ.contDiff.comp hc).mul (h _ (hc.comp hτd) hτU)).contDiffAt.congr_of_eventuallyEq hev
    · have hev : (fun y => χ y * f y) ∘ c =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport _).isOpen_compl.mem_nhds fun h' => hct (hsub h'))] with s hs
        simp [image_eq_zero_of_notMem_tsupport (f := (χ : EuclideanSpace ℝ ι → ℝ)) hs]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine (contDiff_of_curves hcurves χ.hasCompactSupport.mul_right).contDiffAt
    |>.congr_of_eventuallyEq ?_
  filter_upwards [χ.eventuallyEq_one] with y hy
  simp [hy]

end LowDimensionalTopology.Boman

end
