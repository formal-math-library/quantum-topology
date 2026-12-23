/-
Second derivatives of weak solutions of quasilinear systems in the plane.
-/
import Canon.Lemmas.Analysis.InnerProductSpace.ConvexTail
import Canon.Lemmas.Riemannian.Surgery.Width.Regularity.DifferenceQuotient
import Canon.Lemmas.Riemannian.Surgery.Width.Regularity.Quotient
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The gain of one derivative

Near a point where its oscillation is small, a weak solution of a quasilinear system of growth
`2 + m` has a first derivative of finite fourth power and is the limit of smooth maps whose first
derivatives converge in the fourth power and whose second derivatives converge in the square.
The smooth maps are convex combinations of mollifications.

## Main results

* `Riemannian.Width.exists_smooth_approximation`
-/

open Complex MeasureTheory Filter Set Metric
open scoped ContDiff Topology ENNReal Convolution

noncomputable section

namespace Riemannian.Width

/-- Fatou's lemma with one bound: the limit is integrable and its integral is bounded. -/
theorem integrable_and_integral_le_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g : α → ℝ} {C : ℝ} (hf : ∀ k, Integrable (f k) μ) (hf0 : ∀ k x, 0 ≤ f k x)
    (hg0 : ∀ x, 0 ≤ g x) (hg : AEStronglyMeasurable g μ) (hb : ∀ k, ∫ x, f k x ∂μ ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 (g x))) :
    Integrable g μ ∧ ∫ x, g x ∂μ ≤ C := by
  have hC : 0 ≤ C := (integral_nonneg (hf0 0)).trans (hb 0)
  have h : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal C := by
    calc ∫⁻ x, ENNReal.ofReal (g x) ∂μ
        = ∫⁻ x, liminf (fun k => ENNReal.ofReal (f k x)) atTop ∂μ := lintegral_congr_ae <| by
          filter_upwards [hlim] with x hx
          exact ((ENNReal.tendsto_ofReal hx).liminf_eq).symm
      _ ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal (f k x) ∂μ) atTop :=
          lintegral_liminf_le' fun k => (hf k).aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal C := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hf k) (.of_forall (hf0 k))]
          exact ENNReal.ofReal_le_ofReal (hb k)
  refine ⟨⟨hg, (hasFiniteIntegral_iff_ofReal (.of_forall hg0)).2
    (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hg0) hg]
  exact ENNReal.toReal_le_of_le_ofReal hC h

/-- A mollification is bounded in the square on a set by the map on a neighbourhood. -/
theorem integral_sq_convolution_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (φ : ContDiffBump (0 : ℂ)) {a : ℂ → V}
    {T T' : Set ℂ} (hT : MeasurableSet T) (hT' : MeasurableSet T')
    (hsub : ∀ x ∈ T, ball x φ.rOut ⊆ T') (ha2 : MemLp a 2 (volume.restrict T')) :
    ∫ x in T, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] a) x‖ ^ 2 ≤
      ∫ x in T', ‖a x‖ ^ 2 := by
  set b := T'.indicator a
  have hb : MemLp b 2 volume := (memLp_indicator_iff_restrict hT').2 ha2
  have hcongr : ∀ x ∈ T, (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] a) x =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b) x := fun x hx => by
    simp only [convolution_def]
    refine integral_congr_ae (.of_forall fun t => ?_)
    by_cases ht : t ∈ ball (0 : ℂ) φ.rOut
    · have : x - t ∈ T' := hsub x hx (by simpa [dist_eq_norm] using ht)
      simp [b, this]
    · have : φ.normed volume t = 0 := by
        rw [← Function.notMem_support, φ.support_normed_eq]
        exact ht
      simp [this]
  have hle := FloerAnalysis.LP.eLpNorm_convolution_le_of_integral_eq_one (p := 2) (by norm_num)
    (by simp) hb.1 φ.continuous_normed φ.hasCompactSupport_normed φ.nonneg_normed
    φ.integral_normed
  have hcm : MemLp (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b) 2 volume :=
    ⟨(φ.hasCompactSupport_normed.contDiff_convolution_left _ (φ.contDiff_normed (n := 1))
      (hb.locallyIntegrable one_le_two)).continuous.aestronglyMeasurable,
      hle.trans_lt hb.2⟩
  have h2 : ∫ x, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b) x‖ ^ 2 ≤
      ∫ x, ‖b x‖ ^ 2 := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hcm,
      MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hb] at hle
    have := (Real.rpow_le_rpow_iff (integral_nonneg fun _ => by positivity)
      (integral_nonneg fun _ => by positivity) (by norm_num)).1
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle)
    simpa using this
  calc ∫ x in T, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] a) x‖ ^ 2
      = ∫ x in T, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b) x‖ ^ 2 :=
        setIntegral_congr_fun hT fun x hx => by rw [hcongr x hx]
    _ ≤ ∫ x, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b) x‖ ^ 2 :=
        setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm hcm.1).1 hcm)
          (.of_forall fun _ => sq_nonneg _)
    _ ≤ ∫ x, ‖b x‖ ^ 2 := h2
    _ = ∫ x in T', ‖a x‖ ^ 2 := by
        rw [← integral_indicator hT']
        exact integral_congr_ae (.of_forall fun x => by
          by_cases hx : x ∈ T' <;> simp [b, hx])

variable {E : Type*} [NormedAddCommGroup E]

/-- A linear map of the plane is bounded by its values on the two unit vectors. -/
theorem norm_le_add_norm_apply [NormedSpace ℝ E] (L : ℂ →L[ℝ] E) : ‖L‖ ≤ ‖L 1‖ + ‖L I‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have hz : z = z.re • (1 : ℂ) + z.im • I := by simp
  calc ‖L z‖ = ‖z.re • L 1 + z.im • L I‖ := by rw [← map_smul, ← map_smul, ← map_add, ← hz]
    _ ≤ |z.re| * ‖L 1‖ + |z.im| * ‖L I‖ := by
        simpa [norm_smul] using norm_add_le (z.re • L 1) (z.im • L I)
    _ ≤ ‖z‖ * ‖L 1‖ + ‖z‖ * ‖L I‖ := by gcongr <;> [exact abs_re_le_norm z; exact abs_im_le_norm z]
    _ = _ := by ring

variable [InnerProductSpace ℝ E]
  {S : Set ℂ} {K : Set E} {m c C : ℝ}
  {A : ℂ → E → (ℂ →L[ℝ] E) → (ℂ →L[ℝ] E) →L[ℝ] ℝ}
  {B : ℂ → E → (ℂ →L[ℝ] E) → E →L[ℝ] ℝ}
  {u : ℂ → E} {P : ℂ → ℂ →L[ℝ] E} {Lu : Set ℂ}

/-- The estimate of translations with the right side made explicit. -/
theorem exists_increment_bound [CompleteSpace E] {D : ℝ} (hm : 0 ≤ m) (hD : 0 ≤ D) (hu : IsApproximable (2 + m) u P Lu)
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hball : closedBall z₀ (4 * r) ⊆ S)
    (hbound : ∀ (η : ℂ → ℝ) (s : ℂ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ S →
      (∀ z ∈ tsupport η, z + s ∈ S) →
      (∫ z, η z ^ 2 * (1 + ‖P z‖ + ‖P (z + s)‖) ^ m * ‖P (z + s) - P z‖ ^ 2) +
        (∫ z, η z ^ 2 * (1 + ‖P z‖ + ‖P (z + s)‖) ^ (2 + m) * ‖u (z + s) - u z‖ ^ 2) ≤
      D * ((∫ z, (η z ^ 2 + ‖fderiv ℝ η z‖ ^ 2) * (1 + ‖P z‖ + ‖P (z + s)‖) ^ m *
            ‖u (z + s) - u z‖ ^ 2) +
        ‖s‖ ^ 2 * ∫ z, η z ^ 2 * (1 + ‖P z‖ + ‖P (z + s)‖) ^ (2 + m))) :
    ∃ C', ∀ s : ℂ, ‖s‖ ≤ r →
      IntegrableOn (fun z => ‖P (z + s) - P z‖ ^ 2) (ball z₀ (2 * r)) ∧
      IntegrableOn (fun z => (1 + ‖P z‖) ^ 2 * ‖u (z + s) - u z‖ ^ 2) (ball z₀ (2 * r)) ∧
      ∫ z in ball z₀ (2 * r), ‖P (z + s) - P z‖ ^ 2 ≤ C' * ‖s‖ ^ 2 ∧
      ∫ z in ball z₀ (2 * r), (1 + ‖P z‖) ^ 2 * ‖u (z + s) - u z‖ ^ 2 ≤ C' * ‖s‖ ^ 2 := by
  have hp : 0 < 2 + m := by linarith
  let η : ContDiffBump z₀ := ⟨2 * r, 3 * r, by linarith, by linarith⟩
  obtain ⟨e, he⟩ := (η.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (η.contDiff.continuous_fderiv (n := 1) one_ne_zero)
  set W := (closedBall z₀ (4 * r)).indicator fun z => (1 + ‖P z‖) ^ (2 + m)
  have hW : Integrable W := integrable_indicator_weight hu hm (isCompact_closedBall _ _)
  set Z₀ := (2 : ℝ) ^ (2 + m) * ((∫ z, W z) + ∫ z, W z)
  refine ⟨D * ((1 + e ^ 2) * (Z₀ + 2 ^ (2 + m) * ∫ z, ‖P z‖ ^ (2 + m)) + Z₀), fun s hs => ?_⟩
  set M := fun z => 1 + ‖P z‖ + ‖P (z + s)‖ with hMdef
  have hM1 : ∀ z, 1 ≤ M z := fun z => by
    simp only [hMdef]; linarith [norm_nonneg (P z), norm_nonneg (P (z + s))]
  have hMm : AEStronglyMeasurable M volume :=
    ((hu.measurable.norm.const_add 1).add (hu.translate s).measurable.norm :)
  have hMpow : ∀ q : ℝ, 0 ≤ q → AEStronglyMeasurable (fun z => M z ^ q) volume := fun q hq =>
    ((Real.continuous_rpow_const hq).comp_aestronglyMeasurable hMm :)
  have hshift : ∀ z ∈ closedBall z₀ (3 * r), z + s ∈ closedBall z₀ (4 * r) := fun z hz => by
    rw [mem_closedBall] at hz ⊢
    calc dist (z + s) z₀ ≤ dist (z + s) z + dist z z₀ := dist_triangle _ _ _
      _ ≤ r + 3 * r := add_le_add (by simpa [dist_eq_norm] using hs) hz
      _ = 4 * r := by ring
  have hB3 : closedBall z₀ (3 * r) ⊆ closedBall z₀ (4 * r) := closedBall_subset_closedBall (by linarith)
  have hMW : ∀ z ∈ closedBall z₀ (3 * r), M z ^ (2 + m) ≤ 2 ^ (2 + m) * (W z + W (z + s)) := by
    intro z hz
    simp only [W, indicator_of_mem (hB3 hz), indicator_of_mem (hshift z hz)]
    refine (Real.rpow_le_rpow (zero_le_one.trans (hM1 z)) ?_ hp.le).trans
      (add_rpow_le_two_rpow (by positivity) (by positivity) hp.le)
    simp only [hMdef]; linarith
  have hW0 : ∀ z, 0 ≤ W z := fun z => indicator_nonneg (fun _ _ => by positivity) z
  have hWs : Integrable fun z => W z + W (z + s) := hW.add (hW.comp_add_right s)
  have hMi : IntegrableOn (fun z => M z ^ (2 + m)) (closedBall z₀ (3 * r)) := by
    refine (hWs.const_mul (2 ^ (2 + m))).integrableOn.mono' (hMpow _ hp.le).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hM1 z)) _)]
    exact hMW z hz
  have hZ : ∫ z in closedBall z₀ (3 * r), M z ^ (2 + m) ≤ Z₀ := by
    refine (setIntegral_mono_on hMi (hWs.const_mul _).integrableOn measurableSet_closedBall
      hMW).trans ?_
    refine (setIntegral_le_integral (hWs.const_mul _) (.of_forall fun z => ?_)).trans (le_of_eq ?_)
    · have := hW0 z; have := hW0 (z + s); positivity
    · rw [integral_const_mul, integral_add hW (hW.comp_add_right s),
        integral_add_right_eq_self W s]
  have hη1 : ∀ z, (η z : ℝ) ^ 2 ≤ (closedBall z₀ (3 * r)).indicator (fun _ => (1 : ℝ)) z := fun z => by
    by_cases hz : z ∈ closedBall z₀ (3 * r)
    · rw [indicator_of_mem hz]
      nlinarith [η.nonneg (x := z), η.le_one (x := z)]
    · have h0 : η z = 0 := η.zero_of_le_dist (not_le.1 (by simpa using hz)).le
      simp [h0, hz]
  have hd0 : ∀ z, z ∉ closedBall z₀ (3 * r) → fderiv ℝ (η : ℂ → ℝ) z = 0 := fun z hz =>
    fderiv_of_notMem_tsupport ℝ (by rw [η.tsupport_eq]; exact hz)
  have hsupp : tsupport (η : ℂ → ℝ) = closedBall z₀ (3 * r) := η.tsupport_eq
  have hb := hbound η s η.contDiff η.hasCompactSupport (hsupp ▸ hB3.trans hball)
    (fun z hz => hball (hshift z (hsupp ▸ hz)))
  set d := fun z => u (z + s) - u z
  have hdm : Continuous d := (hu.continuous.comp (continuous_add_const s)).sub hu.continuous
  obtain ⟨ed, hed⟩ := hu.hasCompactSupport.exists_bound_of_continuous hu.continuous
  have hd : ∀ z, ‖d z‖ ≤ ed + ed := fun z => (norm_sub_le _ _).trans (add_le_add (hed _) (hed _))
  have hMle : ∀ z, M z ^ m ≤ M z ^ (2 + m) := fun z =>
    Real.rpow_le_rpow_of_exponent_le (hM1 z) (by linarith)
  have hM0 : ∀ z (q : ℝ), 0 ≤ M z ^ q := fun z q => Real.rpow_nonneg (zero_le_one.trans (hM1 z)) q
  have iR₀ : IntegrableOn (fun z => M z ^ m * ‖d z‖ ^ 2) (closedBall z₀ (3 * r)) := by
    refine (hMi.mul_const ((ed + ed) ^ 2)).mono'
      ((hMpow m hm).mul (hdm.norm.pow 2).aestronglyMeasurable).restrict (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hM0 z m) (sq_nonneg _))]
    gcongr
    exacts [hM1 z, by linarith, hd z]
  have hR : ∫ z, ((η z : ℝ) ^ 2 + ‖fderiv ℝ (η : ℂ → ℝ) z‖ ^ 2) * M z ^ m * ‖d z‖ ^ 2 ≤
      (1 + e ^ 2) * ∫ z in closedBall z₀ (3 * r), M z ^ m * ‖d z‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_closedBall]
    refine integral_mono_of_nonneg (.of_forall fun z => ?_)
      ((integrable_indicator_iff measurableSet_closedBall).2 (iR₀.const_mul _))
      (.of_forall fun z => ?_)
    · have := hM0 z m; positivity
    · by_cases hz : z ∈ closedBall z₀ (3 * r)
      · rw [indicator_of_mem hz]
        beta_reduce
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (mul_nonneg (hM0 z m) (sq_nonneg _))
        · simpa [hz] using hη1 z
        · exact pow_le_pow_left₀ (norm_nonneg _) (he z) 2
      · have h0 : η z = 0 := η.zero_of_le_dist (not_le.1 (by simpa using hz)).le
        simp [h0, hd0 z hz, hz]
  have hR' := hu.integral_weight_diff_le hm hM1 hMm hMi s
  have hZη : ∫ z, (η z : ℝ) ^ 2 * M z ^ (2 + m) ≤ ∫ z in closedBall z₀ (3 * r), M z ^ (2 + m) := by
    rw [← integral_indicator measurableSet_closedBall]
    refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (sq_nonneg _) (hM0 z _))
      ((integrable_indicator_iff measurableSet_closedBall).2 hMi) (.of_forall fun z => ?_)
    refine (mul_le_mul_of_nonneg_right (hη1 z) (hM0 z _)).trans (le_of_eq ?_)
    by_cases hz : z ∈ closedBall z₀ (3 * r) <;> simp [hz]
  have hB2 : ball z₀ (2 * r) ⊆ closedBall z₀ (3 * r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hone : ∀ z ∈ ball z₀ (2 * r), (η z : ℝ) ^ 2 = 1 := fun z hz => by
    rw [η.one_of_mem_closedBall (ball_subset_closedBall hz), one_pow]
  have iX : Integrable fun z => (η z : ℝ) ^ 2 * M z ^ m * ‖P (z + s) - P z‖ ^ 2 := by
    refine integrable_of_le_pair_weight hu hm (isCompact_closedBall z₀ (3 * r)) s
      (((η.continuous.pow 2).aestronglyMeasurable.mul (hMpow m hm)).mul
        (((hu.translate s).measurable.sub hu.measurable).norm.pow 2))
      (e := 1) (fun z hz => ?_) fun z hz => ?_
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hM0 z m)) (sq_nonneg _)),
        rpow_two_add (zero_lt_one.trans_le (hM1 z)), mul_assoc]
      refine mul_le_mul (by simpa [hz] using hη1 z) (mul_le_mul_of_nonneg_left ?_ (hM0 z m))
        (mul_nonneg (hM0 z m) (sq_nonneg _)) zero_le_one
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      simp only [hMdef]; linarith [norm_nonneg (P z)]
    · have h0 : η z = 0 := η.zero_of_le_dist (not_le.1 (by simpa using hz)).le
      simp [h0]
  have iY : Integrable fun z => (η z : ℝ) ^ 2 * M z ^ (2 + m) * ‖d z‖ ^ 2 := by
    refine integrable_of_le_pair_weight hu hm (isCompact_closedBall z₀ (3 * r)) s
      (((η.continuous.pow 2).aestronglyMeasurable.mul (hMpow _ hp.le)).mul
        (hdm.norm.pow 2).aestronglyMeasurable)
      (e := (ed + ed) ^ 2) (fun z hz => ?_) fun z hz => ?_
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hM0 z _)) (sq_nonneg _)),
        mul_comm _ (‖d z‖ ^ 2)]
      refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hd z) 2)
        (mul_le_of_le_one_left (hM0 z _) (by simpa [hz] using hη1 z))
        (mul_nonneg (sq_nonneg _) (hM0 z _)) (sq_nonneg _)
    · have h0 : η z = 0 := η.zero_of_le_dist (not_le.1 (by simpa using hz)).le
      simp [h0]
  set X := ∫ z, (η z : ℝ) ^ 2 * M z ^ m * ‖P (z + s) - P z‖ ^ 2
  set Y := ∫ z, (η z : ℝ) ^ 2 * M z ^ (2 + m) * ‖d z‖ ^ 2
  have hX0 : 0 ≤ X := integral_nonneg fun z => mul_nonneg (mul_nonneg (sq_nonneg _) (hM0 z m)) (sq_nonneg _)
  have hY0 : 0 ≤ Y := integral_nonneg fun z => mul_nonneg (mul_nonneg (sq_nonneg _) (hM0 z _)) (sq_nonneg _)
  have hXY : X + Y ≤ D * ((1 + e ^ 2) * (Z₀ + 2 ^ (2 + m) * ∫ z, ‖P z‖ ^ (2 + m)) + Z₀) *
      ‖s‖ ^ 2 := by
    refine hb.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hD
    rw [add_mul, mul_comm Z₀]
    refine add_le_add (hR.trans ?_) (mul_le_mul_of_nonneg_left (hZη.trans hZ) (sq_nonneg _))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hR'.trans ?_) (by positivity)
    rw [mul_comm]
    gcongr
  have hp1 : ∀ z ∈ ball z₀ (2 * r), ‖P (z + s) - P z‖ ^ 2 ≤
      (η z : ℝ) ^ 2 * M z ^ m * ‖P (z + s) - P z‖ ^ 2 := fun z hz => by
    rw [hone z hz, one_mul]
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow (hM1 z) hm)
  have hp2 : ∀ z ∈ ball z₀ (2 * r), (1 + ‖P z‖) ^ 2 * ‖d z‖ ^ 2 ≤
      (η z : ℝ) ^ 2 * M z ^ (2 + m) * ‖d z‖ ^ 2 := fun z hz => by
    rw [hone z hz, one_mul, rpow_two_add (zero_lt_one.trans_le (hM1 z))]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc (1 + ‖P z‖) ^ 2 ≤ M z ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          simp only [hMdef]; linarith [norm_nonneg (P (z + s))]
      _ ≤ M z ^ m * M z ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow (hM1 z) hm)
  have j1 : IntegrableOn (fun z => ‖P (z + s) - P z‖ ^ 2) (ball z₀ (2 * r)) := by
    refine iX.integrableOn.mono' (((hu.translate s).measurable.sub hu.measurable).norm.pow 2).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hp1 z hz
  have j2 : IntegrableOn (fun z => (1 + ‖P z‖) ^ 2 * ‖d z‖ ^ 2) (ball z₀ (2 * r)) := by
    refine iY.integrableOn.mono' (((hu.measurable.norm.const_add 1).pow 2).mul
      (hdm.norm.pow 2).aestronglyMeasurable).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    exact hp2 z hz
  refine ⟨j1, j2, ?_, ?_⟩
  · refine (setIntegral_mono_on j1 iX.integrableOn measurableSet_ball hp1).trans
      ((setIntegral_le_integral iX (.of_forall fun z => ?_)).trans (by linarith))
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hM0 z m)) (sq_nonneg _)
  · refine (setIntegral_mono_on j2 iY.integrableOn measurableSet_ball hp2).trans
      ((setIntegral_le_integral iY (.of_forall fun z => ?_)).trans (by linarith))
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hM0 z _)) (sq_nonneg _)

end Riemannian.Width
