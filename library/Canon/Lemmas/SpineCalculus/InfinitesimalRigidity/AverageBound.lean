/-
Uniform bounds for averages over affine moves.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Bochner
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Bounds for averages

The value and the codifferential of an average at the points of a compact set are bounded by the
integral of the norm of the field over a larger compact set.  For weights near the identity the
average is a contraction in square mean, with a constant independent of the weight, and it is
near a given continuous field.

## Main results

* `SpineCalculus.InfinitesimalRigidity.exists_averaged_bounds`
* `SpineCalculus.InfinitesimalRigidity.setIntegral_norm_sq_averagedField_le`
* `SpineCalculus.InfinitesimalRigidity.exists_weight_approximating`
-/

noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped ContDiff

namespace SpineCalculus.InfinitesimalRigidity

/-- The affine moves near the identity. -/
def moveBall : Set (ℂ × ℝ) :=
  Metric.closedBall (0, 1) (1 / 2)

/-- A move near the identity dilates by at least one half. -/
theorem half_le_of_mem_moveBall {b : ℂ × ℝ} (hb : b ∈ moveBall) : 1 / 2 ≤ b.2 := by
  have h : dist b.2 1 ≤ 1 / 2 := (le_max_right _ _).trans hb
  rw [Real.dist_eq, abs_le] at h
  linarith

/-- A move near the identity has positive dilation. -/
theorem moveBall_pos {b : ℂ × ℝ} (hb : b ∈ moveBall) : 0 < b.2 := by
  linarith [half_le_of_mem_moveBall hb]

/-- The images of a set under the moves near the identity. -/
def enlarge (K : Set (ℂ × ℝ)) : Set (ℂ × ℝ) :=
  (fun u : (ℂ × ℝ) × (ℂ × ℝ) => affineMove u.1 u.2) '' (moveBall ×ˢ K)

/-- The images of a compact set under the moves near the identity form a compact set. -/
theorem isCompact_enlarge {K : Set (ℂ × ℝ)} (hK : IsCompact K) : IsCompact (enlarge K) :=
  ((isCompact_closedBall _ _).prod hK).image continuous_affineMove

/-- The moves near the identity keep a set of the half-space inside it. -/
theorem enlarge_subset {K : Set (ℂ × ℝ)} (hKU : K ⊆ {y | 0 < y.2}) :
    enlarge K ⊆ {y | 0 < y.2} := by
  rintro _ ⟨u, hu, rfl⟩
  exact affineMove_pos (moveBall_pos hu.1) (hKU hu.2)

variable {ρ : ℂ × ℝ → ℝ} {a : ℂ × ℝ → Fin 3 → Fin 3 → ℂ}

/-- The differential of the test map, in the frame. -/
theorem frameField_smul_frameAdInv {s : ℂ × ℝ → ℝ} {x : ℂ × ℝ} (hx : 0 < x.2)
    (hs : DifferentiableAt ℝ s x) (w : Fin 3 → ℂ)
    (hd : DifferentiableAt ℝ (fun x => s x • frameAdInv x w) x) (i : Fin 3) :
    frameField (fun x => s x • frameAdInv x w) x i =
      (x.2 * fderiv ℝ s x (tangentBasis i)) • w + bracket (frameGen i) (s x • w) := by
  have h1 := hasDerivAt_frameAd_comp hx hd i
  have hev : (fun r : ℝ => frameAd (x + r • tangentBasis i)
      (s (x + r • tangentBasis i) • frameAdInv (x + r • tangentBasis i) w)) =ᶠ[𝓝 0]
      fun r => s (x + r • tangentBasis i) • w := by
    have hc : Continuous fun r : ℝ => (x + r • tangentBasis i).2 := by fun_prop
    filter_upwards [(hc.tendsto' 0 x.2 (by simp)).eventually (lt_mem_nhds hx)] with r hr
    rw [frameAd_smul, frameAd_frameAdInv hr.ne']
  have h2 : HasDerivAt (fun r : ℝ => s (x + r • tangentBasis i) • w)
      (fderiv ℝ s x (tangentBasis i) • w) 0 :=
    (hs.hasFDerivAt.hasLineDerivAt (tangentBasis i) : HasDerivAt
      (fun r : ℝ => s (x + r • tangentBasis i)) (fderiv ℝ s x (tangentBasis i)) 0).smul_const w
  have := congrArg (fun v => x.2 • v) (h1.unique (h2.congr_of_eventuallyEq hev))
  simp only [smul_inv_smul₀ hx.ne', smul_smul] at this
  rw [eq_add_of_sub_eq this, frameAd_smul, frameAd_frameAdInv hx.ne']

/-- The coefficient of the test map. -/
def averageTestCoeff (ρ : ℂ × ℝ → ℝ) (u : (ℂ × ℝ) × (ℂ × ℝ)) : ℝ :=
  u.1.2⁻¹ * u.2.2 ^ 3 * ρ (affineMoveInv u.1 u.2)

/-- The coefficient of the test map is of class one on positive heights. -/
theorem contDiffOn_averageTestCoeff (hρ : IsWeight ρ) :
    ContDiffOn ℝ 1 (averageTestCoeff ρ) {u | 0 < u.1.2} := by
  have hne : ∀ u ∈ {u : (ℂ × ℝ) × (ℂ × ℝ) | 0 < u.1.2}, u.1.2 ≠ 0 := fun u hu => ne_of_gt hu
  have hi : ContDiffOn ℝ 1 (fun u : (ℂ × ℝ) × (ℂ × ℝ) => affineMoveInv u.1 u.2)
      {u | 0 < u.1.2} := by
    unfold affineMoveInv
    fun_prop (disch := exact hne)
  exact (((ContDiffOn.inv (by fun_prop) hne).mul (by fun_prop)).mul
    ((hρ.contDiff.of_le one_le_two).comp_contDiffOn hi))

/-- The test maps of a compact set of points have bounded differentials. -/
theorem exists_bound_frameField_averageTest (hρ : IsWeight ρ) {K K' : Set (ℂ × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ {y | 0 < y.2}) (hK' : IsCompact K')
    (hK'U : K' ⊆ {y | 0 < y.2}) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ K, ∀ x ∈ K', ∀ w i, ‖frameField (averageTest ρ y w) x i‖ ≤ C * ‖w‖ := by
  have hW : IsOpen {u : (ℂ × ℝ) × (ℂ × ℝ) | 0 < u.1.2} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_fst)
  have hKK : IsCompact (K ×ˢ K') := hK.prod hK'
  have hsub : K ×ˢ K' ⊆ {u | 0 < u.1.2} := fun u hu => hKU hu.1
  have hs := contDiffOn_averageTestCoeff hρ
  obtain ⟨C₁, hC₁⟩ := hKK.exists_bound_of_continuousOn (hs.continuousOn.mono hsub)
  obtain ⟨C₂, hC₂⟩ := hKK.exists_bound_of_continuousOn (f := fun u : (ℂ × ℝ) × (ℂ × ℝ) =>
    u.2.2 • (fderiv ℝ (averageTestCoeff ρ) u).comp (ContinuousLinearMap.inr ℝ (ℂ × ℝ) (ℂ × ℝ)))
    ((continuous_snd.comp continuous_snd).continuousOn.smul
      (((hs.continuousOn_fderiv_of_isOpen hW le_rfl).mono hsub).clm_comp continuousOn_const))
  refine ⟨|C₂| * 1 + 8 * |C₁|, by positivity, fun y hy x hx w i => ?_⟩
  have hy0 : 0 < y.2 := hKU hy
  have hd := ((hs.contDiffAt (hW.mem_nhds (show (y, x) ∈ _ from hy0))).differentiableAt
    one_ne_zero).hasFDerivAt.comp x (hasFDerivAt_prodMk_right y x)
  have heq : averageTest ρ y w = fun x => averageTestCoeff ρ (y, x) • frameAdInv x w := rfl
  have hd' : HasFDerivAt (fun x => averageTestCoeff ρ (y, x)) _ x := hd
  rw [heq, frameField_smul_frameAdInv (hK'U hx) hd'.differentiableAt w
    (heq ▸ (contDiff_averageTest hρ hy0 w).differentiable two_ne_zero).differentiableAt]
  have hti : ‖tangentBasis i‖ ≤ 1 := by
    fin_cases i <;> simp [tangentBasis, Prod.norm_def]
  have h1 : ‖(x.2 * fderiv ℝ (fun x => averageTestCoeff ρ (y, x)) x (tangentBasis i)) • w‖ ≤
      |C₂| * 1 * ‖w‖ := by
    rw [norm_smul, hd'.fderiv]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact ((ContinuousLinearMap.le_opNorm (x.2 • (fderiv ℝ (averageTestCoeff ρ) (y, x)).comp
      (ContinuousLinearMap.inr ℝ (ℂ × ℝ) (ℂ × ℝ))) (tangentBasis i))).trans
      (mul_le_mul ((hC₂ (y, x) ⟨hy, hx⟩).trans (le_abs_self _)) hti (norm_nonneg _)
        (abs_nonneg _))
  have h2 : ‖bracket (frameGen i) (averageTestCoeff ρ (y, x) • w)‖ ≤ 8 * |C₁| * ‖w‖ := by
    have hv : ‖averageTestCoeff ρ (y, x) • w‖ ≤ |C₁| * ‖w‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hC₁ (y, x) ⟨hy, hx⟩).trans (le_abs_self _))
        (norm_nonneg _)
    refine le_trans (b := 8 * ‖averageTestCoeff ρ (y, x) • w‖) ?_ (by linarith)
    generalize averageTestCoeff ρ (y, x) • w = v
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
    have := norm_le_pi_norm v 0
    have := norm_le_pi_norm v 1
    have := norm_le_pi_norm v 2
    have := norm_nonneg v
    fin_cases i <;> fin_cases l <;> simp [bracket, frameGen] <;>
      linarith [norm_nonneg (v 0), norm_nonneg (v 1), norm_nonneg (v 2)]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- A frame pairing is bounded by the norms. -/
theorem exists_abs_frobInner_le : ∃ C, 0 ≤ C ∧ ∀ v w, |frobInner v w| ≤ C * ‖v‖ * ‖w‖ :=
  exists_bilin_bound frobInnerL

/-- At the points of a compact set the average and its codifferential are bounded by the integral
of the norm of the field over a larger compact set. -/
theorem exists_averaged_bounds (hρ : IsWeight ρ) (hsupp : tsupport ρ ⊆ moveBall)
    {K : Set (ℂ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ {y | 0 < y.2}) :
    ∃ C, 0 ≤ C ∧ ∀ a : ℂ × ℝ → Fin 3 → Fin 3 → ℂ, ContDiffOn ℝ 1 a {y | 0 < y.2} → ∀ y ∈ K,
      ‖averagedField ρ a y‖ ≤ C * ∫ x in enlarge K, ‖a x‖ ∧
      ∀ w, |frobInner (codiff (averagedField ρ a y) (scaledDeriv (averagedField ρ a) y)) w| ≤
        C * ‖w‖ * ∫ x in enlarge K, ‖a x‖ := by
  have hU : IsOpen {y : ℂ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  have hK' := isCompact_enlarge hK
  have hK'U := enlarge_subset hKU
  obtain ⟨D, hD0, hD⟩ := exists_bound_frameField_averageTest hρ hK hKU hK' hK'U
  obtain ⟨Q, hQ0, hQ⟩ := exists_abs_frobInner_le
  obtain ⟨R, hR⟩ := hρ.hasCompactSupport.exists_bound_of_continuous hρ.contDiff.continuous
  obtain ⟨T, hT⟩ := hK'.exists_bound_of_continuousOn (f := fun x : ℂ × ℝ => 1 / x.2 ^ 3)
    (continuousOn_const.div (by fun_prop) fun x hx =>
      pow_ne_zero 3 (ne_of_gt (show (0 : ℝ) < x.2 from hK'U hx)))
  obtain ⟨S, hS⟩ := hK.exists_bound_of_continuousOn (f := fun y : ℂ × ℝ => y.2⁻¹)
    (continuousOn_snd.inv₀ fun y hy => ne_of_gt (show (0 : ℝ) < y.2 from hKU hy))
  refine ⟨|S| * |R| + |T| * (3 * Q * D), by positivity, fun a ha y hy => ?_⟩
  have hy0 : 0 < y.2 := hKU hy
  have hin : averageTestSupport ρ y ⊆ enlarge K := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨(b, y), ⟨hsupp hb, hy⟩, rfl⟩
  have hai : IntegrableOn (fun x => ‖a x‖) (enlarge K) :=
    (ha.continuousOn.mono hK'U).norm.integrableOn_compact hK'
  have hI : 0 ≤ ∫ x in enlarge K, ‖a x‖ := integral_nonneg fun x => norm_nonneg _
  constructor
  · set h : ℂ × ℝ → ℝ := fun x => ρ (affineMoveInv y x) * ‖a x‖
    have hs : ∀ x ∉ averageTestSupport ρ y, h x = 0 := fun x hx => by
      simp only [h]
      rw [image_eq_zero_of_notMem_tsupport fun hm => hx ⟨_, hm, affineMove_affineMoveInv hy0 x⟩,
        zero_mul]
    have hh := contDiff_of_eq_zero (n := 0) (isCompact_averageTestSupport hρ y)
      (averageTestSupport_subset hρ hy0) (contDiffOn_zero.2 ((hρ.contDiff.continuous.comp
        (by unfold affineMoveInv; fun_prop)).continuousOn.mul ha.continuousOn.norm)) hs
    calc ‖averagedField ρ a y‖ ≤ ∫ b, ‖ρ b • a (affineMove b y)‖ := norm_integral_le_integral_norm _
      _ = ∫ b : ℂ × ℝ, h (b.1 + b.2 • y.1, b.2 * y.2) := by
          refine integral_congr_ae (Eventually.of_forall fun b => ?_)
          show _ = h (affineMove b y)
          simp [h, affineMoveInv_affineMove hy0, norm_smul, abs_of_nonneg (hρ.nonneg b)]
      _ = y.2⁻¹ * ∫ x, h x := integral_comp_affineMove (contDiff_zero.1 hh.1) hh.2 hy0
      _ = y.2⁻¹ * ∫ x in enlarge K, h x := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
            hs x fun hm => hx (hin hm)]
      _ ≤ |S| * ∫ x in enlarge K, |R| * ‖a x‖ := by
          refine mul_le_mul ((le_abs_self _).trans ((hS y hy).trans (le_abs_self _)))
            (setIntegral_mono_on ((contDiff_zero.1 hh.1).integrable_of_hasCompactSupport
              hh.2).integrableOn (hai.const_mul _) hK'.measurableSet fun x _ => ?_)
            (integral_nonneg fun x => mul_nonneg (hρ.nonneg _) (norm_nonneg _)) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hR _).trans (le_abs_self _)))
            (norm_nonneg _)
      _ = |S| * |R| * ∫ x in enlarge K, ‖a x‖ := by rw [integral_const_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hI
  · intro w
    rw [frobInner_codiff_averagedField hρ ha hy0]
    have hzero : ∀ x ∉ enlarge K,
        (∑ i, frobInner (a x i) (frameField (averageTest ρ y w) x i)) / x.2 ^ 3 = 0 := by
      intro x hx
      have : fderiv ℝ (averageTest ρ y w) x = 0 := fderiv_eq_zero_of_notMem
        (isCompact_averageTestSupport hρ y).isClosed (fun _ => averageTest_eq_zero hy0)
        fun hm => hx (hin hm)
      simp [frameField, frameTriple, frameForm, this, frameAd, frobInner]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hzero x fun hm => hx (hK'U hm),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := enlarge K) hzero,
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      (hai.const_mul (|T| * (3 * Q * D) * ‖w‖)) ?_).trans ?_
    · refine (ae_restrict_iff' hK'.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
      have hsum : |∑ i, frobInner (a x i) (frameField (averageTest ρ y w) x i)| ≤
          3 * Q * D * ‖w‖ * ‖a x‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
          (hQ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_pi_norm (a x) i) hQ0)
            (hD y hy x hx w i) (norm_nonneg _) (by positivity))).trans_eq ?_)
        simp
        ring
      rw [div_eq_mul_one_div, norm_mul, Real.norm_eq_abs]
      calc _ ≤ 3 * Q * D * ‖w‖ * ‖a x‖ * |T| :=
            mul_le_mul hsum ((hT x hx).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_right ?_ hI
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)

/-- For a probability weight the square of a mean is at most the mean of the squares. -/
theorem IsWeight.sq_integral_mul_le (hρ : IsWeight ρ) {g : ℂ × ℝ → ℝ}
    (h1 : Integrable fun b => ρ b * g b) (h2 : Integrable fun b => ρ b * g b ^ 2) :
    (∫ b, ρ b * g b) ^ 2 ≤ ∫ b, ρ b * g b ^ 2 := by
  set m := ∫ b, ρ b * g b
  have h0 : 0 ≤ ∫ b, ρ b * (g b - m) ^ 2 :=
    integral_nonneg fun b => mul_nonneg (hρ.nonneg b) (sq_nonneg _)
  have hρi : Integrable ρ := hρ.contDiff.continuous.integrable_of_hasCompactSupport
    hρ.hasCompactSupport
  have e : (fun b => ρ b * (g b - m) ^ 2) =
      fun b => ρ b * g b ^ 2 - 2 * m * (ρ b * g b) + m ^ 2 * ρ b := by
    funext b; ring
  have h12 : Integrable fun b => ρ b * g b ^ 2 - 2 * m * (ρ b * g b) :=
    h2.sub (h1.const_mul (2 * m))
  rw [e, integral_add h12 (hρi.const_mul _), integral_sub h2 (h1.const_mul _),
    integral_const_mul, integral_const_mul, hρ.integral_eq_one] at h0
  change 0 ≤ (∫ b, ρ b * g b ^ 2) - 2 * m * m + m ^ 2 * 1 at h0
  linarith

/-- Averaging is bounded in square mean, uniformly in the weight. -/
theorem setIntegral_norm_sq_averagedField_le (hρ : IsWeight ρ) (hsupp : tsupport ρ ⊆ moveBall)
    {K : Set (ℂ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ {y | 0 < y.2})
    (ha : ContDiffOn ℝ 1 a {y | 0 < y.2}) :
    ∫ y in K, ‖averagedField ρ a y‖ ^ 2 ≤ 8 * ∫ x in enlarge K, ‖a x‖ ^ 2 := by
  have hK' := isCompact_enlarge hK
  have hK'U := enlarge_subset hKU
  set H : (ℂ × ℝ) → (ℂ × ℝ) → ℝ := fun y b => ρ b * ‖a (affineMove b y)‖ ^ 2 with hH
  have hcont : ∀ n : ℕ, ContinuousOn (fun u : (ℂ × ℝ) × (ℂ × ℝ) =>
      ρ u.2 * ‖a (affineMove u.2 u.1)‖ ^ n) (K ×ˢ moveBall) := fun n =>
    (hρ.contDiff.continuous.comp continuous_snd).continuousOn.mul
      (((ha.continuousOn.mono hK'U).comp (continuous_affineMove.comp continuous_swap).continuousOn
        fun u hu => (⟨(u.2, u.1), ⟨hu.2, hu.1⟩, rfl⟩ : affineMove u.2 u.1 ∈ enlarge K)).norm.pow n)
  have hz : ∀ n : ℕ, ∀ y b, b ∉ moveBall → ρ b * ‖a (affineMove b y)‖ ^ n = 0 := fun n y b hb => by
    rw [image_eq_zero_of_notMem_tsupport fun hm => hb (hsupp hm), zero_mul]
  have hsec : ∀ n : ℕ, ∀ y ∈ K, Integrable fun b => ρ b * ‖a (affineMove b y)‖ ^ n :=
    fun n y hy => (((hcont n).comp (continuous_const.prodMk continuous_id).continuousOn
      fun b hb => (⟨hy, hb⟩ : (y, b) ∈ K ×ˢ moveBall)).integrableOn_compact
        (isCompact_closedBall _ _)).integrable_of_forall_notMem_eq_zero fun b hb => hz n y b hb
  have hpt : ∀ y ∈ K, ‖averagedField ρ a y‖ ^ 2 ≤ ∫ b, H y b := by
    intro y hy
    have e : ∫ b, ‖ρ b • a (affineMove b y)‖ = ∫ b, ρ b * ‖a (affineMove b y)‖ :=
      integral_congr_ae (Eventually.of_forall fun b => by
        simp [norm_smul, abs_of_nonneg (hρ.nonneg b)])
    refine (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_integral_le_integral_norm _).trans_eq e) 2).trans ?_
    exact hρ.sq_integral_mul_le (by simpa using hsec 1 y hy) (hsec 2 y hy)
  have hprod : Integrable (uncurry H) ((volume.restrict K).prod volume) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (ℂ × ℝ))), Measure.restrict_restrict
      hK.measurableSet, inter_univ, Measure.prod_restrict]
    exact ((hcont 2).integrableOn_compact (hK.prod (isCompact_closedBall _ _))
      ).of_forall_sdiff_eq_zero (hK.measurableSet.prod MeasurableSet.univ)
      fun u hu => hz 2 u.1 u.2 fun hb => hu.2 ⟨hu.1.1, hb⟩
  have hfin : Module.finrank ℝ (ℂ × ℝ) = 3 := by simp
  have := isAddHaarMeasure_volume
  have hmove : ∀ b, ∫ y in K, H y b ≤ ρ b * (8 * ∫ x in enlarge K, ‖a x‖ ^ 2) := by
    intro b
    by_cases hb : b ∈ moveBall
    swap
    · simp [hH, image_eq_zero_of_notMem_tsupport fun hm => hb (hsupp hm)]
    set G : ℂ × ℝ → ℝ := (enlarge K).indicator fun x => ‖a x‖ ^ 2
    have hG0 : ∀ x, 0 ≤ G x := fun x => indicator_nonneg (fun _ _ => sq_nonneg _) x
    have hGi : Integrable G := (integrable_indicator_iff hK'.measurableSet).2
      (((ha.continuousOn.mono hK'U).norm.pow 2).integrableOn_compact hK')
    have hb0 := moveBall_pos hb
    have hcomp : Integrable fun y => G (((b.1, 0) : ℂ × ℝ) + b.2 • y) :=
      (hGi.comp_add_left _).comp_smul hb0.ne'
    calc ∫ y in K, H y b = ∫ y in K, ρ b * G (((b.1, 0) : ℂ × ℝ) + b.2 • y) := by
          refine setIntegral_congr_fun hK.measurableSet fun y hy => ?_
          have e : ((b.1, 0) : ℂ × ℝ) + b.2 • y = affineMove b y := by
            simp [affineMove, Prod.ext_iff]
          simp only [H, G, e]
          have hm : affineMove b y ∈ enlarge K := ⟨(b, y), ⟨hb, hy⟩, rfl⟩
          rw [indicator_of_mem hm]
      _ = ρ b * ∫ y in K, G (((b.1, 0) : ℂ × ℝ) + b.2 • y) := integral_const_mul _ _
      _ ≤ ρ b * ∫ y, G (((b.1, 0) : ℂ × ℝ) + b.2 • y) := mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hcomp (Eventually.of_forall fun y => hG0 _)) (hρ.nonneg b)
      _ = ρ b * (|(b.2 ^ 3)⁻¹| * ∫ x in enlarge K, ‖a x‖ ^ 2) := by
          rw [Measure.integral_comp_smul volume (fun y => G (((b.1, 0) : ℂ × ℝ) + y)) b.2, hfin,
            integral_add_left_eq_self G, integral_indicator hK'.measurableSet, smul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
            (integral_nonneg fun x => sq_nonneg _)) (hρ.nonneg b)
          rw [abs_inv, abs_of_pos (pow_pos hb0 3), inv_le_comm₀ (pow_pos hb0 3) (by norm_num)]
          calc (8 : ℝ)⁻¹ = (1 / 2) ^ 3 := by norm_num
            _ ≤ b.2 ^ 3 := pow_le_pow_left₀ (by norm_num) (half_le_of_mem_moveBall hb) 3
  have hint : IntegrableOn (fun y => ∫ b, H y b) K := hprod.integral_prod_left
  calc ∫ y in K, ‖averagedField ρ a y‖ ^ 2 ≤ ∫ y in K, ∫ b, H y b :=
        setIntegral_mono_on (((hρ.contDiffOn_averagedField ha).continuousOn.mono hKU).norm.pow 2
          |>.integrableOn_compact hK) hint hK.measurableSet hpt
    _ = ∫ b, ∫ y in K, H y b := integral_integral_swap hprod
    _ ≤ ∫ b, ρ b * (8 * ∫ x in enlarge K, ‖a x‖ ^ 2) :=
        integral_mono hprod.integral_prod_right
          ((hρ.contDiff.continuous.integrable_of_hasCompactSupport
          hρ.hasCompactSupport).mul_const _) hmove
    _ = 8 * ∫ x in enlarge K, ‖a x‖ ^ 2 := by rw [integral_mul_const, hρ.integral_eq_one, one_mul]

/-- Weights near the identity move a given field little on a compact set. -/
theorem exists_weight_approximating {K : Set (ℂ × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ {y | 0 < y.2}) (ha : ContinuousOn a {y | 0 < y.2}) {η : ℝ} (hη : 0 < η) :
    ∃ ρ, IsWeight ρ ∧ tsupport ρ ⊆ moveBall ∧ ∀ y ∈ K, ‖averagedField ρ a y - a y‖ ≤ η := by
  have := isAddHaarMeasure_volume
  have hBK : IsCompact (moveBall ×ˢ K) := (isCompact_closedBall _ _).prod hK
  have hu : ContinuousOn (fun u : (ℂ × ℝ) × (ℂ × ℝ) => a (affineMove u.1 u.2)) (moveBall ×ˢ K) :=
    (ha.mono (enlarge_subset hKU)).comp continuous_affineMove.continuousOn
      fun u hu => ⟨u, hu, rfl⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
    (hBK.uniformContinuousOn_of_continuous hu) η hη
  let β : ContDiffBump ((0, 1) : ℂ × ℝ) :=
    ⟨min δ (1 / 2) / 4, min δ (1 / 2) / 2, by positivity, by
      have : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
      linarith⟩
  have hsupp : tsupport (β.normed volume) ⊆ moveBall := by
    rw [β.tsupport_normed_eq]
    exact Metric.closedBall_subset_closedBall
      ((half_le_self (le_min hδ.le (by norm_num))).trans (min_le_right _ _))
  have hρ : IsWeight (β.normed volume) :=
    ⟨β.contDiff_normed, β.hasCompactSupport_normed, hsupp.trans fun b hb => moveBall_pos hb,
      fun b => β.nonneg_normed b, β.integral_normed⟩
  refine ⟨_, hρ, hsupp, fun y hy => ?_⟩
  have hy0 : 0 < y.2 := hKU hy
  have hi := hρ.integrable_smul_comp ha hy0
  have hρi : Integrable (β.normed volume) := β.contDiff_normed (n := 0)
    |>.continuous.integrable_of_hasCompactSupport β.hasCompactSupport_normed
  have : averagedField (β.normed volume) a y - a y =
      ∫ b, β.normed volume b • (a (affineMove b y) - a y) := by
    simp only [smul_sub]
    rw [integral_sub hi (hρi.smul_const _), integral_smul_const, β.integral_normed, one_smul]
    rfl
  rw [this]
  refine (norm_integral_le_of_norm_le (hρi.mul_const η) (Eventually.of_forall fun b => ?_)).trans ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (β.nonneg_normed b)]
    by_cases hb : b ∈ tsupport (β.normed volume)
    · refine mul_le_mul_of_nonneg_left (le_of_lt ?_) (β.nonneg_normed b)
      have hd : dist b (0, 1) ≤ min δ (1 / 2) / 2 := by
        rw [β.tsupport_normed_eq] at hb
        exact hb
      have := hδ' (b, y) ⟨hsupp hb, hy⟩ ((0, 1), y) ⟨Metric.mem_closedBall_self (by norm_num), hy⟩
        (by
          rw [Prod.dist_eq, dist_self]
          refine max_lt (hd.trans_lt ?_) hδ
          have := min_le_left δ (1 / 2)
          linarith)
      rw [← dist_eq_norm]
      simpa [affineMove] using this
    · rw [image_eq_zero_of_notMem_tsupport hb]; simp
  · rw [integral_mul_const, β.integral_normed, one_mul]

end SpineCalculus.InfinitesimalRigidity

end
