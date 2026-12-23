import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Approximation of functions on the line by entire functions

Carleman's theorem with one derivative: a continuously differentiable complex function on the real
line is the restriction of an entire function up to an error that is smaller, together with its
derivative, than any given positive continuous function.
-/

noncomputable section

open Complex Set Filter Metric MeasureTheory
open scoped Topology Real

namespace Canon

/-- The Gaussian of width `1 / s`, normalised to integral one on the line. -/
def gaussKernel (s : ℝ) (w : ℂ) : ℂ := (s / √π : ℝ) * Complex.exp (-((s : ℂ) ^ 2 * w ^ 2))

/-- The average of `φ` over `[-a, a]` with a Gaussian weight, as a function of a complex number. -/
def gaussSmooth (s a : ℝ) (φ : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x in (-a)..a, gaussKernel s (z - x) * φ x

/-- The absolute value of the Gaussian kernel. -/
lemma norm_gaussKernel {s : ℝ} (hs : 0 ≤ s) (w : ℂ) :
    ‖gaussKernel s w‖ = s / √π * Real.exp (-(s ^ 2 * (w ^ 2).re)) := by
  rw [gaussKernel, norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  congr 2
  rw [Complex.neg_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

/-- The Gaussian kernel on the real line is real. -/
lemma gaussKernel_ofReal (s u : ℝ) :
    gaussKernel s (u : ℂ) = ((s / √π * Real.exp (-s ^ 2 * u ^ 2) : ℝ) : ℂ) := by
  rw [gaussKernel, Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  ring_nf

/-- The derivative of the Gaussian kernel. -/
lemma hasDerivAt_gaussKernel (s : ℝ) (w : ℂ) :
    HasDerivAt (gaussKernel s) (gaussKernel s w * (-(2 * (s : ℂ) ^ 2 * w))) w := by
  have h := ((((hasDerivAt_id w).fun_pow 2).const_mul ((s : ℂ) ^ 2)).fun_neg.cexp).const_mul
    ((s / √π : ℝ) : ℂ)
  refine h.congr_deriv ?_
  simp [gaussKernel]
  ring

/-- A smoothed function is entire. -/
lemma hasDerivAt_gaussSmooth (s a : ℝ) {φ : ℝ → ℂ} (hφ : Continuous φ) (z : ℂ) :
    HasDerivAt (gaussSmooth s a φ)
      (∫ x in (-a)..a, gaussKernel s (z - x) * (-(2 * (s : ℂ) ^ 2 * (z - x))) * φ x) z := by
  let F' : ℂ → ℝ → ℂ := fun w x => gaussKernel s (w - x) * (-(2 * (s : ℂ) ^ 2 * (w - x))) * φ x
  have hc : Continuous fun p : ℂ × ℝ => F' p.1 p.2 := by
    simp only [F', gaussKernel]; fun_prop
  have hc₀ : ∀ w : ℂ, Continuous fun x : ℝ => gaussKernel s (w - x) * φ x := fun w => by
    unfold gaussKernel; fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z 1).prod isCompact_uIcc).exists_bound_of_continuousOn
    (hc.continuousOn (s := closedBall z 1 ×ˢ uIcc (-a) a))
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F' := F')
    (bound := fun _ => C) (closedBall_mem_nhds z one_pos)
    (.of_forall fun w => (hc₀ w).aestronglyMeasurable) ((hc₀ z).intervalIntegrable _ _)
    ((hc.comp (Continuous.prodMk_right z)).aestronglyMeasurable)
    (.of_forall fun x hx w hw => hC (w, x) ⟨hw, uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const
    (.of_forall fun x _ w _ => by
      simpa [F'] using (((hasDerivAt_gaussKernel s (w - x)).comp w
        ((hasDerivAt_id w).sub_const (x : ℂ))).mul_const (φ x)))).2

/-- The smoothing of a continuous function is entire. -/
lemma differentiable_gaussSmooth (s a : ℝ) {φ : ℝ → ℂ} (hφ : Continuous φ) :
    Differentiable ℂ (gaussSmooth s a φ) := fun z =>
  (hasDerivAt_gaussSmooth s a hφ z).differentiableAt

/-- Differentiation commutes with smoothing. -/
lemma deriv_gaussSmooth (s : ℝ) {a : ℝ} {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (ha : φ a = 0)
    (ha' : φ (-a) = 0) (z : ℂ) :
    deriv (gaussSmooth s a φ) z = gaussSmooth s a (deriv φ) z := by
  rw [(hasDerivAt_gaussSmooth s a hφ.continuous z).deriv, gaussSmooth]
  have hd : ∀ x ∈ uIcc (-a) a, HasDerivAt (fun x : ℝ => gaussKernel s (z - x))
      (-(gaussKernel s (z - x) * (-(2 * (s : ℂ) ^ 2 * (z - x))))) x := fun x _ => by
    have := ((hasDerivAt_gaussKernel s (z - x)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).const_sub z)).comp_ofReal
    simpa using this
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hd
    (fun x _ => (hφ.differentiable one_ne_zero x).hasDerivAt)
    (Continuous.intervalIntegrable (by unfold gaussKernel; fun_prop) _ _)
    (hφ.continuous_deriv le_rfl |>.intervalIntegrable _ _)]
  simp [ha, ha']

/-- Smoothing converges uniformly on the line. -/
lemma eventually_gaussSmooth_ofReal {a : ℝ} {φ : ℝ → ℂ} (hφ : Continuous φ)
    (hsupp : ∀ x, a ≤ |x| → φ x = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in atTop, ∀ t : ℝ, ‖gaussSmooth s a φ t - φ t‖ < η := by
  have hcs : HasCompactSupport φ := HasCompactSupport.intro isCompact_Icc (K := Icc (-a) a)
    fun x hx => hsupp x (le_of_not_ge fun h => hx (abs_le.1 h))
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hφ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
    (hcs.uniformContinuous_of_continuous hφ) (η / 2) (half_pos hη)
  have hlim : Tendsto (fun s : ℝ => η / 2 + 2 * M * √2 * Real.exp (-(s ^ 2 * δ ^ 2 / 2))) atTop
      (𝓝 (η / 2 + 2 * M * √2 * 0)) := by
    refine tendsto_const_nhds.add (((Real.tendsto_exp_atBot).comp ?_).const_mul _)
    exact tendsto_neg_atTop_atBot.comp (((tendsto_pow_atTop two_ne_zero).atTop_mul_const
      (pow_pos hδ 2)).atTop_div_const two_pos)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hlim.eventually_lt_const (show η / 2 + 2 * M * √2 * 0 < η by linarith)] with s hs hsη t
  refine lt_of_le_of_lt ?_ hsη
  let k : ℝ → ℝ := fun u => s / √π * Real.exp (-s ^ 2 * u ^ 2)
  let K : ℝ → ℝ := fun u => s / √π * Real.exp (-(s ^ 2 / 2) * u ^ 2)
  have hk : Integrable k := (integrable_exp_neg_mul_sq (pow_pos hs 2)).const_mul _
  have hK : Integrable K := (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hk1 : ∫ u, k u = 1 := by
    rw [integral_const_mul, integral_gaussian, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hs.le]
    field_simp
  have hK1 : ∫ u, K u = √2 := by
    rw [integral_const_mul, integral_gaussian, show π / (s ^ 2 / 2) = π * 2 / s ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hs.le, Real.sqrt_mul Real.pi_pos.le]
    field_simp
  have h1 : gaussSmooth s a φ t = ∫ u : ℝ, (k u : ℂ) * φ (t - u) := by
    rw [gaussSmooth, intervalIntegral.integral_eq_integral_of_support_subset,
      ← integral_sub_left_eq_self _ volume t]
    · congr 1
      funext u
      rw [show ((t : ℂ) - ((t - u : ℝ) : ℂ)) = (u : ℂ) by push_cast; ring, gaussKernel_ofReal]
    · intro x hx
      by_contra hout
      refine hx ?_
      have : a ≤ |x| := by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hout
        rcases hout with h | h
        · linarith [neg_le_abs x]
        · linarith [le_abs_self x]
      simp [hsupp x this]
  have h2 : φ t = ∫ u : ℝ, (k u : ℂ) * φ t := by
    rw [integral_mul_const, integral_complex_ofReal, hk1, Complex.ofReal_one, one_mul]
  have hint : ∀ ψ : ℝ → ℂ, Continuous ψ → (∀ x, ‖ψ x‖ ≤ M) →
      Integrable fun u => (k u : ℂ) * ψ u := fun ψ hψ hb =>
    hk.ofReal.mul_bdd hψ.aestronglyMeasurable (.of_forall hb)
  conv_lhs => rw [h2, h1, ← integral_sub (hint (fun u => φ (t - u)) (by fun_prop) fun x => hM _)
    (hint (fun _ => φ t) continuous_const fun _ => hM _)]
  refine (norm_integral_le_of_norm_le ((hk.const_mul (η / 2)).add
    (hK.const_mul (2 * M * Real.exp (-(s ^ 2 * δ ^ 2 / 2))))) (.of_forall fun u => ?_)).trans_eq ?_
  · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ k u by positivity)]
    have hk0 : 0 ≤ k u := by positivity
    have hK0 : 0 ≤ K u := by positivity
    simp only [Pi.add_apply]
    rcases lt_or_ge |u| δ with hu' | hu'
    · have := hu (a := t - u) (b := t) (by simpa [Real.dist_eq] using hu')
      rw [dist_eq_norm] at this
      nlinarith [mul_nonneg (mul_nonneg hM0 (Real.exp_pos (-(s ^ 2 * δ ^ 2 / 2))).le) hK0]
    · have hle : k u ≤ Real.exp (-(s ^ 2 * δ ^ 2 / 2)) * K u := by
        simp only [k, K]
        rw [mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith [pow_le_pow_left₀ hδ.le hu' 2, sq_abs u, sq_nonneg s]
      have h2M : ‖φ (t - u) - φ t‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hM (t - u), hM t])
      calc k u * ‖φ (t - u) - φ t‖ ≤ k u * (2 * M) := mul_le_mul_of_nonneg_left h2M hk0
        _ ≤ (Real.exp (-(s ^ 2 * δ ^ 2 / 2)) * K u) * (2 * M) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ ≤ _ := by nlinarith
  · simp only [Pi.add_apply]
    rw [integral_add (hk.const_mul _) (hK.const_mul _)]
    rw [integral_const_mul (η / 2) k, integral_const_mul _ K, hk1, hK1]
    ring

/-- Smoothing tends to zero where the squares of the distances to the support have positive real
part. -/
lemma eventually_gaussSmooth_small {a : ℝ} {φ : ℝ → ℂ} (hφ : Continuous φ) {K : Set ℂ} {c : ℝ}
    (hc : 0 < c) (hK : ∀ z ∈ K, ∀ x, φ x ≠ 0 → c ≤ ((z - (x : ℂ)) ^ 2).re) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in atTop, ∀ z ∈ K, ‖gaussSmooth s a φ z‖ < η := by
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hφ.continuousOn (s := uIcc (-a) a))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a right_mem_uIcc)
  have hlim : Tendsto (fun s : ℝ => M * |a - -a| / √π * c⁻¹ * ((c * s) * Real.exp (-(c * s))))
      atTop (𝓝 (M * |a - -a| / √π * c⁻¹ * 0)) :=
    ((by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 :
      Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0)).comp
        (tendsto_id.const_mul_atTop hc)).const_mul _
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually_lt_const
    (show M * |a - -a| / √π * c⁻¹ * 0 < η by simpa)] with s hs hsη z hz
  refine lt_of_le_of_lt ((intervalIntegral.norm_integral_le_of_norm_le_const
    (C := s / √π * Real.exp (-(c * s)) * M) fun x hx => ?_).trans_eq ?_) hsη
  · by_cases h : φ x = 0
    · rw [h, mul_zero, norm_zero]
      positivity
    · rw [norm_mul, norm_gaussKernel (by linarith)]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
        (by positivity)) (hM x (uIoc_subset_uIcc hx)) (norm_nonneg _) (by positivity)
      have := hK z hz x h
      nlinarith [mul_le_mul hs this hc.le (by linarith : (0 : ℝ) ≤ s)]
  · field_simp

/-- A smooth cut-off that is one on `[-(m + 1), m + 1]` and zero outside `(-(m + 2), m + 2)`. -/
def carlemanPlateau (m : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (m + 2 - t) * Real.smoothTransition (m + 2 + t)

/-- A plateau takes values in the unit interval. -/
lemma carlemanPlateau_mem (m : ℕ) (t : ℝ) : carlemanPlateau m t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- A plateau is one on its middle interval. -/
lemma carlemanPlateau_eq_one {m : ℕ} {t : ℝ} (h : |t| ≤ m + 1) : carlemanPlateau m t = 1 := by
  rw [abs_le] at h
  rw [carlemanPlateau, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- A plateau vanishes far out. -/
lemma carlemanPlateau_eq_zero {m : ℕ} {t : ℝ} (h : (m : ℝ) + 2 ≤ |t|) :
    carlemanPlateau m t = 0 := by
  rcases le_abs.1 h with h' | h'
  · rw [carlemanPlateau, Real.smoothTransition.zero_of_nonpos (x := m + 2 - t) (by linarith),
      zero_mul]
  · rw [carlemanPlateau, Real.smoothTransition.zero_of_nonpos (x := m + 2 + t) (by linarith),
      mul_zero]

/-- The cut-off of stage `n`: one for `n - 1 ≤ |t| ≤ n + 1` and, for `n ≥ 3`, zero unless
`n - 2 < |t| < n + 2`. -/
def bandCutoff (n : ℕ) (t : ℝ) : ℝ :=
  if n < 3 then carlemanPlateau n t else carlemanPlateau n t * (1 - carlemanPlateau (n - 3) t)

/-- A band cut-off is continuously differentiable. -/
lemma contDiff_bandCutoff (n : ℕ) : ContDiff ℝ 1 (bandCutoff n) := by
  have hσ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hp : ∀ m, ContDiff ℝ 1 (carlemanPlateau m) := fun m => by unfold carlemanPlateau; fun_prop
  unfold bandCutoff
  split_ifs
  · exact hp n
  · exact (hp n).mul (contDiff_const.sub (hp _))

/-- A band cut-off takes values in the unit interval. -/
lemma bandCutoff_mem (n : ℕ) (t : ℝ) : bandCutoff n t ∈ Icc (0 : ℝ) 1 := by
  unfold bandCutoff
  split_ifs
  · exact carlemanPlateau_mem n t
  · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := And.intro (carlemanPlateau_mem n t) (carlemanPlateau_mem (n - 3) t)
    exact ⟨mul_nonneg h₁ (by linarith), mul_le_one₀ h₂ (by linarith) (by linarith)⟩

/-- A band cut-off is one on its band. -/
lemma bandCutoff_eq_one {n : ℕ} {t : ℝ} (h₁ : (n : ℝ) - 1 ≤ |t|) (h₂ : |t| ≤ n + 1) :
    bandCutoff n t = 1 := by
  unfold bandCutoff
  split_ifs with h
  · exact carlemanPlateau_eq_one h₂
  · rw [carlemanPlateau_eq_one h₂, carlemanPlateau_eq_zero (m := n - 3) (by
      rw [Nat.cast_sub (not_lt.1 h)]; push_cast; linarith), sub_zero, one_mul]

/-- A band cut-off vanishes beyond its band. -/
lemma bandCutoff_eq_zero_of_ge {n : ℕ} {t : ℝ} (h : (n : ℝ) + 2 ≤ |t|) : bandCutoff n t = 0 := by
  unfold bandCutoff
  split_ifs <;> simp [carlemanPlateau_eq_zero h]

/-- A band cut-off vanishes before its band. -/
lemma bandCutoff_eq_zero_of_le {n : ℕ} {t : ℝ} (hn : 3 ≤ n) (h : |t| ≤ n - 2) :
    bandCutoff n t = 0 := by
  rw [bandCutoff, if_neg (not_lt.2 hn), carlemanPlateau_eq_one (m := n - 3) (by
    rw [Nat.cast_sub hn]; push_cast; linarith), sub_self, mul_zero]

/-- Where the cut-off is zero or one its derivative vanishes. -/
lemma deriv_bandCutoff_eq_zero {n : ℕ} {t : ℝ} (h : bandCutoff n t = 0 ∨ bandCutoff n t = 1) :
    deriv (bandCutoff n) t = 0 := by
  rcases h with h | h
  · exact (show IsLocalMin (bandCutoff n) t from
      .of_forall fun x => h ▸ (bandCutoff_mem n x).1).deriv_eq_zero
  · exact (show IsLocalMax (bandCutoff n) t from
      .of_forall fun x => h ▸ (bandCutoff_mem n x).2).deriv_eq_zero

/-- The derivatives of all band cut-offs have one bound. -/
lemma exists_deriv_bandCutoff_bound :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n t, |deriv (bandCutoff n) t| ≤ L := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨le_rfl, zero_le_one⟩)
  have hb : ∀ x, |deriv Real.smoothTransition x| ≤ L := fun x => by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact hL x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    have h0 : deriv Real.smoothTransition x = 0 := by
      rcases hx with h | h
      · exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (eventually_of_mem
          (Iio_mem_nhds h) fun y hy => Real.smoothTransition.zero_of_nonpos (le_of_lt hy))).deriv
      · exact ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq (eventually_of_mem
          (Ioi_mem_nhds h) fun y hy => Real.smoothTransition.one_of_one_le (le_of_lt hy))).deriv
    rw [h0, abs_zero]; exact hL0
  have hd : ∀ (m : ℕ) (t : ℝ), ∃ d, |d| ≤ 2 * L ∧ HasDerivAt (carlemanPlateau m) d t := by
    intro m t
    have hσ := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    refine ⟨_, ?_, ((hσ _).hasDerivAt.comp t ((hasDerivAt_id t).const_sub _)).mul
      ((hσ _).hasDerivAt.comp t ((hasDerivAt_id t).const_add _))⟩
    simp only [Function.comp_apply, id, mul_one, mul_neg]
    have key : ∀ a b, |deriv Real.smoothTransition a * Real.smoothTransition b| ≤ L := fun a b => by
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg b)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one b)).trans (hb a)
    have h₁ := key ((m : ℝ) + 2 - t) ((m : ℝ) + 2 + t)
    have h₂ := key ((m : ℝ) + 2 + t) ((m : ℝ) + 2 - t)
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]
  refine ⟨4 * L, by linarith, fun n t => ?_⟩
  obtain ⟨d, hd1, hd2⟩ := hd n t
  by_cases h : n < 3
  · rw [show bandCutoff n = carlemanPlateau n from funext fun x => if_pos h, hd2.deriv]; linarith
  · obtain ⟨e, he1, he2⟩ := hd (n - 3) t
    rw [show bandCutoff n = fun x => carlemanPlateau n x * (1 - carlemanPlateau (n - 3) x) from
      funext fun x => if_neg h, (hd2.fun_mul (he2.const_sub 1)).deriv]
    obtain ⟨⟨p₁, p₂⟩, q₁, q₂⟩ := And.intro (carlemanPlateau_mem n t) (carlemanPlateau_mem (n - 3) t)
    rw [abs_le] at hd1 he1 ⊢
    constructor <;> nlinarith

/-- One stage: an entire function close to the cut-off error on the line and small near zero. -/
lemma exists_stage (n : ℕ) {r : ℝ → ℂ} (hr : ContDiff ℝ 1 r) {η : ℝ} (hη : 0 < η) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧
      (∀ t : ℝ, ‖h t - bandCutoff n t • r t‖ < η ∧
        ‖deriv h t - deriv (fun x => bandCutoff n x • r x) t‖ < η) ∧
      (4 ≤ n → ∀ z : ℂ, ‖z‖ ≤ ((n : ℝ) - 3) / 3 → ‖h z‖ < (1 / 2) ^ n) := by
  set φ : ℝ → ℂ := fun x => bandCutoff n x • r x with hφ_def
  have hφ : ContDiff ℝ 1 φ := (contDiff_bandCutoff n).smul hr
  have hsupp : ∀ x, (n : ℝ) + 2 ≤ |x| → φ x = 0 := fun x hx => by
    simp [hφ_def, bandCutoff_eq_zero_of_ge hx]
  have hsupp' : ∀ x, (n : ℝ) + 2 ≤ |x| → deriv φ x = 0 := fun x hx => by
    rw [hφ_def, deriv_fun_smul ((contDiff_bandCutoff n).differentiable one_ne_zero x)
      (hr.differentiable one_ne_zero x), bandCutoff_eq_zero_of_ge hx,
      deriv_bandCutoff_eq_zero (.inl (bandCutoff_eq_zero_of_ge hx)), zero_smul, zero_smul, add_zero]
  have ha : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
  have h₁ := eventually_gaussSmooth_ofReal hφ.continuous hsupp hη
  have h₂ := eventually_gaussSmooth_ofReal (hφ.continuous_deriv le_rfl) hsupp' hη
  have h₃ : ∀ᶠ s in atTop, 4 ≤ n → ∀ z : ℂ, ‖z‖ ≤ ((n : ℝ) - 3) / 3 →
      ‖gaussSmooth s ((n : ℝ) + 2) φ z‖ < (1 / 2) ^ n := by
    by_cases hn : 4 ≤ n
    · have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
      refine (eventually_gaussSmooth_small hφ.continuous (K := closedBall 0 (((n : ℝ) - 3) / 3))
        (c := 1) one_pos (fun z hz x hx => ?_) (η := (1 / 2) ^ n) (by positivity)).mono
        fun s hs _ z hz => hs z (mem_closedBall_zero_iff.2 hz)
      rw [mem_closedBall_zero_iff] at hz
      have hx' : (n : ℝ) - 2 < |x| := lt_of_not_ge fun h =>
        hx (by simp [hφ_def, bandCutoff_eq_zero_of_le (by omega) h])
      have hre := (Complex.abs_re_le_norm z).trans hz
      have him := (Complex.abs_im_le_norm z).trans hz
      have h1 : (2 * (n : ℝ) - 3) / 3 ≤ |z.re - x| := by
        have := abs_sub_abs_le_abs_sub x z.re
        rw [abs_sub_comm]
        linarith
      simp only [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero]
      nlinarith [abs_mul_abs_self (z.re - x), abs_mul_abs_self z.im, abs_nonneg z.im]
    · exact .of_forall fun s h => absurd h hn
  obtain ⟨s, h₁, h₂, h₃⟩ := (h₁.and (h₂.and h₃)).exists
  refine ⟨_, differentiable_gaussSmooth s _ hφ.continuous, fun t => ⟨h₁ t, ?_⟩, h₃⟩
  rw [deriv_gaussSmooth s hφ (hsupp _ (le_abs_self _))
    (hsupp _ ((le_abs_self _).trans_eq (abs_neg _).symm))]
  exact h₂ t

/-- **Carleman approximation with one derivative.** -/
theorem exists_entire_approx {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {ε : ℝ → ℝ} (hε : Continuous ε)
    (hε₀ : ∀ t, 0 < ε t) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ t : ℝ, ‖g t - f t‖ < ε t ∧ ‖deriv g t - deriv f t‖ < ε t := by
  obtain ⟨L, hL0, hL⟩ := exists_deriv_bandCutoff_bound
  have hmin : ∀ n : ℕ, ∃ x ∈ Icc (-((n : ℝ) + 3)) ((n : ℝ) + 3),
      IsMinOn ε (Icc (-((n : ℝ) + 3)) ((n : ℝ) + 3)) x := fun n =>
    isCompact_Icc.exists_isMinOn ⟨0, by constructor <;> linarith [n.cast_nonneg (α := ℝ)]⟩
      hε.continuousOn
  choose x hx hxmin using hmin
  set C : ℝ := 1 + L with hC
  let η : ℕ → ℝ := fun n => ε (x n) / (C ^ 2 * 2 ^ (n + 3))
  have hη : ∀ n, 0 < η n := fun n => div_pos (hε₀ _) (by positivity)
  have hrr : ∀ g : {g : ℂ → ℂ // Differentiable ℂ g}, ContDiff ℝ 1 fun t : ℝ => f t - g.1 t :=
    fun g => hf.sub (((g.2.contDiff (n := 1)).restrict_scalars ℝ).comp
      Complex.ofRealCLM.contDiff)
  choose h hh hclose hsmall using
    fun n (g : {g : ℂ → ℂ // Differentiable ℂ g}) => exists_stage n (hrr g) (hη n)
  let G : ℕ → {g : ℂ → ℂ // Differentiable ℂ g} :=
    Nat.rec ⟨fun _ => 0, differentiable_const _⟩ fun n g => ⟨g.1 + h n g, g.2.add (hh n g)⟩
  let term : ℕ → ℂ → ℂ := fun n => h n (G n)
  have hG : ∀ n (z : ℂ), (G n).1 z = ∑ k ∈ Finset.range n, term k z := by
    intro n z
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      rfl
  -- convergence on every disc
  have hloc : ∀ R : ℝ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ z ∈ ball (0 : ℂ) R, ‖term n z‖ ≤ u n := by
    intro R
    choose B hB using fun n => (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      (hh n (G n)).continuous.continuousOn
    refine ⟨fun n => if 4 ≤ n ∧ R ≤ ((n : ℝ) - 3) / 3 then (1 / 2) ^ n else B n, ?_,
      fun n z hz => ?_⟩
    · refine (summable_congr_cofinite (Nat.cofinite_eq_atTop ▸ ?_)).1
        (summable_geometric_two : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n)
      filter_upwards [eventually_ge_atTop (max 4 (⌈3 * R + 3⌉₊))] with n hn
      rw [max_le_iff, Nat.ceil_le] at hn
      exact (if_pos ⟨hn.1, by linarith [hn.2]⟩).symm
    · rw [mem_ball_zero_iff] at hz
      simp only
      split_ifs with hn
      · exact (hsmall n (G n) hn.1 z (hz.le.trans hn.2)).le
      · exact hB n z (mem_closedBall_zero_iff.2 hz.le)
  refine ⟨fun z => ∑' n, term n z, fun z => ?_, fun t => ?_⟩
  · obtain ⟨u, hu, hb⟩ := hloc (‖z‖ + 1)
    exact (differentiableOn_tsum_of_summable_norm hu (fun n => (hh n _).differentiableOn)
      isOpen_ball hb).differentiableAt (isOpen_ball.mem_nhds (by simp))
  obtain ⟨u, hu, hb⟩ := hloc (|t| + 1)
  have htb : (t : ℂ) ∈ ball (0 : ℂ) (|t| + 1) := by simp
  have hsd := hasSum_deriv_of_summable_norm hu (fun n => (hh n _).differentiableOn) isOpen_ball
    hb htb
  have hs := (Summable.of_norm_bounded hu fun n => hb n (t : ℂ) htb).hasSum
  let r : ℕ → ℝ → ℂ := fun n t => f t - (G n).1 t
  let r' : ℕ → ℂ := fun n => deriv f t - deriv (G n).1 t
  have hr' : ∀ n, HasDerivAt (r n) (r' n) t := fun n =>
    (hf.differentiable one_ne_zero t).hasDerivAt.sub
      ((G n).2 (t : ℂ)).hasDerivAt.comp_ofReal
  let e : ℕ → ℝ := fun n => max ‖r n t‖ ‖r' n‖
  have hψ : ∀ n, deriv (fun x => bandCutoff n x • r n x) t =
      deriv (bandCutoff n) t • r n t + bandCutoff n t • r' n := fun n => by
    have := (((contDiff_bandCutoff n).differentiable one_ne_zero t).hasDerivAt.smul (hr' n)).deriv
    rw [add_comm] at this
    exact this
  have hr1 : ∀ n, r (n + 1) t = (r n t - bandCutoff n t • r n t) -
      (term n t - bandCutoff n t • r n t) := fun n => by
    show f t - ((G n).1 + h n (G n)) t = _
    simp [r, term]; ring
  have hd1 : ∀ n, r' (n + 1) = (r' n - deriv (fun x => bandCutoff n x • r n x) t) -
      (deriv (term n) t - deriv (fun x => bandCutoff n x • r n x) t) := fun n => by
    show deriv f t - deriv ((G n).1 + h n (G n)) t = _
    rw [deriv_add ((G n).2 _) (hh n _ _)]
    simp [r', term]; ring
  have hstep : ∀ n, bandCutoff n t = 0 → e (n + 1) ≤ e n + η n := fun n hn => by
    obtain ⟨c₁, c₂⟩ := hclose n (G n) t
    refine max_le ?_ ?_
    · rw [hr1, hn, zero_smul, sub_zero]
      refine (norm_sub_le _ _).trans (add_le_add (le_max_left _ _) ?_)
      simpa [hn, term] using c₁.le
    · rw [hd1, hψ, hn, deriv_bandCutoff_eq_zero (.inl hn), zero_smul, zero_smul, add_zero, sub_zero]
      refine (norm_sub_le _ _).trans (add_le_add (le_max_right _ _) ?_)
      have : deriv (fun x => bandCutoff n x • (f x - (G n).1 x)) t = 0 := by
        rw [show (fun x : ℝ => bandCutoff n x • (f x - (G n).1 x)) = fun x => bandCutoff n x • r n x
          from rfl, hψ, hn, deriv_bandCutoff_eq_zero (.inl hn), zero_smul, zero_smul, add_zero]
      rw [this] at c₂
      exact c₂.le
  have hgen : ∀ n, e (n + 1) ≤ C * e n + η n := fun n => by
    obtain ⟨c₁, c₂⟩ := hclose n (G n) t
    obtain ⟨p₁, p₂⟩ := bandCutoff_mem n t
    have hk : ∀ v : ℂ, ‖v - bandCutoff n t • v‖ ≤ ‖v‖ := fun v => by
      rw [show v - bandCutoff n t • v = (1 - bandCutoff n t) • v by module, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have e0 : 0 ≤ e n := (norm_nonneg _).trans (le_max_left _ _)
    refine max_le ?_ ?_
    · rw [hr1]
      refine (norm_sub_le _ _).trans (add_le_add ((hk _).trans ?_) c₁.le)
      exact (le_max_left _ _).trans (le_mul_of_one_le_left e0 (by linarith))
    · rw [hd1, hψ]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (by rw [← hψ]; exact c₂.le))
      rw [show r' n - (deriv (bandCutoff n) t • r n t + bandCutoff n t • r' n) =
        (r' n - bandCutoff n t • r' n) - deriv (bandCutoff n) t • r n t by abel]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hC, add_mul, one_mul]
      exact add_le_add ((hk _).trans (le_max_right _ _))
        (mul_le_mul (hL n t) (le_max_left _ _) (norm_nonneg _) hL0)
  set N := ⌈|t|⌉₊ with hN
  have hN₁ : |t| ≤ N := Nat.le_ceil _
  have hN₂ : (N : ℝ) - 1 ≤ |t| := by linarith [Nat.ceil_lt_add_one (abs_nonneg t)]
  have hone : e (N + 1) ≤ η N := by
    obtain ⟨c₁, c₂⟩ := hclose N (G N) t
    have hb1 : bandCutoff N t = 1 := bandCutoff_eq_one hN₂ (by linarith)
    refine max_le ?_ ?_
    · rw [hr1, hb1, one_smul, sub_self, zero_sub, norm_neg]
      simpa [hb1, term] using c₁.le
    · have e' : deriv (fun x => bandCutoff N x • r N x) t = r' N := by
        rw [hψ, hb1, deriv_bandCutoff_eq_zero (.inr hb1), zero_smul, one_smul, zero_add]
      rw [hd1, e', sub_self, zero_sub, norm_neg]
      rw [← e']
      exact c₂.le
  set m := ε (x N) with hm
  have hmt : m ≤ ε t := hxmin N ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hm0 : 0 < m := hε₀ _
  have hηm : ∀ n, N ≤ n → η n ≤ m / (C ^ 2 * 2 ^ (n + 3)) := fun n hn => by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    exact hxmin n ⟨by linarith [(hx N).1], by linarith [(hx N).2]⟩
  have hC1 : 1 ≤ C := by linarith
  have hbase : e (N + 3) ≤ 3 / 8 * m := by
    have a₁ := hgen (N + 2)
    have a₂ := hgen (N + 1)
    have key : ∀ n, N ≤ n → ∀ c, 0 ≤ c → c ≤ C ^ 2 → c * η n ≤ m / 8 := fun n hn c hc hc' => by
      calc c * η n ≤ C ^ 2 * (m / (C ^ 2 * 2 ^ (n + 3))) :=
            mul_le_mul hc' (hηm n hn) (hη n).le (by positivity)
        _ = m / 2 ^ (n + 3) := by field_simp
        _ ≤ m / 2 ^ 3 := div_le_div_of_nonneg_left hm0.le (by positivity)
            (pow_le_pow_right₀ one_le_two (by omega))
        _ = m / 8 := by norm_num
    have k₁ := key N le_rfl (C ^ 2) (by positivity) le_rfl
    have k₂ := key (N + 1) (by omega) C (by linarith) (le_self_pow₀ hC1 two_ne_zero)
    have k₃ := key (N + 2) (by omega) 1 zero_le_one (one_le_pow₀ hC1)
    have : e (N + 3) ≤ C * (C * e (N + 1) + η (N + 1)) + η (N + 2) :=
      a₁.trans (by gcongr)
    nlinarith [mul_le_mul_of_nonneg_left hone (by positivity : (0 : ℝ) ≤ C ^ 2)]
  have hinv : ∀ k, e (N + 3 + k) ≤ m * (1 / 2 - (1 / 2) ^ (N + 3 + k) / 4) := by
    intro k
    induction k with
    | zero =>
      refine hbase.trans ?_
      have : (1 / 2 : ℝ) ^ (N + 3 + 0) ≤ (1 / 2) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      nlinarith
    | succ k ih =>
      set n := N + 3 + k with hn
      have hz : bandCutoff n t = 0 := bandCutoff_eq_zero_of_le (by omega) (by
        rw [hn]; push_cast; linarith [k.cast_nonneg (α := ℝ)])
      have h1 : η n ≤ m * ((1 / 2) ^ n / 8) := by
        refine (hηm n (by omega)).trans ?_
        rw [div_pow, one_pow, pow_add, div_div, mul_one_div]
        refine div_le_div_of_nonneg_left hm0.le (by positivity) ?_
        calc (2 : ℝ) ^ n * 8 = 1 * (2 ^ n * 2 ^ 3) := by norm_num
          _ ≤ C ^ 2 * (2 ^ n * 2 ^ 3) :=
            mul_le_mul_of_nonneg_right (one_le_pow₀ hC1) (by positivity)
      rw [show N + 3 + (k + 1) = n + 1 by omega, pow_succ]
      nlinarith [hstep n hz]
  have hev : ∀ᶠ n in atTop, e n ≤ m / 2 := (eventually_ge_atTop (N + 3)).mono fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (hinv k).trans (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (N + 3 + k)])
  have hl1 : Tendsto (fun n => r n t) atTop (𝓝 (f t - ∑' n, term n t)) := by
    simp only [r, hG]
    exact tendsto_const_nhds.sub hs.tendsto_sum_nat
  have hl2 : Tendsto r' atTop (𝓝 (deriv f t - deriv (fun z => ∑' n, term n z) t)) := by
    have hsum : ∀ n, deriv (G n).1 t = ∑ k ∈ Finset.range n, deriv (term k) t := fun n => by
      rw [funext (hG n)]
      exact deriv_fun_sum fun k _ => hh k _ _
    simp only [r', hsum]
    exact tendsto_const_nhds.sub hsd.tendsto_sum_nat
  refine ⟨?_, ?_⟩
  · rw [norm_sub_rev]
    refine lt_of_le_of_lt (le_of_tendsto hl1.norm (hev.mono fun n hn => (le_max_left _ _).trans hn))
      (by linarith)
  · rw [norm_sub_rev]
    refine lt_of_le_of_lt (le_of_tendsto hl2.norm (hev.mono fun n hn =>
      (le_max_right _ _).trans hn))
      (by linarith)

end Canon
