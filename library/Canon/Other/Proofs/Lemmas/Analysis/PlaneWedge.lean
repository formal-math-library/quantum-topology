import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The wedge of two differentials in the plane, and the winding of a power

The wedge of the differentials of two functions, one of compact support, has integral zero. For a
profile `h` rising smoothly from `0` to `1` the two-form `d(h(|z|²) dθ)` has a positive integral,
independent of the profile, and its pullback along the power with winding number `w` has `w`
times that integral.

## Main results

* `Canon.integral_wedgeCoefficient_eq_zero`;
* `Canon.integral_profileDensity_windingPower`;
* `Canon.exists_integral_profileDensity_pos`.
-/

noncomputable section

open MeasureTheory Filter Set Complex
open scoped ContDiff Topology ComplexConjugate

namespace Canon

/-- The coefficient of `dx ∧ dy` in `da ∧ db`. -/
def wedgeCoefficient (a b : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ a z 1 * fderiv ℝ b z I - fderiv ℝ a z I * fderiv ℝ b z 1

private theorem integral_fderiv_apply_eq_zero {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : ℂ) : ∫ z, fderiv ℝ f z v = 0 := by
  have hd : Integrable fun z => fderiv ℝ f z v :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
      ).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := volume)
    (f := fun _ : ℂ => (1 : ℝ)) (g := f) (v := v) (by simp) (by simpa using hd)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) fun z _ => hf.differentiable one_ne_zero z

/-- A two-form `d(P₁ dx + P_I dy)` of compact support on the plane has integral zero. -/
theorem integral_curl_eq_zero {P Q : ℂ → ℝ} (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q)
    (hPc : HasCompactSupport P) (hQc : HasCompactSupport Q) :
    ∫ z, (fderiv ℝ Q z 1 - fderiv ℝ P z I) = 0 := by
  have hint : ∀ (f : ℂ → ℝ), ContDiff ℝ 1 f → HasCompactSupport f → ∀ v : ℂ,
      Integrable fun z => fderiv ℝ f z v := fun f hf hc v =>
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
      ).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  rw [integral_sub (hint Q hQ hQc 1) (hint P hP hPc I), integral_fderiv_apply_eq_zero hQ hQc,
    integral_fderiv_apply_eq_zero hP hPc, sub_self]

/-- The wedge of the differentials of two functions, one of compact support, has integral zero. -/
theorem integral_wedgeCoefficient_eq_zero {a b : ℂ → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 2 b)
    (hc : HasCompactSupport a) : ∫ z, wedgeCoefficient a b z = 0 := by
  have hd : ∀ v, ContDiff ℝ 1 fun z => fderiv ℝ b z v := fun v =>
    (hb.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rw [← integral_curl_eq_zero (ha.mul (hd 1)) (ha.mul (hd I)) hc.mul_right hc.mul_right]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hdd : DifferentiableAt ℝ (fderiv ℝ b) z :=
    (hb.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have hsec : ∀ u v : ℂ, fderiv ℝ (fun y => fderiv ℝ b y v) z u = fderiv ℝ (fderiv ℝ b) z u v :=
    fun u v => by rw [fderiv_clm_apply hdd (differentiableAt_const v)]; simp
  simp only [wedgeCoefficient, fderiv_fun_mul (ha.differentiable one_ne_zero z)
    ((hd _).differentiable one_ne_zero z), add_apply, smul_apply,
    smul_eq_mul, hsec, (hb.contDiffAt.isSymmSndFDerivAt (by simp)).eq I 1]
  ring

/-- The wedge is multiplied by the Jacobian under a change of variables. -/
theorem wedgeCoefficient_comp {a b : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ} (ha : DifferentiableAt ℝ a (g z))
    (hb : DifferentiableAt ℝ b (g z)) (hg : DifferentiableAt ℝ g z) :
    wedgeCoefficient (a ∘ g) (b ∘ g) z = (fderiv ℝ g z).det * wedgeCoefficient a b (g z) := by
  have hdet : (fderiv ℝ g z).det = (fderiv ℝ g z 1).re * (fderiv ℝ g z I).im -
      (fderiv ℝ g z I).re * (fderiv ℝ g z 1).im := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  have hlin : ∀ (T : ℂ →L[ℝ] ℝ) (v : ℂ), T v = v.re * T 1 + v.im * T I := fun T v => by
    conv_lhs => rw [← re_add_im v]
    rw [show (v.re : ℂ) + v.im * I = v.re • (1 : ℂ) + v.im • I by simp [real_smul], map_add,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [wedgeCoefficient, fderiv_comp z ha hg, fderiv_comp z hb hg,
    ContinuousLinearMap.comp_apply,
    hdet, hlin (fderiv ℝ a (g z)) (fderiv ℝ g z _), hlin (fderiv ℝ b (g z)) (fderiv ℝ g z _)]
  ring

theorem wedgeCoefficient_congr {a b a' b' : ℂ → ℝ} {z : ℂ} (ha : a =ᶠ[𝓝 z] a') (hb : b =ᶠ[𝓝 z] b') :
    wedgeCoefficient a b z = wedgeCoefficient a' b' z := by
  simp [wedgeCoefficient, ha.fderiv_eq, hb.fderiv_eq]

/-- The two-form `d(h(|z|²) dθ)` read as a function. -/
def profileDensity (h : ℝ → ℝ) (z : ℂ) : ℝ := 2 * deriv h (normSq z)

/-- A profile: smooth, `0` near the origin of the half line and `1` from `1` on. -/
structure IsProfile (h : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ h
  eventually_zero : ∀ᶠ s in 𝓝 0, h s = 0
  one : ∀ᶠ c in 𝓝 (1 : ℝ), ∀ s, c ≤ s → h s = 1

variable {h : ℝ → ℝ}

/-- The profile divided by its variable. -/
def profileQuotient (h : ℝ → ℝ) (s : ℝ) : ℝ := h s / s

theorem IsProfile.contDiff_profileQuotient (hh : IsProfile h) :
    ContDiff ℝ ∞ (profileQuotient h) := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases eq_or_ne s 0 with rfl | hs
  · exact contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq
      (hh.eventually_zero.mono fun s hs => by simp [profileQuotient, hs])
  · exact hh.contDiff.contDiffAt.div contDiffAt_id hs

theorem IsProfile.mul_profileQuotient (hh : IsProfile h) (s : ℝ) :
    s * profileQuotient h s = h s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [hh.eventually_zero.self_of_nhds]
  · rw [profileQuotient, mul_div_cancel₀ _ hs]

theorem contDiff_normSq : ContDiff ℝ ∞ (normSq : ℂ → ℝ) := by
  rw [show (normSq : ℂ → ℝ) = fun z => ‖z‖ ^ 2 from funext normSq_eq_norm_sq]
  exact contDiff_norm_sq ℝ

theorem continuous_profileDensity (hh : IsProfile h) : Continuous (profileDensity h) :=
  continuous_const.mul ((hh.contDiff.continuous_deriv (by simp)).comp continuous_normSq)

theorem profileDensity_eq_zero (hh : IsProfile h) {z : ℂ} (hz : 1 ≤ normSq z) :
    profileDensity h z = 0 := by
  obtain ⟨c, hc, hc1⟩ :=
    (hh.one.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (1 : ℝ))) |>.exists
  have he : h =ᶠ[𝓝 (normSq z)] fun _ => (1 : ℝ) :=
    (eventually_gt_nhds (lt_of_lt_of_le hc1 hz)).mono fun s hs => hc s hs.le
  simp [profileDensity, he.deriv_eq]

theorem hasCompactSupport_profileDensity (hh : IsProfile h) :
    HasCompactSupport (profileDensity h) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 1) ?_
  intro z hz
  by_contra hne
  refine hz (profileDensity_eq_zero hh ?_)
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hne
  rw [normSq_eq_norm_sq]
  nlinarith

/-- The first component of the one-form `h(|z|²) dθ`. -/
def profileFormRe (h : ℝ → ℝ) (z : ℂ) : ℝ := -(z.im * profileQuotient h (normSq z))

/-- The second component of the one-form `h(|z|²) dθ`. -/
def profileFormIm (h : ℝ → ℝ) (z : ℂ) : ℝ := z.re * profileQuotient h (normSq z)

theorem IsProfile.contDiff_profileFormRe (hh : IsProfile h) : ContDiff ℝ ∞ (profileFormRe h) :=
  (imCLM.contDiff.mul (hh.contDiff_profileQuotient.comp contDiff_normSq)).neg

theorem IsProfile.contDiff_profileFormIm (hh : IsProfile h) : ContDiff ℝ ∞ (profileFormIm h) :=
  reCLM.contDiff.mul (hh.contDiff_profileQuotient.comp contDiff_normSq)

/-- The density is the exterior derivative of the form. -/
theorem IsProfile.curl_profileForm (hh : IsProfile h) (z : ℂ) :
    fderiv ℝ (profileFormIm h) z 1 - fderiv ℝ (profileFormRe h) z I = profileDensity h z := by
  have hq := (hh.contDiff_profileQuotient.differentiable (by simp) (normSq z)).hasDerivAt
  have hn : HasFDerivAt (normSq : ℂ → ℝ) ((2 * z.re) • reCLM + (2 * z.im) • imCLM) z := by
    have := ((reCLM.hasFDerivAt (x := z)).mul (reCLM.hasFDerivAt (x := z))).add
      ((imCLM.hasFDerivAt (x := z)).mul (imCLM.hasFDerivAt (x := z)))
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_fderiv ?_
    · simp [normSq_apply]
    · ext v; simp; ring
  have hI : HasFDerivAt (profileFormIm h) _ z :=
    (reCLM.hasFDerivAt (x := z)).mul (hq.comp_hasFDerivAt z hn)
  have hR : HasFDerivAt (profileFormRe h) _ z :=
    ((imCLM.hasFDerivAt (x := z)).mul (hq.comp_hasFDerivAt z hn)).neg
  have hprod : HasDerivAt (fun s => s * profileQuotient h s)
      (profileQuotient h (normSq z) + normSq z * deriv (profileQuotient h) (normSq z))
        (normSq z) := by
    simpa using (hasDerivAt_id' (normSq z)).fun_mul hq
  have hder : deriv h (normSq z) =
      profileQuotient h (normSq z) + normSq z * deriv (profileQuotient h) (normSq z) := by
    rw [← hprod.deriv, funext fun s => hh.mul_profileQuotient s]
  rw [profileDensity, hder, hI.fderiv, hR.fderiv]
  simp [normSq_apply]
  ring

private theorem hasCompactSupport_profileForm_sub {h₁ h₂ : ℝ → ℝ} (h1 : IsProfile h₁)
    (h2 : IsProfile h₂) :
    HasCompactSupport (fun z => profileFormRe h₁ z - profileFormRe h₂ z) ∧
      HasCompactSupport (fun z => profileFormIm h₁ z - profileFormIm h₂ z) := by
  have key : ∀ z : ℂ, z ∉ Metric.closedBall (0 : ℂ) 1 →
      profileQuotient h₁ (normSq z) = profileQuotient h₂ (normSq z) := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have hn : 1 ≤ normSq z := by rw [normSq_eq_norm_sq]; nlinarith
    rw [profileQuotient, profileQuotient, h1.one.self_of_nhds _ hn, h2.one.self_of_nhds _ hn]
  constructor <;>
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz => ?_ <;>
    simp [profileFormRe, profileFormIm, key z hz]

/-- The integral does not depend on the profile. -/
theorem integral_profileDensity_eq {h₁ h₂ : ℝ → ℝ} (h1 : IsProfile h₁) (h2 : IsProfile h₂) :
    ∫ z, profileDensity h₁ z = ∫ z, profileDensity h₂ z := by
  have hi : ∀ h, IsProfile h → Integrable (profileDensity h) := fun h hh =>
    (continuous_profileDensity hh).integrable_of_hasCompactSupport
      (hasCompactSupport_profileDensity hh)
  rw [← sub_eq_zero, ← integral_sub (hi _ h1) (hi _ h2)]
  have hP : ContDiff ℝ 1 fun z => profileFormRe h₁ z - profileFormRe h₂ z :=
    (h1.contDiff_profileFormRe.sub h2.contDiff_profileFormRe).of_le (by simp)
  have hQ : ContDiff ℝ 1 fun z => profileFormIm h₁ z - profileFormIm h₂ z :=
    (h1.contDiff_profileFormIm.sub h2.contDiff_profileFormIm).of_le (by simp)
  rw [← integral_curl_eq_zero hP hQ (hasCompactSupport_profileForm_sub h1 h2).1
    (hasCompactSupport_profileForm_sub h1 h2).2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← h1.curl_profileForm z, ← h2.curl_profileForm z,
    fderiv_fun_sub (h1.contDiff_profileFormRe.differentiable (by simp) z)
      (h2.contDiff_profileFormRe.differentiable (by simp) z),
    fderiv_fun_sub (h1.contDiff_profileFormIm.differentiable (by simp) z)
      (h2.contDiff_profileFormIm.differentiable (by simp) z)]
  simp only [sub_apply]
  ring

/-- The power map with winding number `w`: of `z` if `w` is not negative, else of its conjugate. -/
def windingPower (w : ℤ) (z : ℂ) : ℂ := if 0 ≤ w then z ^ w.natAbs else conj z ^ w.natAbs

theorem contDiff_windingPower (w : ℤ) : ContDiff ℝ ∞ (windingPower w) := by
  unfold windingPower
  split_ifs
  exacts [contDiff_id.pow _, conjCLE.contDiff.pow _]

theorem norm_windingPower (w : ℤ) (z : ℂ) : ‖windingPower w z‖ = ‖z‖ ^ w.natAbs := by
  unfold windingPower
  split_ifs <;> simp

/-- The Jacobian of the power map with winding number `w`. -/
theorem det_fderiv_windingPower (w : ℤ) (z : ℂ) :
    (fderiv ℝ (windingPower w) z).det =
      (w : ℝ) * (w.natAbs : ℝ) * normSq z ^ (w.natAbs - 1) := by
  have hmul : ∀ c : ℂ, (c • (1 : ℂ →L[ℝ] ℂ)).det = normSq c := fun c => by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, normSq_apply]
  have hpow : ∀ (n : ℕ) (y : ℂ), HasFDerivAt (fun y : ℂ => y ^ n)
      (((n : ℂ) * y ^ (n - 1)) • (1 : ℂ →L[ℝ] ℂ)) y := fun n y =>
    (hasDerivAt_pow n y).complexToReal_fderiv
  unfold windingPower
  split_ifs with hw
  · rw [(hpow _ z).fderiv, hmul]
    have hcast : (w.natAbs : ℝ) = w := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hw]
    simp only [map_mul, map_pow, normSq_natCast, hcast]
  · have hc := (hpow w.natAbs (conj z)).comp z conjCLE.hasFDerivAt
    rw [show (fun y : ℂ => conj y ^ w.natAbs) = (fun y : ℂ => y ^ w.natAbs) ∘ (starRingEnd ℂ)
      from rfl, hc.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp]
    have hdc : LinearMap.det ((conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 := det_conjAe
    rw [hdc, show LinearMap.det _ = _ from hmul _]
    have hcast : (w.natAbs : ℝ) = -w := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (not_le.1 hw).le, Int.cast_neg]
    simp only [map_mul, map_pow, normSq_natCast, normSq_conj, hcast]
    ring

/-- The pullback of the profile's two-form along the power with winding number `w` integrates to
`w` times its integral. -/
theorem integral_profileDensity_windingPower {h : ℝ → ℝ} (hh : IsProfile h) (w : ℤ) :
    ∫ z, (fderiv ℝ (windingPower w) z).det * profileDensity h (windingPower w z) =
      w * ∫ z, profileDensity h z := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [det_fderiv_windingPower]
  have hn : w.natAbs ≠ 0 := by simpa using hw
  set n := w.natAbs
  have hpn : IsProfile fun s => h (s ^ n) :=
    ⟨hh.contDiff.comp (contDiff_id.pow n),
      ((continuous_pow n).tendsto' 0 0 (zero_pow hn)).eventually hh.eventually_zero, by
      filter_upwards [((continuous_pow n).tendsto' 1 1 (one_pow n)).eventually hh.one,
        eventually_gt_nhds one_pos] with c hc hc0 s hs
      exact hc _ (pow_le_pow_left₀ hc0.le hs n)⟩
  rw [← integral_profileDensity_eq hpn hh, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hd : HasDerivAt (fun s => h (s ^ n))
      (deriv h (normSq z ^ n) * (n * normSq z ^ (n - 1))) (normSq z) :=
    ((hh.contDiff.differentiable (by simp) _).hasDerivAt).comp (normSq z) (hasDerivAt_pow n _)
  simp only [det_fderiv_windingPower, profileDensity]
  rw [hd.deriv]
  simp only [normSq_eq_norm_sq, norm_windingPower]
  rw [← pow_mul, ← pow_mul ‖z‖, mul_comm n 2]
  simp only [n]
  ring_nf

/-- There are profiles that rise as early as wished, with positive integral. -/
theorem exists_integral_profileDensity_pos {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ h, IsProfile h ∧ (∀ s, a ≤ s → h s = 1) ∧ 0 < ∫ z, profileDensity h z := by
  set h : ℝ → ℝ := fun s => Real.smoothTransition (4 * (s / a) - 1)
  have hone : ∀ s, a / 2 ≤ s → h s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by
      have : 1 / 2 ≤ s / a := by rw [le_div_iff₀ ha]; linarith
      linarith)
  have hzero : ∀ s, s ≤ a / 4 → h s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by
      have : s / a ≤ 1 / 4 := by rw [div_le_iff₀ ha]; linarith
      linarith)
  have hh : IsProfile h := ⟨Real.smoothTransition.contDiff.comp (by fun_prop),
    (eventually_lt_nhds (show (0 : ℝ) < a / 4 by linarith)).mono fun s hs => hzero s hs.le,
    (eventually_gt_nhds (show a / 2 < 1 by linarith)).mono fun c hc s hs =>
      hone s (hc.le.trans hs)⟩
  refine ⟨h, hh, fun s hs => hone s (by linarith), ?_⟩
  have hmono : Monotone h := fun s t hst => Real.smoothTransition.monotone (by gcongr)
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope h (show a / 4 < a / 2 by linarith)
    hh.contDiff.continuous.continuousOn (hh.contDiff.differentiable (by simp)).differentiableOn
  rw [hone _ le_rfl, hzero _ le_rfl] at hcd
  refine (continuous_profileDensity hh).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hasCompactSupport_profileDensity hh) (fun z => mul_nonneg two_pos.le hmono.deriv_nonneg)
    (x := (√c : ℂ)) ?_
  rw [profileDensity, normSq_ofReal, Real.mul_self_sqrt (by linarith [hc.1]), hcd]
  exact mul_ne_zero two_ne_zero (div_ne_zero (by norm_num) (by linarith))

end Canon

end
