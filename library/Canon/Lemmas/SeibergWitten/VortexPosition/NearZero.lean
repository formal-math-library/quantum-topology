/-
Points where a vortex section is short are near its zeros.
-/
import Canon.Lemmas.Analysis.AxisCrossings
import Canon.Lemmas.EmbeddedContact.ThickCurve.ClearCircle
import Canon.Lemmas.EmbeddedContact.ThickCurve.FlatStep
import Canon.Lemmas.EmbeddedContact.ThickCurve.FromSection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Small points are near zeros

Near each point there are small holomorphic discs on whose boundaries a vortex section is long,
because the two-form of its zeros is a thick curve. On a disc without zeros the integral of this
form vanishes. But it is nearly positive, and large where the length of the section changes. So the
section is long on the whole disc.

## Main result

* `SeibergWitten.VortexPosition.exists_eq_zero_of_norm_sq_lt`: where a vortex section is short there
  is a zero at a distance of at most `C / √r`.
-/

open Complex EmbeddedContact MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Real

namespace SeibergWitten.VortexPosition

/-- The integral of the two-form of the zeros over a disc without zeros. -/
private theorem integral_eq_zero {U : Set (ℂ × ℂ)} (hU : IsOpen U) {w : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hw : ContDiffOn ℝ ∞ w U) (hA : ContDiffOn ℝ ∞ A U) {D : ℂ → ℂ × ℂ}
    (hD : ContDiff ℝ ∞ D) (hDU : MapsTo D (closedBall 0 1) U)
    (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, w (D z) ≠ 0) (h : ∀ z, ‖z‖ = 1 → 3 / 4 ≤ ‖w (D z)‖ ^ 2) :
    ∫ z in ball 0 1, windingForm w A (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] = 0 := by
  let c (z : ℂ) : ℂ := (max 1 ‖z‖)⁻¹ • z
  have hc : Continuous c := ((continuous_const.max continuous_norm).inv₀ fun z =>
    (one_pos.trans_le (le_max_left _ _)).ne').smul continuous_id
  have hc1 (z : ℂ) : c z ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
      Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)), inv_mul_le_one₀]
    · exact le_max_right _ _
    · exact one_pos.trans_le (le_max_left _ _)
  obtain ⟨Ψ, hΨ, h1⟩ := exists_continuous_log_of_simplyConnected (w := fun z => w (D (c z)))
    (hw.continuousOn.comp_continuous (hD.continuous.comp hc) fun z => hDU (hc1 z))
    fun z => h0 _ (hc1 z)
  have h2 := sub_eq_integral_windingForm hU hw hA hD hDU (ψ := fun θ => Ψ (exp (θ * I)))
    (by fun_prop) fun θ => ⟨h _ (norm_exp_ofReal_mul_I θ), by simp [h1, c]⟩
  have h3 : exp ((2 * π : ℝ) * I) = exp ((0 : ℝ) * I) := by simp
  rw [h3, sub_self, eq_comm, mul_eq_zero] at h2
  exact_mod_cast h2.resolve_left two_pi_I_ne_zero

/-- A function on the unit disc that is zero near the centre and one on the boundary is far from
constant. -/
private theorem pow_four_le {V : Set ℂ} (hV : IsOpen V) (hVb : closedBall 0 1 ⊆ V) {G T : ℂ → ℝ}
    (hG : ContDiffOn ℝ ∞ G V) (hG1 : ∀ z, ‖z‖ = 1 → G z = 1) (hle : ∀ z, G z ≤ 1) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hG0 : ∀ z ∈ ball (0 : ℂ) ρ, G z = 0)
    (hT : IntegrableOn T (ball 0 1)) (h0 : ∫ z in ball 0 1, T z = 0) {B η : ℝ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ G z 1 ^ 2 ≤ B * (T z + η)) : ρ ^ 4 ≤ B * η := by
  have hd (z) (hz : z ∈ V) : HasFDerivAt G (fderiv ℝ G z) z :=
    ((hG.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h1 := setIntegral_ball_fderiv_sub_eq (η := fun z => (G z * z.re) • imCLM) hV
    ((hG.mul reCLM.contDiff.contDiffOn).smul contDiffOn_const) hVb
  have h2 :
      ∫ t in (-π)..π, ((G (exp (t * I)) * (exp (t * I)).re) • imCLM) (exp (t * I) * I) = π := by
    have (t : ℝ) : ((G (exp (t * I)) * (exp (t * I)).re) • imCLM) (exp (t * I) * I) =
        Real.cos t ^ 2 := by
      simp [hG1 _ (norm_exp_ofReal_mul_I t), exp_ofReal_mul_I_re]
      ring
    simp only [this, integral_cos_sq]
    simp
  rw [h2] at h1
  have h3 (z) (hz : z ∈ ball (0 : ℂ) 1) : fderiv ℝ (fun z => (G z * z.re) • imCLM) z 1 I -
      fderiv ℝ (fun z => (G z * z.re) • imCLM) z I 1 = fderiv ℝ G z 1 * z.re + G z := by
    have h4 := ((hd z (hVb (ball_subset_closedBall hz))).mul reCLM.hasFDerivAt).smul_const imCLM
    rw [show fderiv ℝ (fun z => (G z * z.re) • imCLM) z = _ from h4.fderiv]
    simp
    ring
  rw [setIntegral_congr_fun measurableSet_ball h3] at h1
  have hb {r : ℝ} (hr : 0 < r) : volume.real (ball (0 : ℂ) r) = r ^ 2 * π := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le]
    rfl
  have hi : IntegrableOn (fun z => fderiv ℝ G z 1 * z.re + G z) (ball 0 1) := by
    refine (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ?_).mono_set
      ball_subset_closedBall
    have h4 := (hG.continuousOn_fderiv_of_isOpen hV (by simp)).mono hVb
    have h5 := hG.continuousOn.mono hVb
    fun_prop
  set c := B / (2 * ρ ^ 2)
  set d := c * η + ρ ^ 2 / 2 + 1
  have hi' : IntegrableOn (fun z => c * T z + d) (ball 0 1) :=
    (hT.const_mul c).add (integrableOn_const (by finiteness))
  have hi'' : IntegrableOn ((ball (0 : ℂ) ρ).indicator fun _ => (1 : ℝ)) (ball 0 1) :=
    (integrableOn_const (by finiteness)).indicator measurableSet_ball
  have h4 := setIntegral_mono_on hi (hi'.sub hi'') measurableSet_ball fun z hz => by
    have h5 : fderiv ℝ G z 1 * z.re ≤ c * T z + c * η + ρ ^ 2 / 2 := by
      have h6 : fderiv ℝ G z 1 ^ 2 / ρ ^ 2 ≤ 2 * (c * T z + c * η) := by
        rw [div_le_iff₀ (by positivity)]
        refine (h z hz).trans_eq ?_
        simp only [c]
        field_simp
      have h7 : z.re ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one]
        exact (abs_re_le_norm z).trans (mem_ball_zero_iff.1 hz).le
      have h8 := sq_nonneg (fderiv ℝ G z 1 / ρ - ρ * z.re)
      have h9 : (fderiv ℝ G z 1 / ρ - ρ * z.re) ^ 2 = fderiv ℝ G z 1 ^ 2 / ρ ^ 2 -
          2 * (fderiv ℝ G z 1 * z.re) + ρ ^ 2 * z.re ^ 2 := by
        field_simp
        ring
      have h10 := mul_le_mul_of_nonneg_left h7 (sq_nonneg ρ)
      linarith
    by_cases hzρ : z ∈ ball (0 : ℂ) ρ
    · simp only [Pi.sub_apply, indicator_of_mem hzρ, hG0 z hzρ, d]
      linarith
    · simp only [Pi.sub_apply, indicator_of_notMem hzρ, d]
      linarith [hle z]
  rw [h1, integral_sub' hi' hi'', setIntegral_indicator measurableSet_ball,
    inter_eq_right.2 (ball_subset_ball hρ1), setIntegral_const, hb hρ, integral_add
      (hT.const_mul c) (integrableOn_const (by finiteness)), integral_const_mul, h0,
    setIntegral_const, hb one_pos] at h4
  have h5 : c * (2 * ρ ^ 2) = B := div_mul_cancel₀ _ (by positivity)
  simp only [smul_eq_mul, d] at h4
  have h6 : ρ ^ 2 / 2 * π ≤ c * η * π := by linarith
  have h7 := le_of_mul_le_mul_right h6 Real.pi_pos
  rw [← h5]
  nlinarith [sq_pos_of_pos hρ]

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K r : ℝ} {U : Set (ℂ × ℂ)} {w : ℂ × ℂ → ℂ}
  {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}

/-- The two-form of the zeros on complex lines near a point bounds the derivative of the section. -/
private theorem mul_norm_covariantDeriv_sq_le (h : IsVortexSection J K r U w A)
    (hJ : IsNearlyStandard J K U) (hU : IsOpen U) (hr : 0 < r) {p q : ℂ × ℂ} (hp : p ∈ U)
    (hq : q ∈ U) {R : ℝ} (hR : 0 ≤ R) (hpq : ‖q - p‖ ≤ R / √r) {x : ℂ × ℂ} (hx : ‖x‖ ≤ R / √r) :
    16 * deriv Real.smoothTransition (8 * ‖w p‖ ^ 2 - 5) * ‖covariantDeriv A w p x‖ ^ 2 ≤
      2 * π * windingForm w A p ![x, J q x] + K * R ^ 2 * (1 + K * R) * (32 * K + 1) / √r := by
  have hK := h.nonneg hr hp
  have hr' : 0 < √r := Real.sqrt_pos.2 hr
  have hrR : √r * (R / √r) = R := mul_div_cancel₀ _ hr'.ne'
  rw [two_pi_mul_windingForm hU h.contDiffOn h.contDiffOn_form hp]
  set S := Real.smoothTransition (8 * ‖w p‖ ^ 2 - 5)
  set S' := deriv Real.smoothTransition (8 * ‖w p‖ ^ 2 - 5)
  have hS' : 0 ≤ S' := Real.deriv_smoothTransition_nonneg _
  have hS'2 : S' ≤ 2 := Real.deriv_smoothTransition_le_two _
  have hS : 0 ≤ S := Real.smoothTransition.nonneg _
  have hS1 : S ≤ 1 := Real.smoothTransition.le_one _
  set y := J q x - J p x
  have hy : ‖y‖ ≤ K * (R / √r) ^ 2 := by
    refine ((J q - J p).le_opNorm x).trans ?_
    refine (mul_le_mul (hJ.norm_sub_le q p hq hp) hx (norm_nonneg _) (by positivity)).trans ?_
    rw [sq, ← mul_assoc]
    gcongr
  have e : J q x = J p x + y := (add_sub_cancel _ _).symm
  set a := covariantDeriv A w p x
  have ha : ‖a‖ ≤ K * R := by
    refine (h.norm_covariantDeriv_le p hp x).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    exact (mul_le_mul_of_nonneg_left hx hr'.le).trans_eq hrR
  have hb : ‖covariantDeriv A w p (J q x) - I * a‖ ≤ K * R * (1 + K * R) / √r := by
    have h1 : covariantDeriv A w p (J q x) - I * a =
        covariantDeriv A w p (J p x) - I * a + covariantDeriv A w p y := by
      simp only [e, covariantDeriv, map_add]
      push_cast
      ring
    rw [h1]
    calc _ ≤ K * (R / √r) + K * √r * (K * (R / √r) ^ 2) := by
          refine (norm_add_le _ _).trans (add_le_add ((h.norm_sub_le p hp x).trans (by gcongr))
            ((h.norm_covariantDeriv_le p hp y).trans (by gcongr)))
      _ = _ := by
        field_simp
  have hF : connectionCurvature A p x (J q x) ≤ K * R ^ 2 * (1 + K * R) / √r := by
    have h1 : connectionCurvature A p x (J q x) =
        connectionCurvature A p x (J p x) + connectionCurvature A p x y := by
      simp only [e, connectionCurvature, map_add, add_apply]
      ring
    rw [h1]
    calc _ ≤ K * √r * (R / √r) ^ 2 + K * √r ^ 2 * (R / √r) * (K * (R / √r) ^ 2) := by
          refine add_le_add ((h.curvature_le p hp x).trans (by gcongr))
            ((le_abs_self _).trans ((h.abs_curvature_le p hp x y).trans ?_))
          rw [Real.sq_sqrt hr.le]
          gcongr
      _ = _ := by
        field_simp
  have h1 : ‖a‖ ^ 2 - K * R * (K * R * (1 + K * R) / √r) ≤
      (conj a * covariantDeriv A w p (J q x)).im := by
    set b := covariantDeriv A w p (J q x)
    have h2 : (conj a * b).im = ‖a‖ ^ 2 + (conj a * (b - I * a)).im := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp
      ring
    have h3 := neg_le_of_abs_le (abs_im_le_norm (conj a * (b - I * a)))
    rw [norm_mul, norm_conj] at h3
    have h4 := mul_le_mul ha hb (norm_nonneg _) (by positivity)
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hS'
  have h3 : (1 - S) * connectionCurvature A p x (J q x) ≤ K * R ^ 2 * (1 + K * R) / √r :=
    (mul_le_mul_of_nonneg_left hF (by linarith)).trans
      (mul_le_of_le_one_left (by positivity) (by linarith))
  have h4 : S' * (K * R * (K * R * (1 + K * R) / √r)) ≤
      2 * (K * R * (K * R * (1 + K * R) / √r)) := by
    gcongr
  have h5 : K * R ^ 2 * (1 + K * R) * (32 * K + 1) / √r = K * R ^ 2 * (1 + K * R) / √r +
    32 * (K * R * (K * R * (1 + K * R) / √r)) := by ring
  linarith

/-- The cut-off length of a section along a disc changes slowly where its derivative is small. -/
private theorem fderiv_sq_le (h : IsVortexSection J K r U w A) (hU : IsOpen U) {q : ℂ × ℂ}
    {L : ℂ →L[ℝ] ℂ × ℂ} {z : ℂ} (hz : q + L z ∈ U) :
    fderiv ℝ (fun z => Real.smoothTransition (8 * ‖w (q + L z)‖ ^ 2 - 5)) z 1 ^ 2 ≤
      128 * (16 * deriv Real.smoothTransition (8 * ‖w (q + L z)‖ ^ 2 - 5) *
        ‖covariantDeriv A w (q + L z) (L 1)‖ ^ 2) := by
  have h1 : HasFDerivAt (fun z => Real.smoothTransition (8 * ‖w (q + L z)‖ ^ 2 - 5)) _ z :=
    (Real.smoothTransition.contDiff.differentiable (n := 1) (by simp)
      _).hasDerivAt.comp_hasFDerivAt z
        (((((h.contDiffOn.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp
          z (L.hasFDerivAt.const_add q)).norm_sq.const_mul 8).sub_const 5)
  have h2 := Real.deriv_smoothTransition_nonneg (8 * ‖w (q + L z)‖ ^ 2 - 5)
  have h3 := Real.deriv_smoothTransition_le_two (8 * ‖w (q + L z)‖ ^ 2 - 5)
  have h4 : fderiv ℝ (fun z => Real.smoothTransition (8 * ‖w (q + L z)‖ ^ 2 - 5)) z 1 =
      16 * deriv Real.smoothTransition (8 * ‖w (q + L z)‖ ^ 2 - 5) *
        ⟪w (q + L z), covariantDeriv A w (q + L z) (L 1)⟫_ℝ := by
    rw [h1.fderiv]
    simp [covariantDeriv, Complex.inner]
    ring
  have h5 : |⟪w (q + L z), covariantDeriv A w (q + L z) (L 1)⟫_ℝ| ≤
      2 * ‖covariantDeriv A w (q + L z) (L 1)‖ := (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    (mul_le_mul_of_nonneg_right (h.norm_le _ hz) (norm_nonneg _))
  rw [h4, mul_pow, ← sq_abs ⟪w (q + L z), _⟫_ℝ]
  set S' := deriv Real.smoothTransition (8 * ‖w (q + L z)‖ ^ 2 - 5)
  calc _ ≤ (16 * S') ^ 2 * (2 * ‖covariantDeriv A w (q + L z) (L 1)‖) ^ 2 := by gcongr
    _ = S' * (1024 * S' * ‖covariantDeriv A w (q + L z) (L 1)‖ ^ 2) := by ring
    _ ≤ 2 * (1024 * S' * ‖covariantDeriv A w (q + L z) (L 1)‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- **Small points are near zeros.** -/
theorem exists_eq_zero_of_norm_sq_lt (K : ℝ) : ∃ C, ∀ J r w A, C ≤ r →
    IsNearlyStandard J K (ball 0 1) → IsVortexSection J K r (ball 0 1) w A →
    ∫ p in ball 0 1, ‖windingForm w A p‖ ≤ K → ∀ p ∈ ball (0 : ℂ × ℂ) (1 / 2), ‖w p‖ ^ 2 < 3 / 4 →
      ∃ q ∈ closedBall p (C / √r), w q = 0 := by
  obtain ⟨K₁, hK₁⟩ := exists_isThickCurve_of_isVortexSection K
  obtain ⟨R, hR, hL⟩ := exists_forall_notMem (max K K₁) (t := 1 / 4) (by norm_num)
  set ρ := 1 / (32 * (|K| * R + 1))
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [mul_nonneg (abs_nonneg K) hR.le]
  set C₀ := |K| * R ^ 2 * (1 + |K| * R) * (32 * |K| + 1)
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨|K₁| + |K| + R + 1 + (4 * K) ^ 2 + (8 * R) ^ 2 + (129 * C₀ / ρ ^ 4) ^ 2,
    fun J r w A hr hJ h hm p hp hwp => ?_⟩
  by_contra! h0
  have hK₁' := abs_nonneg K₁
  have hK' := abs_nonneg K
  have h1 := sq_nonneg (4 * K)
  have h2 := sq_nonneg (8 * R)
  have h3 := sq_nonneg (129 * C₀ / ρ ^ 4)
  have hr0 : 0 < r := by linarith
  have hr' : 0 < √r := Real.sqrt_pos.2 hr0
  have hr1 : 4 * K ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
  have hr2 : 8 * R ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
  have hr3 : 129 * C₀ / ρ ^ 4 ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
  have hK := h.nonneg hr0 (ball_subset_ball (by norm_num) hp)
  have hKr : K / √r ≤ 1 / 4 := by
    rw [div_le_iff₀ hr']
    linarith
  have hRr : R / √r ≤ 1 / 8 := by
    rw [div_le_iff₀ hr']
    linarith
  have hT := hK₁ J r (ball 0 1) w A (by linarith [le_abs_self K₁]) isOpen_ball hJ h
  rw [mem_ball_zero_iff] at hp
  obtain ⟨q, hq, hwq⟩ := h.exists_norm_sq_lt p (fun x hx => mem_ball_zero_iff.2 (by
    linarith [norm_le_norm_add_norm_sub' x p, mem_closedBall_iff_norm.1 hx])) hwp
  rw [mem_closedBall_iff_norm] at hq
  have hqU : ball q (1 / 4) ⊆ ball 0 1 := fun x hx => mem_ball_zero_iff.2 (by
    linarith [norm_le_norm_add_norm_sub' x q, norm_le_norm_add_norm_sub' q p,
      mem_ball_iff_norm.1 hx])
  have hi := hT.integrableOn
  obtain ⟨L, hL, hLI, hLZ⟩ := hL J (1 / √r) (ball 0 1) _ _ q (by positivity) (by
      rw [mul_one_div]
      linarith)
    (hJ.of_le (le_max_left _ _)) (hT.of_le (by positivity) (le_max_right _ _)) hqU
    ((setIntegral_mono_set hi.norm (.of_forall fun _ => norm_nonneg _) hqU.eventuallyLE).trans
      (hm.trans (le_max_left _ _)))
  simp only [mul_one_div] at hL
  have hLz {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ‖L z‖ ≤ R / √r :=
    (hL z).trans (mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.1 hz))
  have hD (z) : fderiv ℝ (fun z => q + L z) z = L := (L.hasFDerivAt.const_add q).fderiv
  have hD' : ContDiff ℝ ∞ fun z => q + L z := contDiff_const.add L.contDiff
  have hDq {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : q + L z ∈ ball q (1 / 4) := by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    linarith [hLz hz]
  have hLw (z) (hz : ‖z‖ = 1) : 3 / 4 ≤ ‖w (q + L z)‖ ^ 2 := not_lt.1 (hLZ z hz)
  have h4 := integral_eq_zero isOpen_ball h.contDiffOn h.contDiffOn_form hD'
    (fun z hz => hqU (hDq hz)) (fun z hz => h0 _ (mem_closedBall_iff_norm.2 ?_)) hLw
  · simp only [hD] at h4
    have hqb : q ∈ ball q (1 / 4) := mem_ball_self (by norm_num)
    have h5 := pow_four_le (ρ := ρ) (B := 256 * π) (η := C₀ / √r / (2 * π))
      (isOpen_ball.preimage hD'.continuous) (fun z hz => hqU (hDq hz))
      (G := fun z => Real.smoothTransition (8 * ‖w (q + L z)‖ ^ 2 - 5))
      (Real.smoothTransition.contDiff.comp_contDiffOn ((contDiffOn_const.mul (ContDiffOn.norm_sq ℝ
        (h.contDiffOn.comp hD'.contDiffOn fun _ h => h))).sub contDiffOn_const))
      (fun z hz => Real.smoothTransition.one_of_one_le (by linarith [hLw z hz]))
      (fun z => Real.smoothTransition.le_one _) hρ hρ1 (fun z hz => ?_) ?_ h4 fun z hz => ?_
    · have h6 : 256 * π * (C₀ / √r / (2 * π)) = 128 * C₀ / √r := by
        field_simp
        ring
      rw [h6, le_div_iff₀ hr'] at h5
      rw [div_le_iff₀' (by positivity)] at hr3
      nlinarith [pow_pos hρ 4]
    · have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall (ball_subset_ball hρ1 hz)
      have h6 := h.abs_norm_sq_sub_le isOpen_ball hr0 hqU (hDq hz')
      rw [add_sub_cancel_left] at h6
      have h7 : 4 * K * √r * ‖L z‖ ≤ 1 / 8 :=
        calc _ ≤ 4 * K * √r * (R / √r * ρ) := by
              gcongr
              exact (hL z).trans (by gcongr; exact (mem_ball_zero_iff.1 hz).le)
          _ = 4 * (K * R * ρ) := by field_simp
          _ ≤ 1 / 8 := by
            have h8 : ρ * (32 * (|K| * R + 1)) = 1 := one_div_mul_cancel (by positivity)
            rw [abs_of_nonneg hK] at h8
            linarith
      exact Real.smoothTransition.zero_of_nonpos (by linarith [le_of_abs_le (h6.trans h7)])
    · exact (((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![L 1, L I]).continuous.comp_continuousOn
        (hT.contDiffOn.continuousOn.comp hD'.continuous.continuousOn fun z hz =>
          hqU (hDq hz))).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
            ball_subset_closedBall
    · have hz' := ball_subset_closedBall hz
      have h6 := mul_norm_covariantDeriv_sq_le h hJ isOpen_ball hr0 (hqU (hDq hz')) (hqU hqb) hR.le
        (by rw [sub_add_cancel_left, norm_neg]; exact hLz hz')
        (hLz (z := 1) (by simp))
      rw [← hLI] at h6
      refine (fderiv_sq_le h isOpen_ball (hqU (hDq hz'))).trans
        ((mul_le_mul_of_nonneg_left h6 (by norm_num)).trans_eq ?_)
      simp only [C₀, abs_of_nonneg hK]
      field_simp
      ring
  · have h5 : q + L z - p = q - p + L z := by abel
    rw [h5]
    refine (norm_add_le_of_le hq (hLz hz)).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith [le_abs_self K]) hr'.le

end SeibergWitten.VortexPosition
