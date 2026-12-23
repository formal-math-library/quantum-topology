/-
The values of quaternion valued functions and their means over small balls.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MeanValue
import Canon.Lemmas.Manifold.FrameHodge.Harmonic

/-!
# Values and means over small balls

Let `D` be nearly the square distance to a point `x₀` of a closed three-manifold with a frame, and
`k` a cut-off.  The mean `s⁻³ ∫ k (D / s²) g` of the real part `g` of a quaternion valued function
`q` depends on the scale `s` through `q` and the signature operator of `q` only, without a bound of
its derivatives: the derivative in `s` is the integral of `g` against the Laplacian of a function of
`D`, up to terms of lower order, and that Laplacian is a value of the signature operator, which is
symmetric.  So the value of `g` at `x₀` is bounded by the mean on every small scale.

## Main results

* `Manifold.FrameHodge.reCoord_le_of_isSquareDistance`: the bound.
-/

open FarTopology.InstantonClosed InstantonFloer.Closed MeasureTheory Quaternion Set
open SeibergWitten (imQCLM)
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Manifold.FrameHodge

/-- The cut-off is at most one. -/
theorem abs_radialCutoff_le (x : ℝ) : |radialCutoff x| ≤ 1 :=
  (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _)

/-- The cut-off on the scale `s`. -/
theorem hasDerivAt_radialCutoff_div (s x : ℝ) : HasDerivAt (fun x => radialCutoff (x / s ^ 2))
    (deriv radialCutoff (x / s ^ 2) / s ^ 2) x :=
  ((contDiff_radialCutoff.differentiable (by simp) _).hasDerivAt.comp x
    ((hasDerivAt_id' x).div_const (s ^ 2))).congr_deriv (by ring)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {F : OrientedFrame o}

/-- A function whose differential is that of `D`, cut off on the scale `s`. -/
theorem exists_frameLaplacian_eq {D : Y → ℝ} (hD : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ D) (s : ℝ) :
    ∃ Φ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Φ ∧
      (∀ i x, frameDeriv F.toFun i Φ x = radialCutoff (D x / s ^ 2) * frameDeriv F.toFun i D x) ∧
      ∀ x, frameLaplacian F Φ x = deriv radialCutoff (D x / s ^ 2) / s ^ 2 *
        ∑ i, frameDeriv F.toFun i D x ^ 2 + radialCutoff (D x / s ^ 2) * frameLaplacian F D x := by
  have hk := contDiff_radialCutoff.continuous
  let G (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, radialCutoff (t / s ^ 2)
  have h1 (x : ℝ) : HasDerivAt G (radialCutoff (x / s ^ 2)) x :=
    intervalIntegral.integral_hasDerivAt_right ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).stronglyMeasurableAtFilter _ _) (by fun_prop)
  have h2 : deriv G = fun x => radialCutoff (x / s ^ 2) := funext fun x => (h1 x).deriv
  have hG : ContDiff ℝ ∞ G := contDiff_infty_iff_deriv.2 ⟨fun x => (h1 x).differentiableAt,
    h2 ▸ contDiff_radialCutoff.comp (contDiff_id.div_const _)⟩
  refine ⟨fun y => G (D y), hG.comp_contMDiff hD, fun i x =>
    frameDeriv_comp_hasDerivAt F i (h1 _) (hD.mdifferentiableAt (by simp)), fun x => ?_⟩
  rw [frameLaplacian_comp F hD fun z => hG.contDiffAt, h2, (hasDerivAt_radialCutoff_div s _).deriv]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- The real part of a function against the Laplacian of a real function. -/
theorem integral_frameLaplacian_mul [T2Space Y] {Φ : Y → ℝ} (hΦ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Φ)
    {q : Y → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
    ∫ x, frameLaplacian F Φ x * reCoord (q x) ∂frameVolume F.toFun =
      -∫ x, ⟪imQCLM fun i => frameDeriv F.toFun i Φ x, signature F.isFrame q x⟫
        ∂frameVolume F.toFun := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x i => frameDeriv F.toFun i Φ x :=
    contMDiff_frameDeriv_pi F.isFrame hΦ
  rw [integral_inner_signature F.isFrame (contMDiff_imQCLM h1) hq, ← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [signature_imQCLM F.isFrame (h1.mdifferentiableAt (by simp)), inner_eq_coord]
  simp only [frameCurl_frameDeriv F.isFrame hΦ, reCoord_mk, imCoord_mk, zero_mul,
    Finset.sum_const_zero, add_zero, codifferential, frameLaplacian]
  ring

variable {C r c : ℝ} {x₀ : Y} {D : Y → ℝ} (hD : IsSquareDistance (fun _ => F) C r c 0 x₀ D)
  (hC : 0 ≤ C) {s : ℝ} (hs : 0 < s) (hsr : s ≤ r)

include hD hC hs hsr

/-- The integral of a function supported near the centre of a square distance. -/
theorem norm_integral_le_of_isSquareDistance {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Y → V} {b : ℝ} (hb : 0 ≤ b) (h0 : ∀ x, s ^ 2 ≤ D x → f x = 0)
    (h1 : ∀ x, D x < s ^ 2 → ‖f x‖ ≤ b) :
    ‖∫ x, f x ∂frameVolume F.toFun‖ ≤ b * (C * s ^ 3) := by
  have := isLocallyFiniteMeasure_frameVolume F.isFrame
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x | D x < s ^ 2})
    fun x hx => h0 x (not_lt.1 hx)]
  refine (norm_setIntegral_le_of_norm_le_const ((measure_mono (subset_univ _)).trans_lt
    isCompact_univ.measure_lt_top) h1).trans (mul_le_mul_of_nonneg_left ?_ hb)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (hD.volume_le 0 (by simpa using hs.le.trans hsr) s hs hsr)

variable (hr : r ≤ 1)

include hr

omit [CompactSpace Y] in
/-- The derivatives of a square distance near its centre. -/
theorem sum_frameDeriv_sq_le_of_isSquareDistance {x : Y} (hx : D x < s ^ 2) :
    ∑ i, frameDeriv F.toFun i D x ^ 2 ≤ ((2 + C) * s) ^ 2 := by
  have h1 := (abs_le.1 (hD.gradient 0 x
    (by simpa using hx.trans_le (pow_le_pow_left₀ hs.le hsr 2)))).2
  have h2 : √(D x) ≤ 1 := (Real.sqrt_le_iff.2 ⟨hs.le, hx.le⟩).trans (hsr.trans hr)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h1
  have h3 : C * (D x * √(D x)) ≤ C * s ^ 2 := mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (hD.nonneg x) h2).trans hx.le) hC
  nlinarith [mul_nonneg hC (sq_nonneg s), mul_nonneg (sq_nonneg C) (sq_nonneg s)]

variable [T2Space Y] {a : ℝ} (ha : ∀ x, |deriv radialCutoff x| ≤ a) {q : Y → ℍ[ℝ]}
  (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) {K A : ℝ} (hK : ∀ y, ‖signature F.isFrame q y‖ ≤ K)
  (hA : ∀ y, ‖q y‖ ≤ A)

include ha hq hK hA

/-- The integral in the derivative of the mean with respect to the scale. -/
theorem abs_integral_le_of_isSquareDistance :
    |∫ x, (6 * radialCutoff (D x / s ^ 2) + 4 * (D x / s ^ 2) * deriv radialCutoff (D x / s ^ 2)) *
      reCoord (q x) ∂frameVolume F.toFun| ≤ (2 + C) * (1 + a) * C * (K + A) * s ^ 4 := by
  have := isLocallyFiniteMeasure_frameVolume F.isFrame
  have hi {f : Y → ℝ} (hf : Continuous f) : Integrable f (frameVolume F.toFun) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨Φ, hΦ, hΦ1, hΦ2⟩ := exists_frameLaplacian_eq (F := F) hD.smooth s
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha 0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x₀)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA x₀)
  have hDc := hD.smooth.continuous
  have hd (i : Fin 3) : Continuous (frameDeriv F.toFun i D) :=
    (contMDiff_frameDeriv (F.contMDiff_toFun i) hD.smooth).continuous
  have hΔ {h : Y → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ h) : Continuous (frameLaplacian F h) :=
    continuous_finsetSum _ fun i _ => (contMDiff_frameDeriv (F.contMDiff_toFun i)
      (contMDiff_frameDeriv (F.contMDiff_toFun i) hh)).continuous.add
        ((continuous_frameDivergence F.isFrame i).mul
          (contMDiff_frameDeriv (F.contMDiff_toFun i) hh).continuous)
  have hΔD := hΔ hD.smooth
  have hΔΦ := hΔ hΦ
  have hk := contDiff_radialCutoff.continuous
  have hk' := contDiff_radialCutoff.continuous_deriv (by simp)
  have hqc := hq.continuous
  -- the difference from the Laplacian, and the whole integrand after integration by parts
  let E (x : Y) : ℝ := radialCutoff (D x / s ^ 2) * (6 - frameLaplacian F D x) +
    deriv radialCutoff (D x / s ^ 2) / s ^ 2 * (4 * D x - ∑ i, frameDeriv F.toFun i D x ^ 2)
  let T (x : Y) : ℝ := E x * reCoord (q x) -
    ⟪imQCLM fun i => frameDeriv F.toFun i Φ x, signature F.isFrame q x⟫
  have hE : Continuous E := by fun_prop
  have hΦq : Continuous fun x => ⟪imQCLM fun i => frameDeriv F.toFun i Φ x,
      signature F.isFrame q x⟫ :=
    (contMDiff_imQCLM (contMDiff_frameDeriv_pi F.isFrame hΦ)).continuous.inner
      (contMDiff_signature F.isFrame hq).continuous
  have h1 : ∫ x, (6 * radialCutoff (D x / s ^ 2) + 4 * (D x / s ^ 2) *
      deriv radialCutoff (D x / s ^ 2)) * reCoord (q x) ∂frameVolume F.toFun =
      ∫ x, T x ∂frameVolume F.toFun := by
    rw [integral_sub (hi (by fun_prop)) (hi hΦq), sub_eq_add_neg,
      ← integral_frameLaplacian_mul hΦ hq, ← integral_add (hi (by fun_prop)) (hi (by fun_prop))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hΦ2, E]
    ring
  have h2 (x : Y) (hx : s ^ 2 ≤ D x) : T x = 0 := by
    obtain ⟨h3, h4, -⟩ := radialCutoff_eq_zero ((one_le_div (by positivity)).2 hx)
    have h5 : (fun i => frameDeriv F.toFun i Φ x) = 0 := funext fun i => by simp [hΦ1, h3]
    simp [T, E, h3, h4, h5]
  have h3 (x : Y) (hx : D x < s ^ 2) : ‖T x‖ ≤ (2 + C) * (1 + a) * (K + A) * s := by
    have hxr : ((0 : ℝ) - 0) ^ 2 + D x < r ^ 2 := by
      simpa using hx.trans_le (pow_le_pow_left₀ hs.le hsr 2)
    have h4 := hD.gradient 0 x hxr
    have h5 := hD.laplace 0 x hxr
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h4 h5
    have h6 : √(D x) ≤ s := Real.sqrt_le_iff.2 ⟨hs.le, hx.le⟩
    have h7 : D x * √(D x) ≤ s ^ 2 * s := mul_le_mul hx.le h6 (Real.sqrt_nonneg _) (by positivity)
    have h8 : |E x| ≤ (1 + a) * C * s := by
      have h9 : |6 - frameLaplacian F D x| ≤ C * s := by
        rw [abs_sub_comm]
        exact h5.trans (mul_le_mul_of_nonneg_left h6 hC)
      have h10 : |4 * D x - ∑ i, frameDeriv F.toFun i D x ^ 2| ≤ C * (s ^ 2 * s) := by
        rw [abs_sub_comm]
        exact h4.trans (mul_le_mul_of_nonneg_left h7 hC)
      have h11 : |deriv radialCutoff (D x / s ^ 2) / s ^ 2| ≤ a / s ^ 2 := by
        rw [abs_div, abs_of_nonneg (sq_nonneg s)]
        exact div_le_div_of_nonneg_right (ha _) (sq_nonneg s)
      refine (abs_add_le _ _).trans ((add_le_add ((abs_mul _ _).trans_le (mul_le_mul
        (abs_radialCutoff_le _) h9 (abs_nonneg _) zero_le_one)) ((abs_mul _ _).trans_le (mul_le_mul
          h11 h10 (abs_nonneg _) (by positivity)))).trans_eq ?_)
      field_simp
    have h9 : |reCoord (q x)| ≤ A := by
      refine (abs_real_inner_le_norm (1 : ℍ[ℝ]) (q x)).trans ?_
      rw [norm_one, one_mul]
      exact hA x
    have h10 : ‖imQCLM fun i => frameDeriv F.toFun i Φ x‖ ≤ (2 + C) * s := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ← real_inner_self_eq_norm_sq, imQCLM_eq_mk,
        inner_mk, mul_zero, zero_add]
      refine (Finset.sum_le_sum fun i _ => ?_).trans
        (sum_frameDeriv_sq_le_of_isSquareDistance hD hC hs hsr hr hx)
      rw [hΦ1, ← sq, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        ((sq_le_one_iff_abs_le_one _).2 (abs_radialCutoff_le _))
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans (mul_le_mul h8 h9
      (norm_nonneg _) (by positivity))) ((norm_inner_le_norm _ _).trans (mul_le_mul h10 (hK x)
        (norm_nonneg _) (by positivity)))).trans ?_)
    have : 0 ≤ a * A * s := by positivity
    have : 0 ≤ A * s := by positivity
    have : 0 ≤ a * K * s * (2 + C) := by positivity
    nlinarith
  rw [h1, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_isSquareDistance hD hC hs hsr (by positivity) h2 h3).trans_eq (by ring)

/-- **The value at the centre of a square distance** is bounded by the mean on the scale `s`. -/
theorem reCoord_le_of_isSquareDistance (h0 : 0 ≤ reCoord (q x₀)) :
    c / 8 * reCoord (q x₀) ≤ (∫ x, radialCutoff (D x / s ^ 2) * reCoord (q x)
      ∂frameVolume F.toFun) / s ^ 3 + (2 + C) * (1 + a) * C * (K + A) * s := by
  have := isLocallyFiniteMeasure_frameVolume F.isFrame
  have hi {f : Y → ℝ} (hf : Continuous f) : Integrable f (frameVolume F.toFun) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hDc := hD.smooth.continuous
  have hk := contDiff_radialCutoff.continuous
  have hk' := contDiff_radialCutoff.continuous_deriv (by simp)
  have hqc := hq.continuous
  set N := (2 + C) * (1 + a) * C * (K + A)
  have hN : 0 ≤ N := by
    have := (norm_nonneg _).trans (hK x₀)
    have := (norm_nonneg _).trans (hA x₀)
    have := (abs_nonneg _).trans (ha 0)
    positivity
  -- the mean on the scale `exp τ`
  let J (τ : ℝ) : ℝ := ∫ x, (Real.exp τ ^ 3)⁻¹ * radialCutoff (D x / Real.exp τ ^ 2) *
    reCoord (q x) ∂frameVolume F.toFun
  have hJ (τ : ℝ) : J τ = (∫ x, radialCutoff (D x / Real.exp τ ^ 2) * reCoord (q x)
      ∂frameVolume F.toFun) / Real.exp τ ^ 3 := by
    simp only [J, mul_assoc]
    rw [integral_const_mul, inv_mul_eq_div]
  let g (τ : ℝ) (x : Y) : ℝ := (6 * radialCutoff (D x / Real.exp τ ^ 2) +
    4 * (D x / Real.exp τ ^ 2) * deriv radialCutoff (D x / Real.exp τ ^ 2)) * reCoord (q x)
  have hJ' (τ : ℝ) :
      HasDerivAt J (∫ x, -((Real.exp τ ^ 3)⁻¹ / 2) * g τ x ∂frameVolume F.toFun) τ := by
    refine hasDerivAt_integral_family F (f := fun τ x => (Real.exp τ ^ 3)⁻¹ *
      radialCutoff (D x / Real.exp τ ^ 2) * reCoord (q x))
      (f' := fun τ x => -((Real.exp τ ^ 3)⁻¹ / 2) * g τ x) (fun τ => by fun_prop) ?_
      (fun τ x => ?_) τ
    · simp only [g]
      fun_prop (disch := intros; positivity)
    · have h1 := (Real.hasDerivAt_exp τ).fun_pow 2
      have h2 := ((Real.hasDerivAt_exp τ).fun_pow 3).fun_inv (by positivity)
      have h3 := (contDiff_radialCutoff.differentiable (by simp) (D x / Real.exp τ ^ 2)).hasDerivAt
      refine ((h2.fun_mul (h3.comp τ ((hasDerivAt_const τ (D x)).fun_div h1
        (by positivity)))).mul_const (reCoord (q x))).congr_deriv ?_
      simp only [g, Function.comp_apply]
      field_simp
      ring
  have hJN (τ : ℝ) := (hJ' τ).add ((Real.hasDerivAt_exp τ).const_mul N)
  have hmono : MonotoneOn (J + fun τ => N * Real.exp τ) (Iic (Real.log r)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic _)
      (fun τ _ => (hJN τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hJN τ).differentiableAt.differentiableWithinAt) fun τ hτ => ?_
    rw [interior_Iic] at hτ
    rw [(hJN τ).deriv, integral_const_mul]
    have h1 := abs_integral_le_of_isSquareDistance hD hC (Real.exp_pos τ)
      ((Real.lt_log_iff_exp_lt (hs.trans_le hsr)).1 hτ).le hr ha hq hK hA
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 h1).2
      (by positivity : 0 ≤ (Real.exp τ ^ 3)⁻¹ / 2)
    have h3 : (Real.exp τ ^ 3)⁻¹ / 2 * (N * Real.exp τ ^ 4) = N * Real.exp τ / 2 := by field_simp
    have h4 : 0 ≤ N * Real.exp τ := by positivity
    simp only [g]
    linarith
  -- on a scale `σ` where the function is nearly its value at the centre
  have hk0 (x : ℝ) : 0 ≤ radialCutoff x := Real.smoothTransition.nonneg _
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hεs, hεu⟩ := exists_radius_nearly hD (u := fun _ x => reCoord (q x))
    (reCoord.contMDiff.comp (hq.comp contMDiff_snd)) hs
    (by positivity : 0 < η / (C + 1))
  set σ := ε / 2
  have hσ : 0 < σ := by positivity
  have hσs : σ ≤ s := (half_le_self hε.le).trans (hεs.trans (half_le_self hs.le))
  have h1 := hmono (a := Real.log σ) (b := Real.log s) (Real.log_le_log hσ (hσs.trans hsr))
    (Real.log_le_log hs hsr) (Real.log_le_log hσ hσs)
  simp only [Pi.add_apply, hJ, Real.exp_log hσ, Real.exp_log hs] at h1
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hout (x : Y) (hx : σ ^ 2 ≤ D x) : radialCutoff (D x / σ ^ 2) = 0 :=
    (radialCutoff_eq_zero ((one_le_div hσ2).2 hx)).1
  set M := ∫ x, radialCutoff (D x / σ ^ 2) ∂frameVolume F.toFun
  have hM1 : c / 8 * σ ^ 3 ≤ M := by
    have h2 := (ENNReal.ofReal_le_iff_le_toReal ((measure_mono (subset_univ _)).trans_lt
      isCompact_univ.measure_lt_top).ne).1 (hD.volume_ge 0 (by simpa using hs.le.trans hsr) (σ / 2)
        (half_pos hσ) ((half_le_self hσ.le).trans (hσs.trans hsr)))
    have h3 : ∫ x in {x | D x ≤ (σ / 2) ^ 2}, radialCutoff (D x / σ ^ 2) ∂frameVolume F.toFun =
        (frameVolume F.toFun {x | D x ≤ (σ / 2) ^ 2}).toReal := by
      rw [setIntegral_congr_fun (g := fun _ => (1 : ℝ))
        (isClosed_le hDc continuous_const).measurableSet fun x hx => ?_]
      · simp [Measure.real]
      · refine Real.smoothTransition.one_of_one_le ?_
        have : D x / σ ^ 2 ≤ 1 / 4 := by
          rw [div_le_iff₀ hσ2]
          exact le_of_le_of_eq hx (by ring)
        linarith
    exact le_trans (le_of_eq_of_le (by ring) h2) (h3.symm.trans_le
      (setIntegral_le_integral (hi (by fun_prop)) (.of_forall fun x => hk0 _)))
  have hM2 : M ≤ C * σ ^ 3 :=
    (le_abs_self M).trans ((norm_integral_le_of_isSquareDistance hD hC hσ (hσs.trans hsr)
      zero_le_one hout fun x _ => abs_radialCutoff_le _).trans_eq (one_mul _))
  have h2 : (reCoord (q x₀) - η / (C + 1)) * M ≤
      ∫ x, radialCutoff (D x / σ ^ 2) * reCoord (q x) ∂frameVolume F.toFun := by
    rw [mul_comm, ← integral_mul_const]
    refine integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun x => ?_
    rcases lt_or_ge (D x) (σ ^ 2) with hx | hx
    · exact mul_le_mul_of_nonneg_left (hεu 0 x (by simpa using hσ.le) hx.le) (hk0 _)
    · simp only [hout x hx, zero_mul, le_refl]
  have h3 : η / (C + 1) * M ≤ η * σ ^ 3 := by
    refine (mul_le_mul_of_nonneg_left hM2 (by positivity)).trans ?_
    rw [← mul_assoc, div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).2 ?_) (by positivity)
    linarith
  have h4 : c / 8 * reCoord (q x₀) - η ≤
      (∫ x, radialCutoff (D x / σ ^ 2) * reCoord (q x) ∂frameVolume F.toFun) / σ ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hM1 h0]
  have h5 : 0 ≤ N * σ := by positivity
  linarith

end Manifold.FrameHodge

end
