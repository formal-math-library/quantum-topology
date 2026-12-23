/-
The gauge of a solution in a tube near the vortex.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.NearProfile
import Canon.Lemmas.SeibergWitten.VortexLine.OuterGauge
import Canon.Lemmas.SeibergWitten.VortexLine.ProfileUnique

/-!
# The gauge near the vortex

On the discs of a tube a solution has a radial gauge in which the section is positive at `1`. If the
norm of the section is near that of the radial vortex, then the solution is near the vortex in this
gauge, and the connection along the line is bounded.

## Main definition

* `SeibergWitten.VortexLine.innerGauge`: the change of gauge.

## Main result

* `SeibergWitten.VortexLine.exists_forall_innerGauge`
-/

open Complex Set SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ K ρ d t : ℝ} {k : ℕ} {g : ℂ → ℝ} {P : ℂ → ℂ} {ν : ℝ → ℝ} {μ : ℝ → ℂ} {s : ℝ → ℂ → ℝ}
  {q α b : ℝ → ℂ → ℂ} {z : ℂ}

/-- The radial gauge in which the section is positive at `1`. -/
def innerGauge (q α : ℝ → ℂ → ℂ) (p : ℝ × ℂ) : ℂ :=
  exp (-(I * (rayIntegral q p.1 p.2 - rayIntegral q p.1 1 : ℝ))) * conj (α p.1 1) /
    ‖exp (-(I * (rayIntegral q p.1 p.2 - rayIntegral q p.1 1 : ℝ))) * conj (α p.1 1)‖

/-- The covariant derivative of the inner gauge. -/
private theorem norm_fderiv_innerGauge_le
    (hq : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => q p.1 p.2) {p | ‖p.2‖ < d})
    (hα : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => α p.1 p.2) {p | ‖p.2‖ < d}) (hd : 1 < d) (hz : ‖z‖ < d)
    (h0 : α t 1 ≠ 0) (v : ℝ × ℂ) (A : ℝ) :
    ‖fderiv ℝ (innerGauge q α) (t, z) v + I * A * innerGauge q α (t, z)‖ ≤
      ‖fderiv ℝ (fun p : ℝ × ℂ => α p.1 p.2) (t, 1) (v.1, 0) -
        I * (A - fderiv ℝ (fun p : ℝ × ℂ => rayIntegral q p.1 p.2) (t, z) v +
          fderiv ℝ (fun p : ℝ × ℂ => rayIntegral q p.1 p.2) (t, 1) (v.1, 0) : ℝ) * α t 1‖ /
            ‖α t 1‖ := by
  have hU : IsOpen {p : ℝ × ℂ | ‖p.2‖ < d} := isOpen_lt (by fun_prop) continuous_const
  have h1 : ((t, 1) : ℝ × ℂ) ∈ {p : ℝ × ℂ | ‖p.2‖ < d} := by simpa using hd
  have hχ {w : ℂ} (hw : ‖w‖ < d) : HasFDerivAt (fun p : ℝ × ℂ => rayIntegral q p.1 p.2) _ (t, w) :=
    (((contDiffOn_rayIntegral hq).contDiffAt (hU.mem_nhds hw)).differentiableAt
      (by simp)).hasFDerivAt
  have hα1 : HasFDerivAt (fun p : ℝ × ℂ => α p.1 p.2) _ (t, 1) :=
    ((hα.contDiffAt (hU.mem_nhds h1)).differentiableAt (by simp)).hasFDerivAt
  have hi : HasFDerivAt (fun p : ℝ × ℂ => (p.1, (1 : ℂ)))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod 0) (t, z) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_const _ _)
  have hα2 : HasFDerivAt (fun p : ℝ × ℂ => α p.1 1) _ (t, z) :=
    HasFDerivAt.comp (g := fun p : ℝ × ℂ => α p.1 p.2) (t, z) hα1 hi
  have h2 : HasFDerivAt (fun p : ℝ × ℂ => conj (α p.1 1)) _ (t, z) :=
    conjCLE.hasFDerivAt.comp (t, z) hα2
  have h3 : HasFDerivAt (fun p : ℝ × ℂ => rayIntegral q p.1 1) _ (t, z) :=
    HasFDerivAt.comp (g := fun p : ℝ × ℂ => rayIntegral q p.1 p.2) (t, z)
      (hχ (w := 1) (by simpa using hd)) hi
  have h4 : HasFDerivAt (fun p : ℝ × ℂ => exp (-(I * (rayIntegral q p.1 p.2 -
      rayIntegral q p.1 1 : ℝ)))) _ (t, z) :=
    ((ofRealCLM.hasFDerivAt.comp (t, z) ((hχ hz).sub h3)).const_mul I).neg.cexp
  have h5 : fderiv ℝ ((fun p : ℝ × ℂ => exp (-(I * (rayIntegral q p.1 p.2 -
        rayIntegral q p.1 1 : ℝ)))) * fun p => conj (α p.1 1)) (t, z) v + I * A *
          (exp (-(I * (rayIntegral q t z - rayIntegral q t 1 : ℝ))) * conj (α t 1)) =
      exp (-(I * (rayIntegral q t z - rayIntegral q t 1 : ℝ))) *
        conj (fderiv ℝ (fun p : ℝ × ℂ => α p.1 p.2) (t, 1) (v.1, 0) -
          I * (A - fderiv ℝ (fun p : ℝ × ℂ => rayIntegral q p.1 p.2) (t, z) v +
            fderiv ℝ (fun p : ℝ × ℂ => rayIntegral q p.1 p.2) (t, 1) (v.1, 0) : ℝ) * α t 1) := by
    rw [(h4.mul h2).fderiv]
    simp
    ring
  have h6 (x : ℝ) : ‖exp (-(I * x))‖ = 1 := by
    rw [← norm_exp_ofReal_mul_I (-x), ofReal_neg, neg_mul, mul_comm I]
  refine (norm_fderiv_phase_le (h4.mul h2).differentiableAt (mul_ne_zero (exp_ne_zero _)
    (by simpa using h0)) v A).trans_eq ((congrArg (‖·‖ / ‖exp (-(I * (rayIntegral q t z -
      rayIntegral q t 1 : ℝ))) * conj (α t 1)‖) h5).trans ?_)
  rw [norm_mul, norm_mul, h6, one_mul, one_mul, norm_conj, norm_conj]

/-- A connection without radial component has no integral along rays. -/
private theorem rayIntegral_sub {q₀ : ℂ → ℂ} (h : ∀ z, (conj z * q₀ z).re = 0) (q : ℝ → ℂ → ℂ) :
    rayIntegral (fun t z => q t z - q₀ z) = rayIntegral q := by
  funext t z
  refine intervalIntegral.integral_congr_ae (.of_forall fun r hr => ?_)
  rw [uIoc_of_le zero_le_one] at hr
  have h1 : (conj ((r : ℂ) * z) * q₀ (r * z)).re = r * (conj (q₀ (r * z)) * z).re := by
    simp
    ring
  rw [map_sub, sub_mul, sub_re, (mul_eq_zero.1 (h1.symm.trans (h _))).resolve_left hr.1.ne',
    sub_zero]

/-- The inner gauge changes the connection to nearly that of the radial vortex. -/
private theorem IsTubeSolution.norm_fderiv_innerGauge_plane_le
    (h : IsTubeSolution κ K ρ d ν μ s q α b) (hv : IsVortex κ (realConnection g) P)
    (hr : ∀ z, (conj z * realConnection g z).re = 0) (hd : 1 < d) (hz : ‖z‖ < d) (h0 : α t 1 ≠ 0)
    {C : ℝ} (hC : ∀ w, ‖w‖ < d → |κ * (‖P w‖ ^ 2 - ‖α t w‖ ^ 2 + ‖b t w‖ ^ 2 / ρ ^ 2)| ≤ C)
    (w : ℂ) :
    ‖fderiv ℝ (innerGauge q α) (t, z) (0, w) +
      I * (conj w * (q t z - realConnection g z)).re * innerGauge q α (t, z)‖ ≤ ‖w‖ * ‖z‖ * C := by
  have hq : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => q p.1 p.2 - realConnection g p.2)
      {p | ‖p.2‖ < d} := h.contDiffOn_connection.sub
    (hv.contDiff_connection.comp contDiff_snd).contDiffOn
  have h1 := sub_fderiv_rayIntegral (t := t) (q := fun t z => q t z - realConnection g z) hq hz w
  rw [rayIntegral_sub hr] at h1
  refine (norm_fderiv_innerGauge_le h.contDiffOn_connection h.contDiffOn_first hd hz h0 _
    _).trans ?_
  have h2 : |∫ r in (0 : ℝ)..1, r * (2 * (wirtinger (fun w => q t w - realConnection g w)
      (r * z)).im)| ≤ C := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun r hr => ?_).trans_eq
      (by rw [sub_zero, abs_one, mul_one])
    rw [uIoc_of_le zero_le_one] at hr
    have hw := norm_mul_lt (Ioc_subset_Icc_self hr) hz
    have h2 : DifferentiableAt ℝ (q t) (r * z) :=
      (((h.contDiffOn_connection.contDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (show (t, (r : ℂ) * z) ∈ {p : ℝ × ℂ | ‖p.2‖ < d} from hw))).differentiableAt
          (by simp)).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right t _)).differentiableAt
    have h3 := hv.contDiff_connection.differentiable (by simp) (r * z)
    have h4 : (fun w => q t w - realConnection g w) = fun w => q t w + -1 * realConnection g w :=
      funext fun w => by ring
    have h5 : 2 * (wirtinger (fun w => q t w - realConnection g w) (r * z)).im =
        κ * (‖P (r * z)‖ ^ 2 - ‖α t (r * z)‖ ^ 2 + ‖b t (r * z)‖ ^ 2 / ρ ^ 2) := by
      rw [h4, (wirtinger_add h2 (h3.const_mul _)).1, (wirtinger_const_mul _ h3).1, neg_one_mul,
        add_im, neg_im]
      linear_combination h.curvature_plane t _ hw - hv.curvature_eq (r * z)
    rw [norm_mul, h5, Real.norm_of_nonneg hr.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (hC _ hw)
  simp only [Prod.mk_zero_zero, map_zero, add_zero, zero_sub, norm_neg]
  rw [h1, norm_mul, norm_mul, norm_I, one_mul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 h0),
    norm_real, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine mul_le_mul ((abs_re_le_norm _).trans_eq ?_) h2 (abs_nonneg _) (by positivity)
  rw [norm_mul, norm_mul, norm_I, one_mul, norm_conj]

/-- The inner gauge makes the connection along the line bounded. -/
private theorem IsTubeSolution.norm_fderiv_innerGauge_line_le
    (h : IsTubeSolution κ K ρ d ν μ s q α b) (hκ : 0 ≤ κ) (hd : 1 < d) (hz : ‖z‖ < d)
    (h0 : α t 1 ≠ 0) {M : ℝ}
    (hM : ∀ w, ‖w‖ < d → ‖α t w‖ * ‖b t w‖ ≤ M ∧ |2 * (wirtinger (q t) w).im| ≤ M ∧
      ‖del (q t) (α t) w‖ + ‖dbar (q t) (α t) w‖ ≤ M) :
    ‖fderiv ℝ (innerGauge q α) (t, z) (1, flow (ν t) (μ t) z) +
      I * s t z * innerGauge q α (t, z)‖ ≤ (K + ‖flow (ν t) (μ t) 1‖ * M) / ‖α t 1‖ +
        (2 * κ * M * ‖z‖ + 2 * κ * M + ‖flow (ν t) (μ t) 1‖ * M) := by
  have h1 : ‖(1 : ℂ)‖ < d := by simpa using hd
  have hm : ((t, 1) : ℝ × ℂ) ∈ {p : ℝ × ℂ | ‖p.2‖ < d} := h1
  have hU : IsOpen {p : ℝ × ℂ | ‖p.2‖ < d} := isOpen_lt (by fun_prop) continuous_const
  have hα : DifferentiableAt ℝ (fun p : ℝ × ℂ => α p.1 p.2) (t, 1) :=
    (h.contDiffOn_first.contDiffAt (hU.mem_nhds hm)).differentiableAt (by simp)
  refine (norm_fderiv_innerGauge_le h.contDiffOn_connection h.contDiffOn_first hd hz h0 _
    _).trans ?_
  have h2 := h.abs_sub_fderiv_rayIntegral_le hκ hz fun w hw => (hM w hw).1
  have h3 := h.abs_sub_fderiv_rayIntegral_le hκ h1 fun w hw => (hM w hw).1
  have h4 := sub_fderiv_rayIntegral (t := t) h.contDiffOn_connection h1 (flow (ν t) (μ t) 1)
  set a : ℂ := flow (ν t) (μ t) 1 with ha
  set L := fderiv ℝ (fun p : ℝ × ℂ => rayIntegral q p.1 p.2) (t, 1) with hL
  set x := fderiv ℝ (fun p : ℝ × ℂ => rayIntegral q p.1 p.2) (t, z) (1, flow (ν t) (μ t) z) with hx
  have h5 : |(conj a * q t 1).re - L (0, a)| ≤ ‖a‖ * M := by
    have h6 : |∫ r in (0 : ℝ)..1, r * (2 * (wirtinger (q t) (r * 1)).im)| ≤ M := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun r hr => ?_).trans_eq
        (by rw [sub_zero, abs_one, mul_one])
      rw [uIoc_of_le zero_le_one] at hr
      rw [norm_mul, Real.norm_of_nonneg hr.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans
        (hM _ (norm_mul_lt (Ioc_subset_Icc_self hr) h1)).2.1
    rw [h4, abs_mul]
    refine mul_le_mul ((abs_re_le_norm _).trans_eq ?_) h6 (abs_nonneg _) (norm_nonneg _)
    rw [norm_mul, norm_mul, norm_I, norm_conj, norm_one, mul_one, mul_one]
  have h6 : L (1, 0) = L (1, a) - L (0, a) := by
    rw [← map_sub]
    simp
  have h7 : fderiv ℝ (fun p : ℝ × ℂ => α p.1 p.2) (t, 1) (1, 0) =
      I * s t 1 * α t 1 - I * del (q t) (b t) 1 -
        (along (q t) (α t) a 1 + I * (conj a * q t 1).re * α t 1) := by
    have h8 := h.deriv_first t 1 h1
    rw [← (fderiv_apply_pair hα _).2] at h8
    have h9 : fderiv ℝ (fun p : ℝ × ℂ => α p.1 p.2) (t, 1) (1, 0) =
        fderiv ℝ (fun p : ℝ × ℂ => α p.1 p.2) (t, 1) (1, a) -
          fderiv ℝ (fun p : ℝ × ℂ => α p.1 p.2) (t, 1) (0, a) := by
      rw [← map_sub]
      simp
    have h10 : (conj (q t 1) * a).re = (conj a * q t 1).re := by
      rw [← conj_re, map_mul, conj_conj, mul_comm]
    rw [h9, (fderiv_apply_pair hα a).1, along_eq, h10]
    linear_combination (-I) * h8 + (fderiv ℝ (fun p : ℝ × ℂ => α p.1 p.2) (t, 1) (1, a) -
      I * s t 1 * α t 1) * I_mul_I
  have h8 : fderiv ℝ (fun p : ℝ × ℂ => α p.1 p.2) (t, 1) (1, 0) -
      I * (s t z - x + L (1, 0) : ℝ) * α t 1 = -(I * del (q t) (b t) 1) - along (q t) (α t) a 1 -
        I * ((s t z - s t 0 - x) - (s t 1 - s t 0 - L (1, a)) +
          ((conj a * q t 1).re - L (0, a)) : ℝ) * α t 1 := by
    rw [h7, h6]
    push_cast
    ring
  have h9 : |(s t z - s t 0 - x) - (s t 1 - s t 0 - L (1, a)) +
      ((conj a * q t 1).re - L (0, a))| ≤ 2 * κ * M * ‖z‖ + 2 * κ * M + ‖a‖ * M := by
    rw [norm_one, mul_one] at h3
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h2 h3)) h5)
  have h10 : ‖along (q t) (α t) a 1‖ ≤ ‖a‖ * M :=
    (norm_along_le _ _ _ _).trans (mul_le_mul_of_nonneg_left (hM 1 h1).2.2 (norm_nonneg _))
  have h11 := norm_pos_iff.2 h0
  rw [h8, div_add' _ _ _ h11.ne']
  gcongr
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ h10)) ?_)
  · rw [norm_neg, norm_mul, norm_I, one_mul]
    exact (h.norm_second_deriv_le t 1 h1).1
  · rw [norm_mul, norm_mul, norm_I, one_mul, norm_real]
    exact mul_le_mul_of_nonneg_right h9 h11.le

/-- The norm of the inner gauge, and the value of the section at `1`. -/
theorem norm_innerGauge (h0 : α t 1 ≠ 0) :
    ‖innerGauge q α (t, z)‖ = 1 ∧ innerGauge q α (t, 1) * α t 1 = ‖α t 1‖ := by
  have h1 : (‖α t 1‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
  refine ⟨?_, ?_⟩
  · rw [innerGauge, norm_div, norm_real, norm_norm, div_self]
    simpa [exp_ne_zero] using h0
  · simp only [innerGauge, sub_self, ofReal_zero, mul_zero, neg_zero, exp_zero, one_mul, norm_conj]
    rw [div_mul_eq_mul_div, conj_mul', sq, mul_div_cancel_right₀ _ h1]

private theorem contDiffAt_innerGauge
    (hq : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => q p.1 p.2) {p | ‖p.2‖ < d})
    (hα : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => α p.1 p.2) {p | ‖p.2‖ < d}) (hd : 1 < d) (hz : ‖z‖ < d)
    (h0 : α t 1 ≠ 0) : ContDiffAt ℝ ∞ (innerGauge q α) (t, z) := by
  have hU : IsOpen {p : ℝ × ℂ | ‖p.2‖ < d} := isOpen_lt (by fun_prop) continuous_const
  have h1 : ((t, 1) : ℝ × ℂ) ∈ {p : ℝ × ℂ | ‖p.2‖ < d} := by simpa using hd
  have hi : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => (p.1, (1 : ℂ))) (t, z) :=
    contDiffAt_fst.prodMk contDiffAt_const
  have hχ {w : ℂ} (hw : ‖w‖ < d) : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => rayIntegral q p.1 p.2) (t, w) :=
    (contDiffOn_rayIntegral hq).contDiffAt (hU.mem_nhds hw)
  refine contDiffAt_phase (ContDiffAt.mul ?_ (conjCLE.contDiff.contDiffAt.comp (t, z)
    (ContDiffAt.comp (g := fun p : ℝ × ℂ => α p.1 p.2) (t, z)
      (hα.contDiffAt (hU.mem_nhds h1)) hi))) (mul_ne_zero (exp_ne_zero _) (by simpa using h0))
  exact (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp (t, z) ((hχ hz).sub
    (ContDiffAt.comp (g := fun p : ℝ × ℂ => rayIntegral q p.1 p.2) (t, z)
      (hχ (by simpa using hd)) hi)))).neg.cexp

/-- The fields of a solution are bounded. -/
theorem IsTubeSolution.exists_bound (h : IsTubeSolution κ K ρ d ν μ s q α b) (hκ : 0 ≤ κ)
    (hK : 0 ≤ K) (hρ : 1 ≤ ρ) (hz : ‖z‖ < d) (hα : ‖α t z‖ ≤ 2) : ‖b t z‖ ^ 2 ≤ K * (1 + K) ∧
      ‖α t z‖ * ‖b t z‖ ≤ (1 + κ) * (5 + 2 * (K * (1 + K))) ∧
      |2 * (wirtinger (q t) z).im| ≤ (1 + κ) * (5 + 2 * (K * (1 + K))) ∧
      ‖del (q t) (α t) z‖ + ‖dbar (q t) (α t) z‖ ≤ (1 + κ) * (5 + 2 * (K * (1 + K))) := by
  have h1 : K / ρ ^ 2 ≤ K := div_le_self hK (one_le_pow₀ hρ)
  have h2 : K / ρ ≤ K := div_le_self hK hρ
  have h3 : K * (1 - ‖α t z‖ ^ 2 + K / ρ ^ 2) ≤ K * (1 + K) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖α t z‖]) hK
  have h4 := h.norm_second_sq_le t z hz
  have h5 := h.norm_del_first_sq_le t z hz
  have h6 := h.norm_dbar_first_le t z hz
  have h7 : ‖b t z‖ ^ 2 / ρ ^ 2 ≤ ‖b t z‖ ^ 2 := div_le_self (sq_nonneg _) (one_le_pow₀ hρ)
  have h8 : 0 ≤ ‖b t z‖ ^ 2 / ρ ^ 2 := by positivity
  have h9 : 0 ≤ κ * (K * (1 + K)) := by positivity
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hα (norm_nonneg (b t z)), sq_nonneg (‖b t z‖ - 1)]
  · rw [h.curvature_plane t z hz, abs_mul, abs_of_nonneg hκ]
    have h10 : |1 - ‖α t z‖ ^ 2 + ‖b t z‖ ^ 2 / ρ ^ 2| ≤ 5 + 2 * (K * (1 + K)) := by
      have h11 := pow_le_pow_left₀ (norm_nonneg _) hα 2
      rw [abs_le]
      constructor <;> linarith [sq_nonneg ‖α t z‖]
    linarith [mul_le_mul_of_nonneg_left h10 hκ]
  · linarith [sq_nonneg (‖del (q t) (α t) z‖ - 1), sq_nonneg K]

/-- **The inner gauge** of a solution with nearly the norm of the radial vortex. -/
theorem exists_forall_innerGauge (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
    (hv : IsVortex κ (realConnection g) P) (hP : ∀ z, P z = z ^ k * Real.exp (g z)) (hK : 0 ≤ K)
    {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) : ∃ ε ρ₀ C : ℝ, 0 < ε ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ d ν μ s q α b,
      2 * R + 6 ≤ d → IsTubeSolution κ K ρ d ν μ s q α b →
        (∀ t z, ‖z‖ < d → |‖α t z‖ - ‖P z‖| ≤ ε) → ∀ t, α t 1 ≠ 0 ∧ ∀ z, ‖z‖ ≤ R →
          ‖innerGauge q α (t, z) * α t z - P z‖ ≤ δ ∧
            IsVortexGauge g ν μ s q δ (C * (1 + ‖ν t‖ + ‖μ t‖)) (innerGauge q α) t z := by
  have hr := re_conj_mul_realConnection hκ hg (funext hP ▸ hv)
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_norm_sub_pow_mul_exp_le hg k (zero_le_one.trans hR) hδ
  have hP1 : 0 < ‖P 1‖ := by
    rw [hP, one_pow, one_mul, norm_pos_iff]
    exact ofReal_ne_zero.2 (Real.exp_ne_zero _)
  set σ : ℝ := min δ (ε₁ / 8) / (κ * (2 * R + 5)) with hσ
  have hσ0 : 0 < σ := by positivity
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → 1 ≤ ρ ∧ K / ρ ≤ ε₁ / 2 ∧
      K * (1 + K) / ρ ^ 2 ≤ σ / 2 := by
    refine Filter.eventually_atTop.1 ((Filter.eventually_ge_atTop 1).and (.and ?_ ?_))
    · exact (tendsto_const_nhds.div_atTop Filter.tendsto_id).eventually_le_const (by positivity)
    · exact (tendsto_const_nhds.div_atTop
        (Filter.tendsto_pow_atTop two_ne_zero)).eventually_le_const (by positivity)
  set M : ℝ := (1 + κ) * (5 + 2 * (K * (1 + K))) with hM
  refine ⟨min (min 1 ε₁) (min (‖P 1‖ / 2) (σ / 6)), ρ₀,
    (K + M) / (‖P 1‖ / 2) + (2 * κ * M * (2 * R + 5) + 2 * κ * M + M), by positivity,
      fun ρ hρ d ν μ s q α b hd h hα t => ?_⟩
  obtain ⟨hρ1, hρ2, hρ3⟩ := hρ₀ ρ hρ
  have hα2 {z : ℂ} (hz : ‖z‖ < d) : ‖α t z‖ ≤ 2 := by
    have h1 := (abs_le.1 (hα t z hz)).2
    have h2 : min (min 1 ε₁) (min (‖P 1‖ / 2) (σ / 6)) ≤ 1 :=
      (min_le_left _ _).trans (min_le_left _ _)
    linarith [hv.norm_le_one z]
  have hb {z : ℂ} (hz : ‖z‖ < d) := h.exists_bound hκ.le hK hρ1 hz (hα2 hz)
  have hd1 : 1 < d := by linarith
  have h01 : ‖P 1‖ / 2 ≤ ‖α t 1‖ := by
    have h1 := (abs_le.1 (hα t 1 (by simpa using hd1))).1
    have h2 : min (min 1 ε₁) (min (‖P 1‖ / 2) (σ / 6)) ≤ ‖P 1‖ / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h0 : α t 1 ≠ 0 := norm_pos_iff.1 ((half_pos hP1).trans_le h01)
  have hM0 : 0 ≤ M := by positivity
  have hflow : ‖flow (ν t) (μ t) 1‖ ≤ ‖ν t‖ + ‖μ t‖ := by
    simpa using norm_flow_le_mul_norm (ν t) (μ t) 1
  have hF (w : ℂ) (hw : ‖w‖ < d) : |κ * (‖P w‖ ^ 2 - ‖α t w‖ ^ 2 +
      ‖b t w‖ ^ 2 / ρ ^ 2)| ≤ κ * σ := by
    rw [abs_mul, abs_of_pos hκ]
    refine mul_le_mul_of_nonneg_left ?_ hκ.le
    have h1 : |‖P w‖ ^ 2 - ‖α t w‖ ^ 2| ≤ σ / 2 := by
      have h2 : |‖α t w‖ - ‖P w‖| ≤ σ / 6 :=
        (hα t w hw).trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [abs_sub_comm, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [hv.norm_le_one w, hα2 hw, abs_nonneg (‖α t w‖ - ‖P w‖)]
    have h2 : ‖b t w‖ ^ 2 / ρ ^ 2 ≤ K * (1 + K) / ρ ^ 2 := by
      gcongr
      exact (hb hw).1
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ ‖b t w‖ ^ 2 / ρ ^ 2 by positivity)]
    linarith
  have key {z : ℂ} (hz : ‖z‖ < 2 * R + 5) : IsVortexGauge g ν μ s q (min δ (ε₁ / 8))
      (((K + M) / (‖P 1‖ / 2) + (2 * κ * M * (2 * R + 5) + 2 * κ * M + M)) *
        (1 + ‖ν t‖ + ‖μ t‖)) (innerGauge q α) t z := by
    have hz' : ‖z‖ < d := by linarith
    refine ⟨contDiffAt_innerGauge h.contDiffOn_connection h.contDiffOn_first hd1 hz' h0,
      (norm_innerGauge h0).1, fun w hw =>
        (h.norm_fderiv_innerGauge_plane_le hv hr hd1 hz' h0 hF w).trans ?_,
          (h.norm_fderiv_innerGauge_line_le (M := M) hκ.le hd1 hz' h0 fun w hw =>
            (hb hw).2).trans ((add_le_add ?_ ?_).trans_eq (add_mul _ _ _).symm)⟩
    · have h1 : κ * σ = min δ (ε₁ / 8) / (2 * R + 5) := by
        rw [hσ]
        field_simp
      rw [hw, one_mul, h1, mul_div_assoc', div_le_iff₀ (by linarith), mul_comm]
      exact mul_le_mul_of_nonneg_left hz.le (by positivity)
    · have h1 := mul_le_mul_of_nonneg_right hflow hM0
      have h2 : 0 ≤ K * (‖ν t‖ + ‖μ t‖) := by positivity
      rw [div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) (by linarith) (half_pos hP1) h01
    · have h1 := mul_le_mul_of_nonneg_right hflow hM0
      have h2 : 2 * κ * M * ‖z‖ ≤ 2 * κ * M * (2 * R + 5) :=
        mul_le_mul_of_nonneg_left hz.le (by positivity)
      have h3 : 0 ≤ (2 * κ * M * (2 * R + 5) + 2 * κ * M) * (‖ν t‖ + ‖μ t‖) := by positivity
      linarith
  refine ⟨h0, fun z hz => ⟨?_, (key (by linarith)).mono (min_le_left _ _) le_rfl⟩⟩
  have hj (z : ℂ) : ContDiffAt ℝ ∞ (fun w => (t, w)) z := contDiffAt_const.prodMk contDiffAt_id
  have hi {z : ℂ} (hz : ‖z‖ < 2 * R + 5) : ContDiffAt ℝ ∞ (fun w => innerGauge q α (t, w)) z :=
    (key hz).contDiffAt.comp z (hj z)
  have hαt {z : ℂ} (hz : ‖z‖ < 2 * R + 5) : ContDiffAt ℝ ∞ (α t) z :=
    ContDiffAt.comp (g := fun p : ℝ × ℂ => α p.1 p.2) z (h.contDiffOn_first.contDiffAt
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (show (t, z) ∈ {p : ℝ × ℂ | ‖p.2‖ < d}
        from hz.trans (by linarith)))) (hj z)
  rw [hP z]
  refine h₁ (fun z => innerGauge q α (t, z) * α t z) (fun z hz => ?_) (fun z hz => ⟨?_, ?_⟩) ?_ z hz
  · exact ((hi (mem_ball_zero_iff.1 hz)).mul (hαt (mem_ball_zero_iff.1 hz))).contDiffWithinAt
  · have h1 := (key hz).norm_wirtingerBar_add_le
    have h2 : dbar (realConnection g) (fun z => innerGauge q α (t, z) * α t z) z =
        innerGauge q α (t, z) * dbar (q t) (α t) z + (2 * wirtingerBar (fun w =>
          innerGauge q α (t, w)) z + I * (q t z - realConnection g z) *
            innerGauge q α (t, z)) * α t z := by
      rw [dbar, (wirtinger_mul ((hi hz).differentiableAt (by simp))
        ((hαt hz).differentiableAt (by simp))).2, dbar]
      ring
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, (norm_innerGauge h0).1, one_mul]
    have h3 := (h.norm_dbar_first_le t z (by linarith)).trans hρ2
    have h4 := mul_le_mul h1 (hα2 (z := z) (by linarith)) (norm_nonneg _) (by positivity)
    linarith [min_le_right δ (ε₁ / 8)]
  · have h1 := hα t z (by linarith)
    rw [hP, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    rw [norm_mul, (norm_innerGauge h0).1, one_mul]
    exact h1.trans ((min_le_left _ _).trans (min_le_right _ _))
  · rw [(norm_innerGauge (z := 1) h0).2, norm_real, norm_norm]

end SeibergWitten.VortexLine
