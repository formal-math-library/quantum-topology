/-
The zeros of a vortex on the plane and the integral of its curvature.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.DbarOnto
import Canon.Lemmas.SeibergWitten.PlaneVortex.Entire
import Canon.Lemmas.SeibergWitten.PlaneVortex.Gradient
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Green
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The zeros of a vortex

A vortex on the plane is a polynomial times the exponential of a smooth function.  The integral of
its curvature is the number of its zeros times `2π`.

## Main result

* `SeibergWitten.PlaneVortex.IsVortex.exists_eq_mul_exp`: **zeros and curvature.**
-/

open Complex Set Filter Metric MeasureTheory StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {q α u : ℂ → ℂ} {P : Polynomial ℂ}

/-- The Wirtinger derivatives of an exponential. -/
theorem wirtinger_exp {z : ℂ} (hu : DifferentiableAt ℝ u z) :
    wirtinger (fun w => exp (u w)) z = exp (u z) * wirtinger u z ∧
      wirtingerBar (fun w => exp (u w)) z = exp (u z) * wirtingerBar u z := by
  have he := wirtinger_of_differentiableAt (f := exp) (z := u z) differentiable_exp.differentiableAt
  have h := wirtinger_comp (f := exp)
    ((differentiable_exp (𝕜 := ℂ)).differentiableAt.restrictScalars ℝ) hu
  rw [he.1, he.2, zero_mul, zero_mul, add_zero, add_zero, Complex.deriv_exp] at h
  exact h

/-- A vortex is bounded below far out. -/
private theorem exists_lt_norm (h : IsVortex κ q α) (hκ : 0 < κ) :
    ∃ R : ℝ, ∀ z, R < ‖z‖ → 1 / 2 < ‖α z‖ := by
  have h2 := (h.tendsto_norm hκ).eventually (lt_mem_nhds one_half_lt_one)
  rw [← cobounded_eq_cocompact] at h2
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 h2
  exact ⟨R, fun z hz => hR (by simpa using hz)⟩

/-- A vortex is a polynomial times an exponential. -/
private theorem exists_eq_eval_mul (h : IsVortex κ q α) (hκ : 0 < κ) :
    ∃ (P : Polynomial ℂ) (u : ℂ → ℂ), P.Monic ∧ ContDiff ℝ ∞ u ∧
      (∀ z, α z = P.eval z * exp (u z)) ∧ ∀ z, 2 * wirtingerBar u z = I * q z := by
  obtain ⟨w, hw, hw'⟩ := exists_contDiff_wirtingerBar_eq (σ := fun z => I * q z / 2)
    ((contDiff_const.mul h.contDiff_connection).div_const 2)
  have hα : Differentiable ℝ α := h.contDiff_section.differentiable (by simp)
  have hw1 : Differentiable ℝ w := hw.differentiable (by simp)
  have h1 : Differentiable ℂ fun z => α z * exp (-w z) := fun z => by
    have hw2 : DifferentiableAt ℝ (fun z => -w z) z := (hw1 z).neg
    refine differentiableAt_of_wirtingerBar_eq_zero ((hα z).mul hw2.cexp) ?_
    have h2 := (wirtinger_const_mul (-1) (hw1 z)).2
    simp only [neg_one_mul] at h2
    rw [(wirtinger_mul (hα z) hw2.cexp).2, (wirtinger_exp hw2).2, h2, hw']
    have h3 := h.dbar_eq_zero z
    rw [dbar] at h3
    linear_combination exp (-w z) / 2 * h3
  obtain ⟨R, hR⟩ := exists_lt_norm h hκ
  obtain ⟨P, g, hP, hg, h2⟩ := exists_eq_eval_mul_exp h1
    fun z hz => mul_ne_zero (norm_pos_iff.1 (one_half_pos.trans (hR z hz))) (exp_ne_zero _)
  refine ⟨P, fun z => g z + w z, hP, (hg.contDiff.restrict_scalars ℝ).add hw, fun z => ?_,
    fun z => ?_⟩
  · rw [exp_add, ← mul_assoc, ← h2, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  · rw [(wirtinger_add ((hg z).restrictScalars ℝ) (hw1 z)).2,
      (wirtinger_of_differentiableAt (hg z)).2, hw']
    ring

/-- The formula of Cauchy and Pompeiu at a point. -/
private theorem integral_wirtingerBar_div_sub {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (a : ℂ) :
    ∫ z, wirtingerBar φ z / (z - a) = -Real.pi * φ a := by
  have h1 (z : ℂ) : wirtingerBar (fun w => φ (w + a)) z = wirtingerBar φ (z + a) := by
    rw [wirtingerBar, wirtingerBar, fderiv_comp_add_right]
  have h2 := integral_wirtingerBar_div (φ := fun w => φ (w + a))
    (hφ.comp (contDiff_id.add contDiff_const)) (hc.comp_homeomorph (Homeomorph.addRight a))
  rw [zero_add] at h2
  rw [← h2, ← integral_add_right_eq_self _ a]
  simp only [h1, add_sub_cancel_right]

/-- **The logarithmic derivative of a polynomial** has a pole at each root. -/
theorem integral_derivative_div_mul {Y : ℂ → ℂ} (hP : P ≠ 0) (hY : ContDiff ℝ ∞ Y)
    (hc : HasCompactSupport Y) (h0 : ∀ z, P.eval z = 0 → z ∉ tsupport (wirtingerBar Y)) :
    ∫ z, P.derivative.eval z / P.eval z * wirtingerBar Y z = -Real.pi * (P.roots.map Y).sum := by
  have h2 (z : ℂ) : P.derivative.eval z / P.eval z * wirtingerBar Y z =
      ∑ a ∈ P.roots.toFinset, P.roots.count a * (wirtingerBar Y z / (z - a)) := by
    by_cases hz : P.eval z = 0
    · have h3 : wirtingerBar Y z = 0 := image_eq_zero_of_notMem_tsupport (h0 z hz)
      simp [h3]
    · rw [(IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hz,
        Finset.sum_multiset_map_count, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by rw [nsmul_eq_mul]; ring
  have h4 (a : ℂ) (ha : a ∈ P.roots.toFinset) : Integrable fun z => wirtingerBar Y z / (z - a) := by
    have h5 : ContinuousOn (fun z => (z - a)⁻¹) {a}ᶜ :=
      (continuous_id.sub continuous_const).continuousOn.inv₀ fun z hz => sub_ne_zero.2 hz
    have h6 : P.eval a = 0 := (Polynomial.mem_roots hP).1 (Multiset.mem_toFinset.1 ha)
    refine (integrable_mul_of_tsupport_subset isOpen_compl_singleton h5
      (contDiff_wirtinger hY).2.continuous (hasCompactSupport_wirtinger hc).2
        fun z hz hza => h0 a h6 (hza ▸ hz)).congr (.of_forall fun z => ?_)
    exact inv_mul_eq_div _ _
  simp only [h2]
  rw [integral_finsetSum _ fun a ha => (h4 a ha).const_mul _, Finset.sum_multiset_map_count,
    Finset.mul_sum]
  simp only [integral_const_mul, integral_wirtingerBar_div_sub (hY.of_le (by simp)) hc,
    nsmul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The integral of the curvature against a cut-off function. -/
private theorem integral_curvature_mul (h : IsVortex κ q α) (hP : P ≠ 0) (hu : ContDiff ℝ ∞ u)
    (hα : ∀ z, α z = P.eval z * exp (u z)) (hq : ∀ z, 2 * wirtingerBar u z = I * q z) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (h0 : ∀ z, P.eval z = 0 → z ∉ tsupport (wirtingerBar fun w => (χ w : ℂ)))
    (h1 : ∀ z, P.eval z = 0 → χ z = 1) :
    ∫ z, κ * (1 - ‖α z‖ ^ 2) * χ z = 2 * Real.pi * P.natDegree +
      (∫ z, del q α z / α z * wirtingerBar (fun w => (χ w : ℂ)) z).re := by
  set X : ℂ → ℂ := fun w => (χ w : ℂ)
  have hX : ContDiff ℝ ∞ X := ofRealCLM.contDiff.comp hχ
  have hXc : HasCompactSupport X := hc.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero
  have hX1 : Differentiable ℝ X := hX.differentiable (by simp)
  have hu1 : Differentiable ℝ u := hu.differentiable (by simp)
  have hq1 : Differentiable ℝ q := h.contDiff_connection.differentiable (by simp)
  have hXb := (hasCompactSupport_wirtinger hXc).2
  have i1 {f : ℂ → ℂ} (hf : Continuous f) : Integrable fun z => f z * wirtinger X z :=
    (hf.mul (contDiff_wirtinger hX).1.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_wirtinger hXc).1.mul_left
  have i2 {f : ℂ → ℂ} (hf : Continuous f) : Integrable fun z => f z * wirtingerBar X z :=
    (hf.mul (contDiff_wirtinger hX).2.continuous).integrable_of_hasCompactSupport hXb.mul_left
  have i3 : Integrable fun z => wirtinger q z * X z :=
    ((contDiff_wirtinger h.contDiff_connection).1.continuous.mul
      hX.continuous).integrable_of_hasCompactSupport hXc.mul_left
  have hb : Continuous fun z => conj (wirtingerBar u z) :=
    continuous_conj.comp (contDiff_wirtinger hu).2.continuous
  -- the integral of the curvature is four times the real part of the first integral
  have e1 : ∫ z, κ * (1 - ‖α z‖ ^ 2) * χ z = 2 * (∫ z, wirtinger q z * X z).im := by
    rw [← imCLM_apply, ← imCLM.integral_comp_comm i3, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [← h.curvature_eq, imCLM_apply, X, im_mul_ofReal]
    ring
  have e2 : ∫ z, wirtinger q z * X z = 2 * I * ∫ z, wirtingerBar u z * wirtinger X z := by
    have h2 := (integral_wirtinger_eq_zero ((h.contDiff_connection.mul hX).of_le (by simp))
      hXc.mul_left).1
    simp only [(wirtinger_mul (hq1 _) (hX1 _)).1] at h2
    rw [integral_add i3 (i1 h.contDiff_connection.continuous)] at h2
    rw [eq_neg_of_add_eq_zero_left h2, ← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    linear_combination (-I * wirtinger X z) * hq z - q z * wirtinger X z * I_mul_I
  have e3 : ∫ z, wirtinger u z * wirtingerBar X z = ∫ z, wirtingerBar u z * wirtinger X z := by
    have h2 := integral_wirtinger_mul_sub_eq_zero isOpen_univ (hu.of_le (by simp)).contDiffOn
      (hX.of_le (by simp)) hXc (subset_univ _)
    rwa [integral_sub (i2 (contDiff_wirtinger hu).1.continuous)
      (i1 (contDiff_wirtinger hu).2.continuous), sub_eq_zero] at h2
  have e4 : ∫ z, conj (wirtingerBar u z) * wirtingerBar X z =
      conj (∫ z, wirtingerBar u z * wirtinger X z) := by
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have h2 := (wirtinger_conj (hX1 z)).2
    simp only [X, conj_ofReal] at h2
    simp only [map_mul, X, h2]
  have e5 : (∫ z, wirtinger u z * wirtingerBar X z) +
      (∫ z, conj (wirtingerBar u z) * wirtingerBar X z) + -Real.pi * P.natDegree =
        (∫ z, del q α z / α z * wirtingerBar X z) / 2 := by
    have i4 : Integrable fun z => P.derivative.eval z / P.eval z * wirtingerBar X z :=
      integrable_mul_of_tsupport_subset (isOpen_ne_fun P.continuous continuous_const)
        (P.derivative.continuous.continuousOn.div P.continuous.continuousOn fun z hz => hz)
          (contDiff_wirtinger hX).2.continuous hXb fun z hz hz0 => h0 z hz0 hz
    have i5 : Integrable fun z =>
        wirtinger u z * wirtingerBar X z + conj (wirtingerBar u z) * wirtingerBar X z :=
      (i2 (contDiff_wirtinger hu).1.continuous).add (i2 hb)
    have h2 : (P.roots.map X).sum = P.natDegree := by
      rw [Multiset.map_congr rfl fun a ha => show X a = 1 by
        simp [X, h1 a ((Polynomial.mem_roots hP).1 ha)], Multiset.map_const',
        Multiset.sum_replicate, nsmul_one, (IsAlgClosed.splits P).natDegree_eq_card_roots]
    rw [← h2, ← integral_derivative_div_mul hP hX hXc h0,
      ← integral_add (i2 (contDiff_wirtinger hu).1.continuous) (i2 hb), ← integral_add i5 i4,
      ← integral_div]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : P.eval z = 0
    · have h2 : wirtingerBar X z = 0 := image_eq_zero_of_notMem_tsupport (h0 z hz)
      simp [h2]
    · have h2 : wirtinger α z = P.derivative.eval z * exp (u z) +
          P.eval z * (exp (u z) * wirtinger u z) := by
        rw [funext hα, (wirtinger_mul (P.differentiable.restrictScalars ℝ z) (hu1 z).cexp).1,
          (wirtinger_exp (hu1 z)).1, (wirtinger_of_differentiableAt P.differentiableAt).1,
          Polynomial.deriv]
      have h3 := congrArg conj (hq z)
      rw [map_mul, map_mul, conj_I, Complex.conj_ofNat] at h3
      have h4 : exp (u z) ≠ 0 := exp_ne_zero _
      beta_reduce
      rw [del, h2, hα]
      field_simp
      linear_combination P.eval z * wirtingerBar X z * h3
  rw [e1, e2]
  rw [e3, e4] at e5
  have e6 := congrArg re e5
  simp only [add_re, conj_re, neg_mul, neg_re, re_ofReal_mul, natCast_re, div_ofNat_re] at e6
  have e7 (A : ℂ) : (2 * I * A).im = 2 * A.re := by simp
  rw [e7]
  linarith

private theorem inv_mul_mem_ball {r : ℝ} {z : ℂ} (hz : ‖z‖ < r) :
    (r : ℂ)⁻¹ * z ∈ ball (0 : ℂ) 1 := by
  have hr : 0 < r := (norm_nonneg z).trans_lt hz
  rw [mem_ball_zero_iff, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hr.le, inv_mul_eq_div]
  exact (div_lt_one hr).2 hz

/-- A stretched cut-off function is constant on a large disc. -/
private theorem wirtingerBar_stretched {X : ℂ → ℂ} (h1 : ∀ z ∈ ball (0 : ℂ) 1, X z = 1) {r : ℝ}
    {z : ℂ} (hz : ‖z‖ < r) : wirtingerBar (fun w => X ((r : ℂ)⁻¹ * w)) z = 0 := by
  have h2 : (fun w => X ((r : ℂ)⁻¹ * w)) =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
    exact h1 _ (inv_mul_mem_ball (mem_ball_zero_iff.1 hw))
  rw [(wirtinger_congr h2).2, wirtingerBar]
  simp

/-- The flux through large circles tends to zero. -/
private theorem exists_norm_integral_le (h : IsVortex κ q α) (hκ : 0 < κ) {X : ℂ → ℂ}
    (hX : ContDiff ℝ ∞ X) (hc : HasCompactSupport X) (h1 : ∀ z ∈ ball (0 : ℂ) 1, X z = 1) :
    ∃ C R : ℝ, ∀ r, R ≤ r →
      ‖∫ z, del q α z / α z * wirtingerBar (fun w => X ((r : ℂ)⁻¹ * w)) z‖ ≤ C * r⁻¹ := by
  have hXb := (contDiff_wirtinger hX).2
  have hXc := (hasCompactSupport_wirtinger hc).2
  obtain ⟨C₁, hC₁⟩ := hXc.exists_bound_of_continuous hXb.continuous
  obtain ⟨C₂, hC₂⟩ := (hasCompactSupport_wirtinger hXc).1.exists_bound_of_continuous
    (contDiff_wirtinger hXb).1.continuous
  obtain ⟨C₃, hC₃⟩ := h.exists_norm_del_le hκ
  obtain ⟨R, hR⟩ := exists_lt_norm h hκ
  refine ⟨(2 * C₂ + 2 * C₃ * C₁) * ∫ z, (1 - ‖α z‖ ^ 2), max 1 (R + 1), fun r hr => ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hrR : R < r := (lt_add_one R).trans_le ((le_max_right _ _).trans hr)
  set c : ℂ := (r : ℂ)⁻¹ with hcr
  have hcn : ‖c‖ = r⁻¹ := by rw [hcr, norm_inv, norm_real, Real.norm_of_nonneg hr0.le]
  have hc0 : c ≠ 0 := inv_ne_zero (ofReal_ne_zero.2 hr0.ne')
  have hw (z : ℂ) : HasDerivAt (fun w => c * w) c z := by simpa using (hasDerivAt_id z).const_mul c
  have hws : ContDiff ℝ ∞ fun w : ℂ => c * w := contDiff_const.mul contDiff_id
  set Y := wirtingerBar fun w => X (c * w) with hY
  have hYz (z : ℂ) : Y z = conj c * wirtingerBar X (c * z) := by
    have h2 := (wirtinger_comp_holomorphic (u := X) (hX.differentiable (by simp) _)
      (hw z).differentiableAt).2
    rw [(hw z).deriv, mul_comm] at h2
    exact h2
  have hYz' (z : ℂ) : wirtinger Y z = conj c * (c * wirtinger (wirtingerBar X) (c * z)) := by
    have h2 := (wirtinger_comp_holomorphic (u := wirtingerBar X)
      (hXb.differentiable (by simp) _) (hw z).differentiableAt).1
    rw [(hw z).deriv, mul_comm] at h2
    exact (congrArg (fun f => wirtinger f z) (funext hYz)).trans
      ((wirtinger_const_mul _ ((hXb.comp hws).differentiable (by simp) z)).1.trans (congrArg _ h2))
  have hYs : ContDiff ℝ ∞ Y := (contDiff_wirtinger (hX.comp hws)).2
  have hYc : HasCompactSupport Y :=
    (hasCompactSupport_wirtinger (hc.comp_homeomorph (Homeomorph.mulLeft₀ c hc0))).2
  have hY0 {z : ℂ} (hz : ‖z‖ < r) : Y z = 0 := wirtingerBar_stretched h1 hz
  have hα0 {z : ℂ} (hz : r ≤ ‖z‖) : 1 / 2 < ‖α z‖ := hR z (hrR.trans_le hz)
  have hα := h.contDiff_section
  have hα1 := hα.differentiable (by simp)
  have hρ : ContDiff ℝ ∞ fun w => α w * conj (α w) - 1 :=
    (hα.mul (conjCLE.contDiff.comp hα)).sub contDiff_const
  set f : ℂ → ℂ := fun w => (α w * conj (α w) - 1) * Y w with hf
  have hfs : ContDiff ℝ ∞ f := hρ.mul hYs
  have hfc : HasCompactSupport f := hYc.mul_left
  have hi : Integrable fun z => del q α z / α z * Y z := by
    refine integrable_mul_of_tsupport_subset (isOpen_ne_fun hα.continuous continuous_const)
      ((contDiff_del h.contDiff_connection hα).1.continuous.continuousOn.div
        hα.continuous.continuousOn fun z hz => hz) hYs.continuous hYc fun z hz => ?_
    have h2 : r ≤ ‖z‖ := closure_minimal (s := Function.support Y) (t := {z | r ≤ ‖z‖})
      (fun w hw => not_lt.1 fun hw' => hw (hY0 hw'))
        (isClosed_le continuous_const continuous_norm) hz
    exact norm_pos_iff.1 (one_half_pos.trans (hα0 h2))
  have hpt (z : ℂ) : del q α z / α z * Y z - 2 * wirtinger f z =
      (1 - ‖α z‖ ^ 2 : ℝ) * (2 * wirtinger Y z + del q α z / α z * Y z) := by
    have h2 := (wirtinger_mul_conj (q := q) (hα1 z) (hα1 z)).1
    rw [h.dbar_eq_zero, map_zero, mul_zero, add_zero] at h2
    have h3 : wirtinger (fun w => α w * conj (α w) - 1) z =
        wirtinger (fun w => α w * conj (α w)) z := by
      rw [wirtinger, wirtinger, fderiv_sub_const]
    rw [hf, (wirtinger_mul (hρ.differentiable (by simp) z) (hYs.differentiable (by simp) z)).1, h3]
    push_cast
    rw [← mul_conj']
    rcases lt_or_ge ‖z‖ r with hz | hz
    · rw [hY0 hz]
      ring
    · have h4 : α z ≠ 0 := norm_pos_iff.1 (one_half_pos.trans (hα0 hz))
      field_simp
      linear_combination (-(Y z * α z)) * h2
  have h0 := (integral_wirtinger_eq_zero (hfs.of_le (by simp)) hfc).1
  have hi' : Integrable fun z => 2 * wirtinger f z :=
    ((contDiff_wirtinger hfs).1.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_wirtinger hfc).1).const_mul 2
  have h2 : ∫ z, del q α z / α z * Y z = ∫ z, (del q α z / α z * Y z - 2 * wirtinger f z) := by
    rw [integral_sub hi hi', integral_const_mul, h0, mul_zero, sub_zero]
  rw [h2, mul_right_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (h.integrable.const_mul _) (.of_forall fun z => ?_)
  have h3 : 0 ≤ 1 - ‖α z‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (h.norm_le_one z))
  rw [hpt, norm_mul, norm_real, Real.norm_of_nonneg h3, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ h3
  have hr2 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
  have hC₂' : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  have hC₃' : 0 ≤ C₃ := (norm_nonneg _).trans (hC₃ 0)
  have h4 : ‖wirtinger Y z‖ ≤ C₂ * r⁻¹ := by
    rw [hYz', norm_mul, norm_mul, norm_conj, hcn, mul_comm C₂]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hr2).trans (hC₂ _))
      (inv_nonneg.2 hr0.le)
  have h5 : ‖del q α z / α z * Y z‖ ≤ 2 * C₃ * C₁ * r⁻¹ := by
    have hC₁' : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
    rcases lt_or_ge ‖z‖ r with hz | hz
    · rw [hY0 hz, mul_zero, norm_zero]
      positivity
    · rw [norm_mul, norm_div, hYz, norm_mul, norm_conj, hcn, mul_assoc (2 * C₃), mul_comm C₁]
      gcongr
      · rw [div_le_iff₀ (one_half_pos.trans (hα0 hz))]
        linarith [hC₃ z, mul_le_mul_of_nonneg_left (hα0 hz).le (mul_nonneg zero_le_two hC₃')]
      · exact hC₁ _
  calc _ ≤ 2 * ‖wirtinger Y z‖ + ‖del q α z / α z * Y z‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_ofNat])
    _ ≤ _ := by linarith

/-- **The zeros of a vortex and the integral of its curvature.** -/
theorem IsVortex.exists_eq_mul_exp (h : IsVortex κ q α) (hκ : 0 < κ) :
    ∃ (P : Polynomial ℂ) (u : ℂ → ℂ), P.Monic ∧ ContDiff ℝ ∞ u ∧
      (∀ z, α z = P.eval z * exp (u z)) ∧
      ∫ z, κ * (1 - ‖α z‖ ^ 2) = 2 * Real.pi * P.natDegree := by
  obtain ⟨P, u, hP, hu, hα, hq⟩ := exists_eq_eval_mul h hκ
  refine ⟨P, u, hP, hu, hα, ?_⟩
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ ∞ fun w => (b w : ℂ) := ofRealCLM.contDiff.comp b.contDiff
  have hb0 (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : b z = 1 :=
    b.one_of_mem_closedBall (ball_subset_closedBall hz)
  have hb1 (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (b z : ℂ) = 1 := by rw [hb0 z hz, ofReal_one]
  obtain ⟨R, hR⟩ := exists_lt_norm h hκ
  obtain ⟨C, R', hC⟩ := exists_norm_integral_le h hκ hb
    (b.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero) hb1
  have hPR {z : ℂ} (hz : P.eval z = 0) : ‖z‖ ≤ R := by
    by_contra! h2
    have h3 := hR z h2
    rw [hα, hz, zero_mul, norm_zero] at h3
    exact h3.not_gt one_half_pos
  have hα0 (z : ℂ) : 0 ≤ κ * (1 - ‖α z‖ ^ 2) :=
    mul_nonneg hκ.le (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (h.norm_le_one z)))
  have h2 : Tendsto (fun r : ℝ => ∫ z, κ * (1 - ‖α z‖ ^ 2) * b ((r : ℂ)⁻¹ * z)) atTop
      (𝓝 (∫ z, κ * (1 - ‖α z‖ ^ 2))) := by
    have hαc := h.contDiff_section.continuous
    have hbc := b.continuous
    refine tendsto_integral_filter_of_dominated_convergence (fun z => κ * (1 - ‖α z‖ ^ 2))
      (.of_forall fun r => Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun r => .of_forall fun z => ?_) (h.integrable.const_mul κ)
        (.of_forall fun z => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (hα0 z), Real.norm_of_nonneg b.nonneg]
      exact mul_le_of_le_one_right (hα0 z) b.le_one
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ‖z‖] with r hr
      rw [hb0 _ (inv_mul_mem_ball hr), mul_one]
  have h3 : Tendsto (fun r : ℝ => ∫ z, κ * (1 - ‖α z‖ ^ 2) * b ((r : ℂ)⁻¹ * z)) atTop
      (𝓝 (2 * Real.pi * P.natDegree)) := by
    have h4 : Tendsto (fun r : ℝ => C * r⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul C
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ?_ h4)
    filter_upwards [eventually_gt_atTop (max 0 R), eventually_ge_atTop R'] with r hr hr'
    have hr0 : 0 < r := (le_max_left _ _).trans_lt hr
    have hc0 : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero (ofReal_ne_zero.2 hr0.ne')
    have h5 {z : ℂ} (hz : P.eval z = 0) : ‖z‖ < r :=
      (hPR hz).trans_lt ((le_max_right _ _).trans_lt hr)
    rw [integral_curvature_mul h hP.ne_zero hu hα hq (χ := fun w => b ((r : ℂ)⁻¹ * w))
      (b.contDiff.comp (contDiff_const.mul contDiff_id))
      (b.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ _ hc0)) (fun z hz => ?_)
      fun z hz => ?_, add_sub_cancel_left]
    · exact (abs_re_le_norm _).trans (hC r hr')
    · refine notMem_tsupport_iff_eventuallyEq.2 ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (h5 hz))] with w hw
      exact wirtingerBar_stretched hb1 (mem_ball_zero_iff.1 hw)
    · exact hb0 _ (inv_mul_mem_ball (h5 hz))
  exact tendsto_nhds_unique h2 h3

end SeibergWitten.PlaneVortex
