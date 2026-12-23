/-
The scalar curvature of a pinched flow is comparable at all points, and `R g` is comparable to the
initial metric.
-/
import Canon.Lemmas.RicciFlow.Derivative
import Canon.Lemmas.Riemannian.Coordinate.TimeFamily
import Canon.Lemmas.Riemannian.FlowLimit.Oscillation
import Canon.Lemmas.Riemannian.FlowLimit.SmoothLimit
import Canon.Lemmas.Riemannian.FlowLimit.TimeBound
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.PositiveRicci.TracelessBound
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Comparable scalar curvature and the metric `R g`

For a pinched flow the rate of change of `h = R g` is at most `O(R^(1-d/2)) h`, and the time
integral of `R^(1-d/2)` is bounded at each point, uniformly. Hence `h` stays equivalent to `g 0`,
the logarithm of `R` has a gradient bounded in `g 0`, and connectedness makes `R` comparable at
all points: no bound on the diameter is used.

* `Riemannian.Global.HasScalarBounds g T d C₁`: the two estimates of the scalar curvature used.
* `Riemannian.Global.IsPinchedFlow.exists_potential`: the dominating function.
* `Riemannian.Global.IsPinchedFlow.exists_inner_comparable`: `R g` is equivalent to `g 0`.
* `Riemannian.Global.IsPinchedFlow.exists_scal_comparable`: `R` is comparable at all points.
* `Riemannian.Global.IsPinchedFlow.exists_forall_le_scal`: `R` tends to infinity uniformly.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- The estimates of the scalar curvature `R` of a flow that follow from the derivative bounds:
`∂R/∂t = (2/3) R² + O(R^(2-d/2))` and `|dR|² = O(R^(3-d))`. -/
structure HasScalarBounds (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (T d C₁ : ℝ) : Prop where
  /-- The evolution of the scalar curvature. -/
  deriv : ∀ t ∈ Ioo 0 T, ∀ x, ∃ D, HasDerivAt (fun s => scal (g s) x) D t ∧
    |D - 2 / 3 * scal (g t) x ^ 2| ≤ C₁ * scal (g t) x ^ (2 - d / 2)
  /-- The gradient of the scalar curvature. -/
  grad : ∀ t ∈ Ico 0 T, ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ y ∈ e.target,
    ∀ v, fderiv ℝ (scal (g t) ∘ e.symm) y v ^ 2 ≤
      C₁ * scal (g t) (e.symm y) ^ (3 - d) * chartMetric (g t).inner e y v v

end Global

namespace Global.IsPinchedFlow

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {T ρ d C C₁ : ℝ}

/-- The scalar curvature of a pinched flow is positive. -/
theorem scal_pos (h : IsPinchedFlow g T ρ d C) {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) :
    0 < scal (g t) x :=
  h.rho_pos.trans_le (h.rho_le_scal t ht x)

/-- The scalar curvature at a point is continuous in time up to the initial time. -/
theorem continuousOn_scal (h : IsPinchedFlow g T ρ d C) (x : M) :
    ContinuousOn (fun t => scal (g t) x) (Ico 0 T) := by
  rcases (Ico 0 T).eq_empty_or_nonempty with h0 | ⟨t, ht⟩
  · rw [h0]; exact continuousOn_empty _
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hy : chartPt x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hF := h.flow.isFlowOn_chart (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x)
  have hG : Coord.IsMetricFamilyOn (fun s => chartMetric (g s).inner c) (Ico 0 T) c.target :=
    ⟨h.flow.ordConnected, h.flow.nontrivial, fun s _ => hF.isMetricOn s, hF.contDiffOn⟩
  exact hG.contDiffOn_scal.continuousOn.comp (f := fun s : ℝ => (s, chartPt x))
    (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, hy⟩

/-- The rate of change of `R g(v, v)` is `O(R^(1-d/2))` times its value. -/
theorem hasDerivAt_scal_mul_inner (h : IsPinchedFlow g T ρ d C)
    (hb : HasScalarBounds g T d C₁) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M)
    (v : TangentSpace (𝓡 3) x) :
    ∃ D, HasDerivAt (fun s => scal (g s) x * (g s).inner x v v) D t ∧
      |D| ≤ (|C₁| + 2 * √|C|) * scal (g t) x ^ (1 - d / 2) *
        (scal (g t) x * (g t).inner x v v) := by
  obtain ⟨D, hD, hDle⟩ := hb.deriv t ht x
  have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  have hg := (h.flow.hasDerivWithinAt_inner t ht' x v v).hasDerivAt
    (Ico_mem_nhds ht.1 ht.2)
  refine ⟨_, hD.mul hg, ?_⟩
  set R := scal (g t) x
  set G := (g t).inner x v v
  set Q := ricciTensor (g t) x v v
  have hR : 0 < R := h.scal_pos ht' x
  have hG : 0 ≤ G := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp [G]
    · exact ((g t).pos x v hv).le
  have e2 : R ^ (2 - d / 2) = R ^ (1 - d / 2) * R := by
    rw [← Real.rpow_add_one hR.ne']; congr 1; ring
  have hQ : |Q - R / 3 * G| ≤ √|C| * R ^ (1 - d / 2) * G := by
    refine (by exact_mod_cast abs_ricciTensor_sub_le (g t) x v :
      |Q - R / 3 * G| ≤ √(tfSq (g t) x) * G).trans (mul_le_mul_of_nonneg_right ?_ hG)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (abs_nonneg C), ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    refine (h.tfSq_le t ht' x).trans ?_
    rw [show (1 - d / 2) * ((2 : ℕ) : ℝ) = 2 - d by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_pos_of_pos hR _).le
  calc |D * G + R * (-2 * Q)| = |(D - 2 / 3 * R ^ 2) * G - 2 * R * (Q - R / 3 * G)| := by
        congr 1; ring
    _ ≤ |D - 2 / 3 * R ^ 2| * G + 2 * R * |Q - R / 3 * G| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hG, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * R)]
    _ ≤ |C₁| * R ^ (2 - d / 2) * G + 2 * R * (√|C| * R ^ (1 - d / 2) * G) := by
        gcongr
        exact hDle.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.rpow_pos_of_pos hR _).le)
    _ = _ := by rw [e2]; ring

/-- The function whose time derivative dominates `R^(1-d/2)` at each point, with bounded
increments that are small where `R` is large. -/
theorem exists_potential (h : IsPinchedFlow g T ρ d C) (hb : HasScalarBounds g T d C₁) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x,
      (∀ t ∈ Ioo 0 T, ∃ D, HasDerivAt (SmoothLimit.powerPotential (d / 2) C₀
          (fun s => scal (g s) x)) D t ∧ scal (g t) x ^ (1 - d / 2) ≤ D) ∧
      ContinuousOn (SmoothLimit.powerPotential (d / 2) C₀ (fun s => scal (g s) x)) (Ico 0 T) ∧
      ∀ s ∈ Ico 0 T, ∀ t ∈ Ico s T,
        SmoothLimit.powerPotential (d / 2) C₀ (fun r => scal (g r) x) t -
          SmoothLimit.powerPotential (d / 2) C₀ (fun r => scal (g r) x) s ≤
            6 / d * scal (g s) x ^ (-(d / 2)) + C₀ * (T - s) := by
  have ha : 0 < d / 2 := half_pos h.exponent_pos
  obtain ⟨C₀, hC₀, hpow⟩ := SmoothLimit.exists_hasDerivAt_powerPotential ha C₁ h.rho_pos
  refine ⟨C₀, hC₀, fun x => ⟨fun t ht => ?_, ?_, fun s hs t ht => ?_⟩⟩
  · obtain ⟨D, hD, hDle⟩ := hb.deriv t ht x
    exact hpow _ D t (h.rho_le_scal t ⟨ht.1.le, ht.2⟩ x) hD (by linarith [(abs_le.1 hDle).1])
  · exact (continuousOn_const.mul continuousOn_id).sub (continuousOn_const.mul
      ((h.continuousOn_scal x).rpow_const fun t ht => Or.inl (h.scal_pos ht x).ne'))
  · refine (SmoothLimit.powerPotential_sub_le (r := fun r => scal (g r) x) (C₀ := C₀) (s := s) (t := t) ha (h.scal_pos ⟨hs.1.trans ht.1, ht.2⟩ x).le).trans
      (add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hC₀))
    field_simp
    ring

/-- The metric `R g` stays equivalent to the initial one. -/
theorem exists_inner_comparable (h : IsPinchedFlow g T ρ d C) (hb : HasScalarBounds g T d C₁) :
    ∃ L : ℝ, ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace (𝓡 3) x),
      scal (g t) x * (g t).inner x v v ≤ Real.exp L * (scal (g 0) x * (g 0).inner x v v) ∧
      scal (g 0) x * (g 0).inner x v v ≤ Real.exp L * (scal (g t) x * (g t).inner x v v) := by
  obtain ⟨C₀, hC₀, hΦ⟩ := h.exists_potential hb
  set c := |C₁| + 2 * √|C| with hc
  have hc0 : 0 ≤ c := by positivity
  set B := 6 / d * ρ ^ (-(d / 2)) + C₀ * T with hB
  refine ⟨c * B, fun t ht x v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  set Φ := SmoothLimit.powerPotential (d / 2) C₀ (fun s => scal (g s) x)
  obtain ⟨hΦd, hΦc, hΦs⟩ := hΦ x
  set f : ℝ → ℝ := fun s => Real.log (scal (g s) x * (g s).inner x v v) with hf
  have hpos : ∀ s ∈ Ico 0 T, 0 < scal (g s) x * (g s).inner x v v := fun s hs =>
    mul_pos (h.scal_pos hs x) ((g s).pos x v hv)
  have hfc : ContinuousOn f (Ico 0 T) :=
    ((h.continuousOn_scal x).mul fun s hs =>
      (h.flow.hasDerivWithinAt_inner s hs x v v).continuousWithinAt).log fun s hs => (hpos s hs).ne'
  have key : ∀ s ∈ Ioc 0 t, |f t - f s| ≤ c * B := by
    intro s hs
    have hsT : ∀ r ∈ Ico s T, r ∈ Ioo 0 T := fun r hr => ⟨hs.1.trans_le hr.1, hr.2⟩
    choose D hD hDle using fun r (hr : r ∈ Ioo 0 T) => hΦd r hr
    choose E hE hEle using fun r (hr : r ∈ Ioo 0 T) => h.hasDerivAt_scal_mul_inner hb hr x v
    have hst := SmoothLimit.norm_sub_le_of_dominated (X := Unit) (T := T) (a := s)
      (f := fun r _ => f r)
      (f' := fun r _ => if hr : r ∈ Ioo 0 T then E r hr / (scal (g r) x * (g r).inner x v v) else 0)
      (Φ := fun r _ => c * Φ r) (Φ' := fun r _ => if hr : r ∈ Ioo 0 T then c * D r hr else 0)
      (fun r hr _ => by
        simp only [dif_pos (hsT r hr)]
        exact (hE r (hsT r hr)).log (hpos r ⟨(hsT r hr).1.le, hr.2⟩).ne')
      (fun r hr _ => by
        simp only [dif_pos (hsT r hr)]
        exact (hD r (hsT r hr)).const_mul c)
      (fun r hr _ => by
        simp only [dif_pos (hsT r hr)]
        have hp := hpos r ⟨(hsT r hr).1.le, hr.2⟩
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp]
        refine (hEle r (hsT r hr)).trans ?_
        gcongr
        exact hDle r (hsT r hr))
      le_rfl hs.2 ht.2 ()
    rw [← Real.norm_eq_abs]
    refine hst.trans ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ((hΦs s ⟨hs.1.le, hs.2.trans_lt ht.2⟩ t ⟨hs.2, ht.2⟩).trans
      (add_le_add ?_ (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hC₀))) hc0
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h.rho_pos
      (h.rho_le_scal s ⟨hs.1.le, hs.2.trans_lt ht.2⟩ x) (by linarith [h.exponent_pos]))
      (div_nonneg (by norm_num) h.exponent_pos.le)
  have hfle : |f t - f 0| ≤ c * B := by
    rcases ht.1.eq_or_lt with h0 | h0
    · have hT : 0 ≤ T := ht.1.trans ht.2.le
      have hr : 0 ≤ ρ ^ (-(d / 2)) := Real.rpow_nonneg h.rho_pos.le _
      have hd : 0 ≤ 6 / d := div_nonneg (by norm_num) h.exponent_pos.le
      rw [← h0, sub_self, abs_zero]
      positivity
    · have : NeBot (𝓝[Ioc 0 t] (0 : ℝ)) := left_nhdsWithin_Ioc_neBot h0
      exact le_of_tendsto ((((hfc 0 ⟨le_rfl, h0.trans ht.2⟩).mono fun s hs =>
        (⟨hs.1.le, hs.2.trans_lt ht.2⟩ : s ∈ Ico 0 T)).tendsto.const_sub (f t)).abs)
        (eventually_of_mem self_mem_nhdsWithin key)
  have h0T : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  obtain ⟨h1, h2⟩ := abs_le.1 hfle
  constructor
  · rw [← Real.log_le_log_iff (hpos t ht) (mul_pos (Real.exp_pos _) (hpos 0 h0T)),
      Real.log_mul (Real.exp_pos _).ne' (hpos 0 h0T).ne', Real.log_exp]
    simp only [hf] at h2
    linarith
  · rw [← Real.log_le_log_iff (hpos 0 h0T) (mul_pos (Real.exp_pos _) (hpos t ht)),
      Real.log_mul (Real.exp_pos _).ne' (hpos t ht).ne', Real.log_exp]
    simp only [hf] at h1
    linarith

/-- The scalar curvature is comparable at all points of a connected closed manifold. -/
theorem exists_scal_comparable [CompactSpace M] [PreconnectedSpace M]
    (h : IsPinchedFlow g T ρ d C) (hb : HasScalarBounds g T d C₁) :
    ∃ K : ℝ, ∀ t ∈ Ico 0 T, ∀ x x', scal (g t) x ≤ Real.exp K * scal (g t) x' := by
  obtain ⟨L, hL⟩ := h.exists_inner_comparable hb
  obtain ⟨K, hK⟩ := SmoothLimit.exists_oscillation_bound
      (fun (t : Ico (0 : ℝ) T) x => Real.log (scal (g t) x)) fun x₀ => by
    set e := chartAt (EuclideanSpace ℝ (Fin 3)) x₀
    have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x₀
    have hy₀ : e x₀ ∈ e.target := e.map_source (mem_chart_source _ x₀)
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (e.open_target.mem_nhds hy₀)
    obtain ⟨A, hA⟩ := (isCompact_closedBall (e x₀) r).exists_bound_of_continuousOn
      (((contDiffOn_comp_symm he (contMDiff_scal (g 0))).continuousOn.smul
        (contDiffOn_chartMetric (g 0) he).continuousOn).mono hball)
    set S := √(|C₁| * ρ ^ (-d) * Real.exp L * |A|)
    refine ⟨e.source ∩ e ⁻¹' Metric.closedBall (e x₀) r,
      inter_mem (e.open_source.mem_nhds (mem_chart_source _ x₀))
        ((e.continuousAt (mem_chart_source _ x₀)).preimage_mem_nhds
          (Metric.closedBall_mem_nhds _ hr)), S * r, fun ⟨t, ht⟩ x hx => ?_⟩
    have hd : ∀ y ∈ Metric.closedBall (e x₀) r,
        DifferentiableAt ℝ (scal (g t) ∘ e.symm) y := fun y hy =>
      ((contDiffOn_comp_symm he (contMDiff_scal (g t))).contDiffAt
        (e.open_target.mem_nhds (hball hy))).differentiableAt (by simp)
    have hbound : ∀ y ∈ Metric.closedBall (e x₀) r,
        ‖fderiv ℝ (fun z => Real.log (scal (g t) (e.symm z))) y‖ ≤ S := by
      intro y hy
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
      have hR := h.scal_pos ht (e.symm y)
      have hlog : fderiv ℝ (fun z => Real.log (scal (g t) (e.symm z))) y v =
          fderiv ℝ (scal (g t) ∘ e.symm) y v / scal (g t) (e.symm y) := by
        show fderiv ℝ (fun z => Real.log ((scal (g t) ∘ e.symm) z)) y v = _
        rw [((hd y hy).hasFDerivAt.log hR.ne').fderiv]
        simp [div_eq_inv_mul]
      rw [hlog, Real.norm_eq_abs, abs_div, abs_of_pos hR, div_le_iff₀ hR]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by
        have := Real.rpow_nonneg h.rho_pos.le (-d); positivity)]
      set R := scal (g t) (e.symm y) with hRdef
      have h1 := hb.grad t ht e he y (hball hy) v
      rw [← hRdef] at h1
      have hG0 : 0 ≤ chartMetric (g t).inner e y v v := by
        rcases eq_or_ne v 0 with rfl | hv
        · simp
        · exact ((isMetricOn_chartMetric (g t) he).pos y (hball hy) v hv).le
      have h2 : R * chartMetric (g t).inner e y v v ≤ Real.exp L * |A| * ‖v‖ ^ 2 := by
        refine ((hL t ht (e.symm y) _).1).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos L).le
        refine (le_abs_self _).trans ?_
        change ‖(scal (g 0) (e.symm y) • chartMetric (g 0).inner e y) v v‖ ≤ _
        refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_right ((hA y hy).trans (le_abs_self A)) (by positivity)
      calc fderiv ℝ (scal (g t) ∘ e.symm) y v ^ 2
          ≤ |C₁| * R ^ (3 - d) * chartMetric (g t).inner e y v v := h1.trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
              (Real.rpow_pos_of_pos hR _).le) hG0)
        _ = |C₁| * R ^ (-d) * R ^ 2 * (R * chartMetric (g t).inner e y v v) := by
            have : R ^ (3 - d) = R ^ (-d) * R ^ 3 := by
              rw [← Real.rpow_natCast R 3, ← Real.rpow_add hR]; congr 1; push_cast; ring
            rw [this]; ring
        _ ≤ |C₁| * ρ ^ (-d) * R ^ 2 * (Real.exp L * |A| * ‖v‖ ^ 2) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos h.rho_pos (h.rho_le_scal t ht _)
                (by linarith [h.exponent_pos])) (abs_nonneg _)) (sq_nonneg R)) h2
              (mul_nonneg hR.le hG0) ?_
            have := Real.rpow_nonneg h.rho_pos.le (-d)
            positivity
        _ = _ := by ring
    have := (convex_closedBall (e x₀) r).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => ((hd y hy).log (h.scal_pos ht _).ne')) hbound
      (Metric.mem_closedBall_self hr.le) hx.2
    simp only [Function.comp_apply, e.left_inv hx.1, e.left_inv (mem_chart_source _ x₀),
      Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using hx.2) (Real.sqrt_nonneg _))
  refine ⟨K, fun t ht x x' => ?_⟩
  rw [← Real.log_le_log_iff (h.scal_pos ht x) (mul_pos (Real.exp_pos _) (h.scal_pos ht x')),
    Real.log_mul (Real.exp_pos _).ne' (h.scal_pos ht x').ne', Real.log_exp]
  linarith [(abs_le.1 (hK ⟨t, ht⟩ x x')).2]

/-- The scalar curvature tends to infinity uniformly as soon as the curvature is unbounded. -/
theorem exists_forall_le_scal [CompactSpace M] [PreconnectedSpace M]
    (h : IsPinchedFlow g T ρ d C) (hb : HasScalarBounds g T d C₁) (hT : 0 < T)
    (hblow : ∀ B : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ x, B < curvatureNorm (g t) x) (B : ℝ) :
    ∀ᶠ t in 𝓝[<] T, ∀ x, B ≤ scal (g t) x := by
  obtain ⟨K, hK⟩ := h.exists_scal_comparable hb
  filter_upwards [hblow (max C 1 * Real.exp K * B), Ico_mem_nhdsLT hT] with t ⟨x, hx⟩ ht x'
  have hR := h.scal_pos ht x
  have h1 : max C 1 * Real.exp K * B < max C 1 * (Real.exp K * scal (g t) x') := by
    refine hx.trans_le ((h.curvatureNorm_le t ht x).trans ?_)
    exact mul_le_mul (le_max_left _ _) (hK t ht x x') hR.le
      (zero_le_one.trans (le_max_right _ _))
  have hpos : 0 < max C 1 * Real.exp K :=
    mul_pos (zero_lt_one.trans_le (le_max_right _ _)) (Real.exp_pos _)
  nlinarith

end Global.IsPinchedFlow

end Riemannian
