/-
The geometry along the axis of a metric close to the cylinder.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Cylinder
import Canon.Lemmas.Riemannian.Surgery.Metric.Bending
import Canon.Lemmas.Riemannian.Surgery.Metric.Gluing

/-!
# The neck along its axis

For the cylinder `g₀ = 2 |x|⁻² |dx|²` and the axial coordinate `s = -log |x|² / √2`, the
gradient of `s` has length one, the Hessian of `s` vanishes, and the plane of an orthonormal pair
`u, v` has curvature `(1 - ds(u)² - ds(v)²) / 2`. These persist up to any error for metrics close
to `g₀` with two derivatives on a compact shell. They are the hypotheses of the bending lemmas.

* `Riemannian.MetricSurgery.hessian_cylinder`, `fderiv_axial_grad_cylinder`,
  `apply_curvature_cylinder`: the cylinder.
* `Riemannian.MetricSurgery.exists_forall_jet_two_mem_param`: open conditions on a 2-jet and a
  parameter hold for maps close in `C²`.
* `Riemannian.MetricSurgery.exists_neck_control`: the metrics close to it.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Filter Set

set_option maxSynthPendingDepth 5

namespace Riemannian.MetricSurgery

open StandardCap
open Surgery (cylinder cylinder_apply)
open Neck (logScale contDiffOn_logScale isMetricOn_flat_compl cylinder_eq_metric isMetricOn_cylinder
  fderiv_logScale grad_logScale tensor_logScale)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : E}

omit [InnerProductSpace ℝ E] in
/-- The square of the norm of a nonzero vector is nonzero. -/
theorem norm_sq_ne_zero (hx : x ≠ 0) : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)

/-- The cylinder is a conformal change of the Euclidean metric near every point but the origin. -/
theorem cylinder_eventuallyEq (hx : x ≠ 0) :
    cylinder =ᶠ[𝓝 x] ConformalChange.metric flat logScale :=
  eventually_of_mem (isOpen_compl_singleton.mem_nhds hx) fun _ hz => cylinder_eq_metric hz

/-- The axial coordinate is smooth away from the origin. -/
theorem contDiffOn_axial : ContDiffOn ℝ ∞ (axial (E := E)) {0}ᶜ :=
  (((contDiff_norm_sq ℝ).contDiffOn.log fun _ hz => norm_sq_ne_zero hz).div_const _).neg

/-- The differential of a multiple of `log |x|²` plus a constant. -/
theorem hasFDerivAt_log_norm_sq (c d : ℝ) (hx : x ≠ 0) :
    HasFDerivAt (fun z : E => c * Real.log (‖z‖ ^ 2) + d)
      ((2 * c / ‖x‖ ^ 2) • innerSL ℝ x) x := by
  refine ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.log (norm_sq_ne_zero hx)).const_mul
    c).add_const d).congr_fderiv ?_
  ext v
  simp
  ring

/-- The second differential of a multiple of `log |x|²` plus a constant. -/
theorem fderiv_fderiv_log_norm_sq (c d : ℝ) (hx : x ≠ 0) (u v : E) :
    fderiv ℝ (fderiv ℝ fun z : E => c * Real.log (‖z‖ ^ 2) + d) x u v =
      2 * c * (⟪u, v⟫ / ‖x‖ ^ 2 - 2 * (⟪x, u⟫ * ⟪x, v⟫) / (‖x‖ ^ 2) ^ 2) := by
  have hr : HasFDerivAt (fun z : E => 2 * c / ‖z‖ ^ 2) _ x :=
    (((hasDerivAt_inv (norm_sq_ne_zero hx)).comp_hasFDerivAt (f := fun z : E => ‖z‖ ^ 2) x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (2 * c))
  have h : HasFDerivAt (fun z : E => (2 * c / ‖z‖ ^ 2) • (innerSL ℝ z : E →L[ℝ] ℝ)) _ x :=
    hr.smul (innerSL ℝ).hasFDerivAt
  rw [Filter.EventuallyEq.fderiv_eq (eventually_of_mem (isOpen_compl_singleton.mem_nhds hx)
    fun z hz => (hasFDerivAt_log_norm_sq c d hz).fderiv), h.fderiv]
  simp
  rw [show (innerSL ℝ u) v = ⟪u, v⟫ from rfl]
  ring

omit [InnerProductSpace ℝ E] in
/-- The axial coordinate as a multiple of `log |x|²`. -/
theorem axial_eq : axial (E := E) = fun z => -(√2)⁻¹ * Real.log (‖z‖ ^ 2) + 0 := by
  funext z
  rw [axial]
  ring

/-- The differential of the axial coordinate. -/
theorem fderiv_axial (hx : x ≠ 0) (u : E) :
    fderiv ℝ axial x u = -(√2 / ‖x‖ ^ 2) * ⟪x, u⟫ := by
  rw [axial_eq, (hasFDerivAt_log_norm_sq _ _ hx).fderiv, smul_apply, smul_eq_mul,
    innerSL_apply_apply]
  field_simp
  rw [Real.sq_sqrt zero_le_two]

/-- An open condition on the value and the first two derivatives of a map and a parameter in a
compact set holds for every map close in `C²`. -/
theorem exists_forall_jet_two_mem_param {Z F : Type*} [TopologicalSpace Z] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E → F} {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    {S : Set Z} (hS : IsCompact S) {π : Z → E} (hπ : Continuous π) (hSU : ∀ z ∈ S, π z ∈ U)
    {W : Set ((F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) × Z)}
    (h : ∀ z ∈ S, W ∈ 𝓝 ((g (π z), fderiv ℝ g (π z), fderiv ℝ (fderiv ℝ g) (π z)), z)) :
    ∃ η > 0, ∀ (G : E → F) (V : Set E) (z : Z), z ∈ S → IsOpen V → π z ∈ V →
      ContDiffOn ℝ ∞ G V → (∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun w => G w - g w) (π z)‖ ≤ η) →
      ((G (π z), fderiv ℝ G (π z), fderiv ℝ (fderiv ℝ G) (π z)), z) ∈ W := by
  set f : E → F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) :=
    fun x => (g x, fderiv ℝ g x, fderiv ℝ (fderiv ℝ g) x)
  have hf : ContinuousOn f U := hg.continuousOn.prodMk
    ((hg.continuousOn_fderiv_of_isOpen hU (by simp)).prodMk
      ((hg.fderiv_of_isOpen hU (m := ∞) (by simp)).continuousOn_fderiv_of_isOpen hU (by simp)))
  have hev : ∀ᶠ δ in 𝓝 (0 : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)), ∀ z ∈ S,
      (f (π z) + δ, z) ∈ W := by
    refine hS.eventually_forall_of_forall_eventually fun z hz => ?_
    have hc : ContinuousAt (fun w : (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) × Z =>
        (f (π w.2) + w.1, w.2)) (0, z) :=
      ((ContinuousAt.comp (f := fun w : (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) × Z => π w.2)
        (hf.continuousAt (hU.mem_nhds (hSU z hz))) (hπ.comp continuous_snd).continuousAt).add
          continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
    exact hc (by simpa using h z hz)
  obtain ⟨r, hr, hW⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨r / 2, half_pos hr, fun G V z hz hV hzV hG hd => ?_⟩
  obtain ⟨d0, d1, d2⟩ := norm_jet_sub_le (hV.inter hU) (hG.mono inter_subset_left)
    (hg.mono inter_subset_right) ⟨hzV, hSU z hz⟩ hd
  have := hW ((G (π z), fderiv ℝ G (π z), fderiv ℝ (fderiv ℝ G) (π z)) - f (π z))
    (mem_ball_zero_iff.2 (max_lt (d0.trans_lt (half_lt_self hr))
      (max_lt (d1.trans_lt (half_lt_self hr)) (d2.trans_lt (half_lt_self hr))))) z hz
  rwa [add_sub_cancel] at this

variable [FiniteDimensional ℝ E]

/-- The Christoffel symbols of the cylinder. -/
theorem christoffel_cylinder (hx : x ≠ 0) (u v : E) :
    christoffel cylinder x u v =
      -(‖x‖ ^ 2)⁻¹ • (⟪x, u⟫ • v + ⟪x, v⟫ • u - ⟪u, v⟫ • x) := by
  rw [LocalModels.christoffel_congr (cylinder_eventuallyEq hx),
    ConformalChange.christoffel_metric isMetricOn_flat_compl
      contDiffOn_logScale hx, christoffel_flat, fderiv_logScale hx,
    fderiv_logScale hx, grad_logScale hx, flat_apply]
  module

/-- The axial coordinate has vanishing Hessian on the cylinder. -/
theorem hessian_cylinder (hx : x ≠ 0) (u v : E) :
    ConformalChange.hessian cylinder axial x u v = 0 := by
  have hρ := norm_sq_ne_zero hx
  rw [ConformalChange.hessian, christoffel_cylinder hx, fderiv_axial hx, axial_eq,
    fderiv_fderiv_log_norm_sq _ _ hx]
  simp only [inner_smul_right, inner_add_right, inner_sub_right, real_inner_self_eq_norm_sq]
  field_simp
  rw [Real.sq_sqrt zero_le_two]
  ring

/-- The gradient of the axial coordinate on the cylinder. -/
theorem grad_cylinder (hx : x ≠ 0) :
    ConformalChange.grad cylinder axial x = -(√2)⁻¹ • x := by
  have hi : (cylinder x).IsInvertible := by
    rw [cylinder_eq_metric hx]
    exact ((ConformalChange.isMetricOn isMetricOn_flat_compl
      contDiffOn_logScale).isInvertible hx)
  refine hi.inverse_apply_eq.2 (ContinuousLinearMap.ext fun v => ?_)
  rw [fderiv_axial hx, map_smul, smul_apply, cylinder_apply, smul_eq_mul]
  field_simp
  rw [Real.sq_sqrt zero_le_two]
  ring

/-- The gradient of the axial coordinate has length one on the cylinder. -/
theorem fderiv_axial_grad_cylinder (hx : x ≠ 0) :
    fderiv ℝ axial x (ConformalChange.grad cylinder axial x) = 1 := by
  rw [grad_cylinder hx, fderiv_axial hx, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [norm_sq_ne_zero hx]

/-- The vector that measures how much of the axis a plane contains. -/
noncomputable def axisVector (x u v : E) : E :=
  fderiv ℝ axial x u • v - fderiv ℝ axial x v • u

/-- Half of the square of the area less the axial part: the form of the curvature of a cylinder
over a sphere of radius `√2`, for a value `B` of the metric. -/
noncomputable def sphericalForm (B : E →L[ℝ] E →L[ℝ] ℝ) (x u v : E) : ℝ :=
  (B u u * B v v - B u v ^ 2 - B (axisVector x u v) (axisVector x u v)) / 2

/-- The curvature of the cylinder. -/
theorem apply_curvature_cylinder (hx : x ≠ 0) (u v : E) :
    cylinder x (curvature cylinder x u v v) u = sphericalForm (cylinder x) x u v := by
  have hρ := norm_sq_ne_zero hx
  have h := ConformalChange.apply_curvature_metric
    isMetricOn_flat_compl
    contDiffOn_logScale hx u v
  rw [LocalModels.curvature_congr (cylinder_eventuallyEq hx), cylinder_eq_metric hx, h,
    show flat x (curvature (flat (E := E)) x u v v) u = 0 by simp [curvature, christoffel_flat],
    tensor_logScale hx, tensor_logScale hx, tensor_logScale hx, sphericalForm,
    ← cylinder_eq_metric hx]
  have he : Real.exp (2 * logScale x) = 2 / ‖x‖ ^ 2 := by
    rw [logScale, mul_div_cancel₀ _ two_ne_zero, Real.exp_sub, Real.exp_log two_pos,
      Real.exp_log (by positivity)]
  simp only [he, axisVector, fderiv_axial hx, cylinder_apply, flat_apply, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm u v]
  field_simp
  rw [Real.sq_sqrt zero_le_two]
  ring

/-- The three quantities of the neck, from a jet of the metric, a point and two vectors: the
Hessian of the axial coordinate on `u`, the square of the length of its gradient less one, and the
error of the curvature against that of the cylinder. -/
noncomputable def neckErrors (J : MetricJet2 E) (z : E × E × E) : ℝ × ℝ × ℝ :=
  (fderiv ℝ (fderiv ℝ axial) z.1 z.2.1 z.2.1 - fderiv ℝ axial z.1 (jetChristoffel J z.2.1 z.2.1),
    fderiv ℝ axial z.1 (J.1.inverse (fderiv ℝ axial z.1)) - 1,
    jetCurvatureForm J z.2.1 z.2.2 - sphericalForm J.1 z.1 z.2.1 z.2.2)

/-- The errors are continuous where the jet is invertible, away from the origin. -/
theorem continuousAt_neckErrors {p : MetricJet2 E × E × E × E} (hp : p.1.1.IsInvertible)
    (hp0 : p.2.1 ≠ 0) : ContinuousAt (fun q => neckErrors q.1 q.2) p := by
  have hx : ContinuousAt (fun q : MetricJet2 E × E × E × E => q.2.1) p :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hu : ContinuousAt (fun q : MetricJet2 E × E × E × E => q.2.2.1) p :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt
  have hv : ContinuousAt (fun q : MetricJet2 E × E × E × E => q.2.2.2) p :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt
  have hB : ContinuousAt (fun q : MetricJet2 E × E × E × E => q.1.1) p :=
    (continuous_fst.comp continuous_fst).continuousAt
  have hd : ContinuousAt (fun q : MetricJet2 E × E × E × E => q.1.2.1) p :=
    (continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousAt
  have hinv : ContinuousAt (fun q : MetricJet2 E × E × E × E => q.1.1.inverse) p :=
    ContinuousAt.comp (f := fun q : MetricJet2 E × E × E × E => q.1.1)
      (hp.contDiffAt_map_inverse (n := 0)).continuousAt hB
  have hds : ContinuousAt (fun q : MetricJet2 E × E × E × E => fderiv ℝ axial q.2.1) p :=
    ContinuousAt.comp (f := fun q : MetricJet2 E × E × E × E => q.2.1)
      ((contDiffOn_axial.continuousOn_fderiv_of_isOpen isOpen_compl_singleton
        (by simp)).continuousAt (isOpen_compl_singleton.mem_nhds hp0)) hx
  have hdds : ContinuousAt (fun q : MetricJet2 E × E × E × E =>
      fderiv ℝ (fderiv ℝ axial) q.2.1) p :=
    ContinuousAt.comp (f := fun q : MetricJet2 E × E × E × E => q.2.1)
      (((contDiffOn_axial.fderiv_of_isOpen isOpen_compl_singleton (m := ∞)
        (by simp)).continuousOn_fderiv_of_isOpen isOpen_compl_singleton
          (by simp)).continuousAt (isOpen_compl_singleton.mem_nhds hp0)) hx
  have hlow : ContinuousAt (fun q : MetricJet2 E × E × E × E =>
      jetChristoffelLower q.1 q.2.2.1 q.2.2.1) p := by
    simp only [jetChristoffelLower]
    refine ((((hd.clm_apply hu).clm_apply hu).add ((hd.clm_apply hu).clm_apply hu)).sub
      ?_).const_smul (1 / 2 : ℝ)
    exact ((ContinuousLinearMap.flipₗᵢ ℝ _ _ _).continuous.continuousAt.comp
      (((ContinuousLinearMap.flipₗᵢ ℝ _ _ _).continuous.continuousAt.comp hd).clm_apply
        hu)).clm_apply hu
  have hw : ContinuousAt (fun q : MetricJet2 E × E × E × E =>
      axisVector q.2.1 q.2.2.1 q.2.2.2) p :=
    ((hds.clm_apply hu).smul hv).sub ((hds.clm_apply hv).smul hu)
  refine (((hdds.clm_apply hu).clm_apply hu).sub (hds.clm_apply (hinv.clm_apply hlow))).prodMk
    (((hds.clm_apply (hinv.clm_apply hds)).sub continuousAt_const).prodMk ?_)
  refine ContinuousAt.sub (ContinuousAt.comp (f := fun q : MetricJet2 E × E × E × E =>
      (q.1, q.2.2)) (continuousAt_jetCurvatureForm (p := (p.1, p.2.2)) hp)
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt) ?_
  exact ((((hB.clm_apply hu).clm_apply hu).mul ((hB.clm_apply hv).clm_apply hv)).sub
    (((hB.clm_apply hu).clm_apply hv).pow 2)).sub ((hB.clm_apply hw).clm_apply hw) |>.div_const 2

/-- The errors vanish on the cylinder. -/
theorem neckErrors_cylinder (hx : x ≠ 0) (u v : E) :
    neckErrors (metricJet2 cylinder x) (x, u, v) = 0 := by
  have h1 := hessian_cylinder hx u u
  have h2 := fderiv_axial_grad_cylinder hx
  have h3 := apply_curvature_cylinder hx u v
  rw [isMetricOn_cylinder.apply_curvature_eq_jet hx] at h3
  exact Prod.ext h1 (Prod.ext (sub_eq_zero.2 h2) (sub_eq_zero.2 h3))

/-- The Hessian is a quadratic form. -/
theorem hessian_smul_smul (g : E → E →L[ℝ] E →L[ℝ] ℝ) (φ : E → ℝ) (y w : E) (t : ℝ) :
    ConformalChange.hessian g φ y (t • w) (t • w) = t ^ 2 * ConformalChange.hessian g φ y w w := by
  simp only [ConformalChange.hessian, ← christoffelCLM_apply g y, map_smul, smul_apply,
    smul_eq_mul]
  ring

/-- For an orthonormal pair of vectors the axial parts are at most the length of the gradient. -/
theorem sq_add_sq_fderiv_le {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hg : IsMetricOn g U)
    (hx : x ∈ U) (s : E → ℝ) {u v : E} (hu : g x u u = 1) (hv : g x v v = 1) (huv : g x u v = 0) :
    fderiv ℝ s x u ^ 2 + fderiv ℝ s x v ^ 2 ≤ fderiv ℝ s x (ConformalChange.grad g s x) := by
  set w := ConformalChange.grad g s x - fderiv ℝ s x u • u - fderiv ℝ s x v • v with hw
  have h0 : 0 ≤ g x w w := by
    rcases eq_or_ne w 0 with h | h
    · simp [h]
    · exact (hg.pos x hx w h).le
  simp only [hw, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    ConformalChange.apply_grad hg hx, hg.symm x u (ConformalChange.grad g s x),
    hg.symm x v (ConformalChange.grad g s x), hg.symm x v u, hu, hv, huv] at h0
  linarith

/-- **Control of a neck along its axis**: on a shell `c ≤ |x|² ≤ 1` a metric close to the cylinder
with two derivatives makes the Hessian of the axial coordinate small and the gradient of length
almost one, and the curvature of the plane of an orthonormal pair is almost half of what the plane
lacks of the axis. -/
theorem exists_neck_control {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g : E → E →L[ℝ] E →L[ℝ] ℝ) (V : Set E), IsMetricOn g V →
      ∀ x ∈ V, c ≤ ‖x‖ ^ 2 → ‖x‖ ^ 2 ≤ 1 →
      (∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun w => g w - cylinder w) x‖ ≤ δ) →
      (∀ w, |ConformalChange.hessian g axial x w w| ≤ ε * g x w w) ∧
      |fderiv ℝ axial x (ConformalChange.grad g axial x) - 1| ≤ ε ∧
      ∀ u v, g x u u = 1 → g x v v = 1 → g x u v = 0 →
        (1 - (fderiv ℝ axial x u ^ 2 + fderiv ℝ axial x v ^ 2)) / 2 - ε ≤
          sectionalCurvature g x u v := by
  have hS : IsCompact ({z : E | c ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1} ×ˢ
      (Metric.closedBall (0 : E) 1 ×ˢ Metric.closedBall (0 : E) 1)) := by
    refine IsCompact.prod (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    · exact (isClosed_le continuous_const (continuous_norm.pow 2)).inter
        (isClosed_le (continuous_norm.pow 2) continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset fun z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pow_le_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 hz.2
  have hne : ∀ z : E, c ≤ ‖z‖ ^ 2 → z ≠ 0 := fun z hz h => by simp [h] at hz; linarith
  obtain ⟨η, hη, h⟩ := exists_forall_jet_two_mem_param isOpen_compl_singleton
    contDiffOn_cylinder hS continuous_fst (fun z hz => hne z.1 hz.1.1)
    (W := {p : MetricJet2 E × E × E × E | ‖neckErrors p.1 p.2‖ < ε})
    fun z hz => (continuousAt_neckErrors (p := (metricJet2 cylinder z.1, z))
      (isMetricOn_cylinder.isInvertible (hne z.1 hz.1.1)) (hne z.1 hz.1.1)).norm.eventually
      (eventually_lt_nhds (by simpa [neckErrors_cylinder (hne z.1 hz.1.1)] using hε))
  refine ⟨min η 1, lt_min hη one_pos, fun g V hg x hxV hxc hx1 hclose => ?_⟩
  have hx0 := hne x hxc
  have d0 : ‖g x - cylinder x‖ ≤ min η 1 := norm_iteratedFDeriv_zero (𝕜 := ℝ)
    (f := fun w => g w - cylinder w) ▸ hclose 0 zero_le
  have hnorm : ∀ w : E, g x w w = 1 → ‖w‖ ≤ 1 := fun w hw => by
    have h1 := (g x - cylinder x).le_opNorm₂ w w
    have h2 : 2 * (‖w‖ * ‖w‖) ≤ cylinder x w w := by
      rw [cylinder_apply, real_inner_self_eq_norm_mul_norm]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (lt_of_lt_of_le hc hxc)).2 (by linarith))
        (mul_self_nonneg _)
    rw [Real.norm_eq_abs, sub_apply, sub_apply, hw, abs_le] at h1
    nlinarith [norm_nonneg w, mul_le_mul_of_nonneg_right (d0.trans (min_le_right _ _))
      (mul_self_nonneg ‖w‖)]
  have key : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖neckErrors (metricJet2 g x) (x, u, v)‖ < ε :=
    fun u v hu hv => h g V (x, u, v)
      ⟨⟨hxc, hx1⟩, mem_closedBall_zero_iff.2 hu, mem_closedBall_zero_iff.2 hv⟩ hg.isOpen hxV
      hg.contDiffOn fun k hk => (hclose k hk).trans (min_le_left _ _)
  simp only [Prod.norm_def, max_lt_iff, Real.norm_eq_abs] at key
  refine ⟨fun w => ?_, ?_, fun u v hu hv huv => ?_⟩
  · rcases eq_or_ne w 0 with rfl | hw
    · simp [ConformalChange.hessian, ← christoffelCLM_apply g x]
    have hp := hg.pos x hxV w hw
    have ht : (√(g x w w))⁻¹ ^ 2 * g x w w = 1 := by
      rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    have hn := hnorm ((√(g x w w))⁻¹ • w) (by simpa [← mul_assoc, ← sq] using ht)
    have h1 : |ConformalChange.hessian g axial x ((√(g x w w))⁻¹ • w) ((√(g x w w))⁻¹ • w)| < ε :=
      (key _ _ hn hn).1
    rw [hessian_smul_smul, abs_mul, abs_of_nonneg (sq_nonneg _), inv_pow, Real.sq_sqrt hp.le,
      inv_mul_lt_iff₀ hp] at h1
    linarith
  · exact (key 0 0 (by simp) (by simp)).2.1.le
  · have h1 := (key u v (hnorm u hu) (hnorm v hv)).2.2
    have hs : sphericalForm (g x) x u v =
        (1 - (fderiv ℝ axial x u ^ 2 + fderiv ℝ axial x v ^ 2)) / 2 := by
      simp only [sphericalForm, axisVector, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        hg.symm x v u, hu, hv, huv]
      ring
    have hK : sectionalCurvature g x u v = jetCurvatureForm (metricJet2 g x) u v := by
      rw [sectionalCurvature, hg.apply_curvature_swap hxV u v u v, neg_neg, hu, hv, huv,
        hg.apply_curvature_eq_jet hxV]
      simp
    simp only [neckErrors, abs_lt, show (metricJet2 g x).1 = g x from rfl, hs] at h1
    rw [hK]
    linarith [h1.1]

end Riemannian.MetricSurgery
