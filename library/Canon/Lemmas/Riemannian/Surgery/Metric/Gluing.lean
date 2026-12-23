/-
Gluing the standard cap to a metric close to the cylinder.
-/
import Canon.Lemmas.Riemannian.LocalModels
import Canon.Lemmas.Riemannian.Surgery.Metric.CapDeficit
import Canon.Lemmas.Riemannian.Surgery.Metric.CurvatureStability
import Canon.Lemmas.Riemannian.Surgery.Necks.Basic
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapMetric
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The surgered metric in the coordinates of the cap

Let `g` be a metric on an open set `V` that contains the annulus where gluing happens, and let
`λ = e^{-2f}` be the factor with `cap = λ cylinder`. The surgered metric is
`cap + η(|x|²) λ (g - cylinder)`: the cap for `|x|² ≤ a`, the bent metric `e^{-2f} g` for
`b ≤ |x|²`, and `g` itself outside the unit sphere.

* `Riemannian.MetricSurgery.surgered`, `isMetricOn_surgered`, `surgered_eventuallyEq`.
* `Riemannian.MetricSurgery.surgered_le`: the new metric is at most the old one where it is bent.
* `Riemannian.MetricSurgery.exists_sectionalCurvature_surgered_pos`: on a smaller ball the new
  metric has positive sectional curvature, if `g` is close enough to the cylinder.
-/

open scoped ContDiff Topology
open Filter Set

set_option maxSynthPendingDepth 5

namespace Riemannian.MetricSurgery

open StandardCap
open Surgery (cylinder cylinder_apply)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The factor `e^{-2f}` between the cap and the cylinder. -/
noncomputable def capFactor (x : E) : ℝ := ‖x‖ ^ 2 * Real.exp (logFactor (‖x‖ ^ 2))

/-- The axial coordinate of the cylinder. -/
noncomputable def axial (x : E) : ℝ := -(Real.log (‖x‖ ^ 2) / √2)

/-- The weight of the old metric in the gluing. -/
noncomputable def weight (a b : ℝ) (x : E) : ℝ :=
  Real.smoothTransition ((‖x‖ ^ 2 - a) / (b - a))

/-- The surgered metric in the coordinates of the cap. -/
noncomputable def surgered (a b : ℝ) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  capCoord x + (weight a b x * capFactor x) • (g x - cylinder x)

variable {a b : ℝ} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {V : Set E} {x : E}

/-- The cap is `capFactor` times the cylinder. -/
theorem capFactor_smul_cylinder (hx : x ≠ 0) : capFactor x • cylinder x = capCoord x := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  simp only [smul_apply, smul_eq_mul, cylinder_apply, capCoord_apply, capFactor]
  field_simp [norm_ne_zero_iff.2 hx]

omit [InnerProductSpace ℝ E] in
/-- The factor of the cap is `e^{-2f}` at the axial coordinate. -/
theorem capFactor_eq (hx : x ≠ 0) : capFactor x = Real.exp (-(2 * deficit (axial x))) := by
  have h : 0 < ‖x‖ ^ 2 := by positivity
  have := two_mul_exp_logFactor h
  rw [capFactor, axial]
  field_simp at this
  linarith

omit [InnerProductSpace ℝ E] in
/-- The factor of the cap is at most one. -/
theorem capFactor_le_one (x : E) : capFactor x ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [capFactor]
  · rw [capFactor_eq hx, Real.exp_le_one_iff]
    linarith [deficit_nonneg (axial x)]

omit [InnerProductSpace ℝ E] in
/-- The weight vanishes inside. -/
theorem weight_of_le (hab : a < b) (hx : ‖x‖ ^ 2 ≤ a) : weight a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

omit [InnerProductSpace ℝ E] in
/-- The weight is one outside. -/
theorem weight_of_ge (hab : a < b) (hx : b ≤ ‖x‖ ^ 2) : weight a b x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The surgered metric is the cap inside. -/
theorem surgered_of_le (hab : a < b) (hx : ‖x‖ ^ 2 ≤ a) : surgered a b g x = capCoord x := by
  simp [surgered, weight_of_le hab hx]

/-- The surgered metric is `capFactor` times the old one outside. -/
theorem surgered_of_ge (ha : 0 < a) (hab : a < b) (hx : b ≤ ‖x‖ ^ 2) :
    surgered a b g x = capFactor x • g x := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx; linarith
  rw [surgered, weight_of_ge hab hx, one_mul, ← capFactor_smul_cylinder hx0, ← smul_add,
    add_sub_cancel]

/-- Outside the unit sphere nothing changes. -/
theorem surgered_of_one_le (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (hx : 1 ≤ ‖x‖ ^ 2) :
    surgered a b g x = g x := by
  rw [surgered_of_ge ha hab (hb.trans hx), capFactor, exp_logFactor_of_one_le hx,
    mul_inv_cancel₀ (by linarith), one_smul]

/-- Near a point outside the gluing the surgered metric is the bent one, `e^{-2 f} g`. -/
theorem surgered_eventuallyEq (ha : 0 < a) (hab : a < b) (hx : b < ‖x‖ ^ 2) :
    surgered a b g =ᶠ[𝓝 x] ConformalChange.metric g fun z => -deficit (axial z) := by
  filter_upwards [(isOpen_lt continuous_const (continuous_norm.pow 2)).mem_nhds hx] with z hz
  have hz' : b < ‖z‖ ^ 2 := hz
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz'; linarith
  rw [surgered_of_ge ha hab hz'.le, capFactor_eq hz0, ConformalChange.metric, mul_neg]

/-- The weight is smooth. -/
theorem contDiff_weight (a b : ℝ) : ContDiff ℝ ∞ (weight (E := E) a b) :=
  Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

/-- The factor of the cap is smooth. -/
theorem contDiff_capFactor : ContDiff ℝ ∞ (capFactor (E := E)) :=
  (contDiff_norm_sq ℝ).mul (contDiff_logFactor.comp (contDiff_norm_sq ℝ)).exp

/-- The cylinder is smooth away from the origin. -/
theorem contDiffOn_cylinder : ContDiffOn ℝ ∞ (cylinder (E := E)) {0}ᶜ :=
  ((contDiffOn_const.div (contDiff_norm_sq ℝ).contDiffOn fun _ hz =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 hz))).smul contDiffOn_const

/-- **The surgered metric is a metric** on `V` together with the ball `|x|² < a`. -/
theorem isMetricOn_surgered (hab : a < b) (hg : IsMetricOn g V) :
    IsMetricOn (surgered a b g) ({z | ‖z‖ ^ 2 < a} ∪ (V ∩ {0}ᶜ)) where
  isOpen := (isOpen_lt (continuous_norm.pow 2) continuous_const).union
    (hg.isOpen.inter isOpen_compl_singleton)
  contDiffOn := by
    rintro z (hz | ⟨hzV, hz0⟩)
    · refine ContDiffAt.contDiffWithinAt ?_
      exact (isMetricOn_capCoord.contDiffAt (mem_univ z)).congr_of_eventuallyEq
        (eventually_of_mem ((isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds hz)
          fun w (hw : ‖w‖ ^ 2 < a) => surgered_of_le hab hw.le)
    · refine ContDiffAt.contDiffWithinAt ?_
      exact (isMetricOn_capCoord.contDiffAt (mem_univ z)).add
        (((contDiff_weight a b).mul contDiff_capFactor).contDiffAt.smul
          ((hg.contDiffAt hzV).sub
            (contDiffOn_cylinder.contDiffAt (isOpen_compl_singleton.mem_nhds hz0))))
  symm z u v := by
    simp only [surgered, add_apply, smul_apply, sub_apply, cylinder_apply, hg.symm z u v,
      isMetricOn_capCoord.symm z u v, real_inner_comm u v]
  pos := by
    rintro z (hz | ⟨hzV, hz0⟩) u hu
    · rw [surgered_of_le hab (show ‖z‖ ^ 2 < a from hz).le]
      exact isMetricOn_capCoord.pos z (mem_univ z) u hu
    · have hcap := isMetricOn_capCoord.pos z (mem_univ z) u hu
      have hg0 := hg.pos z hzV u hu
      have hl : 0 < capFactor z := mul_pos (pow_pos (norm_pos_iff.2 hz0) 2) (Real.exp_pos _)
      have hw0 : 0 ≤ weight a b z := Real.smoothTransition.nonneg _
      have hw1 : weight a b z ≤ 1 := Real.smoothTransition.le_one _
      have e : capFactor z * cylinder z u u = capCoord z u u := by
        rw [← capFactor_smul_cylinder hz0]
        rfl
      simp only [surgered, add_apply, smul_apply, sub_apply, smul_eq_mul]
      rw [← e] at hcap ⊢
      nlinarith [mul_nonneg hw0 (mul_pos hl hg0).le, mul_nonneg (sub_nonneg.2 hw1) hcap.le,
        mul_pos hl hg0]

/-- Where the metric is bent, the surgered metric is at most the old one: the identity does not
increase lengths. -/
theorem surgered_le (ha : 0 < a) (hab : a < b) (hg : IsMetricOn g V) (hV : x ∈ V)
    (hx : b ≤ ‖x‖ ^ 2) (u : E) : surgered a b g x u u ≤ g x u u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [surgered_of_ge ha hab hx]
    exact mul_le_of_le_one_left (hg.pos x hV u hu).le (capFactor_le_one x)

/-- A product with a fixed smooth factor is small with any number of derivatives where the other
factor is. -/
theorem exists_norm_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : E → ℝ}
    (hμ : ContDiff ℝ ∞ μ) {S : Set E} (hS : IsCompact S) (N : ℕ) :
    ∃ C ≥ 0, ∀ (w : E → F) (W : Set E), IsOpen W → ContDiffOn ℝ ∞ w W → ∀ x ∈ S, x ∈ W → ∀ δ,
      (∀ k ≤ N, ‖iteratedFDeriv ℝ k w x‖ ≤ δ) →
      ∀ k ≤ N, ‖iteratedFDeriv ℝ k (fun z => μ z • w z) x‖ ≤ C * δ := by
  have hc : ∀ i : ℕ, ∃ B, ∀ z ∈ S, ‖iteratedFDeriv ℝ i μ z‖ ≤ B := fun i => by
    obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn
      (hμ.continuous_iteratedFDeriv (m := i) (WithTop.coe_le_coe.2 le_top)).continuousOn
    exact ⟨B, hB⟩
  choose B hB using hc
  set M := ∑ i ∈ Finset.range (N + 1), |B i| with hMdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨2 ^ N * M, by positivity, fun w W hW hw x hxS hxW δ hδ k hk => ?_⟩
  have hk' : ((k : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have h := norm_iteratedFDerivWithin_smul_le hμ.contDiffOn hw hW.uniqueDiffOn hxW hk'
  simp only [iteratedFDerivWithin_of_isOpen _ hW hxW] at h
  refine h.trans ?_
  have hM : ∀ i ≤ N, ‖iteratedFDeriv ℝ i μ x‖ ≤ M := fun i hi =>
    (hB i x hxS).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i|)
      (fun i _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 (Nat.zero_le N))
  refine (Finset.sum_le_sum (g := fun i => (k.choose i : ℝ) * M * δ) fun i hi => ?_).trans ?_
  · rw [Finset.mem_range] at hi
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hM i (by omega)) (Nat.cast_nonneg _))
      (hδ (k - i) (by omega)) (norm_nonneg _) (by positivity)
  · rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
      Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk) hM0) hδ0

/-- Bounds on the derivatives of a difference up to the second bound the differences of the
2-jets. -/
theorem norm_jet_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f h : E → F}
    {W : Set E} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (hh : ContDiffOn ℝ ∞ h W) (hx : x ∈ W)
    {δ : ℝ} (hd : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun z => f z - h z) x‖ ≤ δ) :
    ‖f x - h x‖ ≤ δ ∧ ‖fderiv ℝ f x - fderiv ℝ h x‖ ≤ δ ∧
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ h) x‖ ≤ δ := by
  have h0 := hd 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero] at h0
  have h1 : ∀ z ∈ W, fderiv ℝ (fun z => f z - h z) z = fderiv ℝ f z - fderiv ℝ h z := fun z hz =>
    fderiv_fun_sub ((hf.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
      ((hh.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
  refine ⟨h0, ?_, ?_⟩
  · rw [← h1 x hx, ← norm_iteratedFDeriv_one]
    exact hd 1 (by norm_num)
  · rw [← fderiv_fun_sub
      (((hf.contDiffAt (hW.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
      (((hh.contDiffAt (hW.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)),
      ← Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hW.mem_nhds hx) h1),
      ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hd 2 le_rfl

/-- **The cap part of a surgery has positive curvature**: for a radius inside the unit ball, if
`g` is close to the cylinder with two derivatives on the annulus, the surgered metric has
positive sectional curvature on the ball. -/
theorem exists_sectionalCurvature_surgered_pos [FiniteDimensional ℝ E] (ha : 0 < a) (hab : a < b)
    {c : ℝ} (hc : c < 1) :
    ∃ δ > 0, ∀ (g : E → E →L[ℝ] E →L[ℝ] ℝ) (V : Set E), IsMetricOn g V →
      {z : E | a ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ c} ⊆ V →
      (∀ z : E, a ≤ ‖z‖ ^ 2 → ‖z‖ ^ 2 ≤ c → ∀ k ≤ 2,
        ‖iteratedFDeriv ℝ k (fun w => g w - cylinder w) z‖ ≤ δ) →
      ∀ x : E, ‖x‖ ^ 2 ≤ c → ∀ u v : E, LinearIndependent ℝ ![u, v] →
        0 < sectionalCurvature (surgered a b g) x u v := by
  have hball : IsCompact {z : E | ‖z‖ ^ 2 ≤ c} := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_norm.pow 2) continuous_const)
      ((Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset fun z hz => ?_)
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg z, show ‖z‖ ^ 2 ≤ c from hz]
  have hone : ∀ z : E, ‖z‖ ^ 2 ≤ c → ‖z‖ < 1 := fun z hz => by nlinarith [norm_nonneg z]
  obtain ⟨η, hη, hstab⟩ := exists_forall_sectionalCurvature_pos isMetricOn_capCoord hball
    (subset_univ _) fun z hz u v => sectionalCurvature_capCoord_pos (hone z hz)
  obtain ⟨C, hC, hCb⟩ := exists_norm_smul_le (F := E →L[ℝ] E →L[ℝ] ℝ)
    (μ := fun z : E => weight a b z * capFactor z) ((contDiff_weight a b).mul contDiff_capFactor)
    hball 2
  refine ⟨η / (C + 1), by positivity, fun g V hg hV hclose x hxc u v huv => ?_⟩
  rcases lt_or_ge (‖x‖ ^ 2) a with hxa | hxa
  · rw [LocalModels.sectionalCurvature_congr (eventually_of_mem
      ((isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds hxa)
      fun w (hw : ‖w‖ ^ 2 < a) => surgered_of_le hab hw.le)]
    exact sectionalCurvature_capCoord_pos (hone x hxc) huv
  have hx0 : x ≠ 0 := fun h => by simp [h] at hxa; linarith
  have hxV : x ∈ V := hV ⟨hxa, hxc⟩
  have hm := isMetricOn_surgered hab hg
  set W := V ∩ ({0}ᶜ : Set E)
  have hW : IsOpen W := hg.isOpen.inter isOpen_compl_singleton
  have hw : ContDiffOn ℝ ∞ (fun w => g w - cylinder w) W :=
    (hg.contDiffOn.mono inter_subset_left).sub (contDiffOn_cylinder.mono inter_subset_right)
  set D := fun z : E => (weight a b z * capFactor z) • (g z - cylinder z)
  set η' := C * (η / (C + 1))
  have hη' : η' < η := by
    show C * (η / (C + 1)) < η
    rw [mul_div_assoc', div_lt_iff₀ (by linarith), mul_comm η]
    exact mul_lt_mul_of_pos_right (lt_add_one C) hη
  have hb2 : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k D x‖ ≤ η' :=
    hCb _ W hW hw x hxc ⟨hxV, hx0⟩ _ (hclose x hxa hxc)
  have hcap : ContDiffOn ℝ ∞ (capCoord (E := E)) W :=
    isMetricOn_capCoord.contDiffOn.mono (subset_univ _)
  obtain ⟨h0, h1, h2⟩ := norm_jet_sub_le (f := surgered a b g) hW
    (hm.contDiffOn.mono fun z hz => Or.inr hz) hcap (δ := η') (x := x) ⟨hxV, hx0⟩ fun k hk => by
      rw [show (fun z => surgered a b g z - capCoord z) = D from
        funext fun z => add_sub_cancel_left _ _]
      exact hb2 k hk
  exact hstab _ _ hm x hxc (Or.inr ⟨hxV, hx0⟩) (lt_of_le_of_lt h0 hη') (lt_of_le_of_lt h1 hη')
    (lt_of_le_of_lt h2 hη') u v huv

end Riemannian.MetricSurgery
