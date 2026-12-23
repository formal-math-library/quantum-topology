/-
The map that collapses the far side of a surgered neck into the cap.
-/
import Canon.Lemmas.Riemannian.Surgery.Metric.NeckControl
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Surgery does not increase lengths

In the coordinates of the cap the map is `x ↦ χ(x) x`, where `χ` passes from `1` at `|x|² = b` to
`0` at `|x|² = b e^{-N}`, linearly in `log |x|²` up to smoothing. It fixes the kept side, sends
the far side to the tip of the cap, and for a long enough collapse it does not increase lengths
from a metric close to the cylinder to the surgered metric.

* `Riemannian.MetricSurgery.mul_exp_logFactor_lt_one`, `capCoord_fderiv_collapse_le`.
* `Riemannian.MetricSurgery.exists_collapse`: the map and its properties.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Filter Set

set_option maxSynthPendingDepth 5

namespace Riemannian.MetricSurgery

open StandardCap
open Surgery (cylinder cylinder_apply)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : E}

/-- The factor `ρ e^{Q ρ}` between cap and cylinder has derivative `e^{Q ρ} (1 - ρ q)`. -/
theorem hasDerivAt_mul_exp_logFactor (ρ : ℝ) :
    HasDerivAt (fun t => t * Real.exp (logFactor t))
      (Real.exp (logFactor ρ) * (1 - ρ * rate ρ)) ρ :=
  ((hasDerivAt_id' ρ).mul (hasDerivAt_logFactor ρ).exp).congr_deriv (by ring)

/-- The factor `ρ e^{Q ρ}` increases. -/
theorem monotone_mul_exp_logFactor : Monotone fun t => t * Real.exp (logFactor t) :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_mul_exp_logFactor t).differentiableAt) fun t => by
    rw [(hasDerivAt_mul_exp_logFactor t).deriv]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (mul_rate_le_one t))

/-- Inside the unit ball the factor of the cap is less than one. -/
theorem mul_exp_logFactor_lt_one {ρ : ℝ} (hρ : ρ < 1) : ρ * Real.exp (logFactor ρ) < 1 := by
  have h := strictMonoOn_of_deriv_pos (convex_Iic (1 : ℝ))
    (f := fun t => t * Real.exp (logFactor t))
    (HasDerivAt.continuousOn fun t _ => hasDerivAt_mul_exp_logFactor t) (fun t ht => ?_)
    (mem_Iic.2 hρ.le) (mem_Iic.2 le_rfl) hρ
  · simpa [exp_logFactor_of_one_le le_rfl] using h
  · rw [interior_Iic] at ht
    rw [(hasDerivAt_mul_exp_logFactor t).deriv]
    refine mul_pos (Real.exp_pos _) ?_
    have h1 := glue_pos (sub_pos.2 ht)
    have h2 := add_glue_pos t
    rw [rate, ← div_eq_mul_inv, one_sub_div h2.ne']
    exact div_pos (by linarith) h2

/-- The conformal exponent of the cap decreases. -/
theorem logFactor_antitone : Antitone logFactor :=
  antitone_of_deriv_nonpos (fun t => (hasDerivAt_logFactor t).differentiableAt) fun t => by
    rw [(hasDerivAt_logFactor t).deriv]
    linarith [rate_pos t]

/-- The profile of the collapse of length `N` that ends at `|x|² = b`. -/
noncomputable def collapseWeight (b N : ℝ) (x : E) : ℝ :=
  Real.smoothTransition ((1 / N) * Real.log (‖x‖ ^ 2) + (1 - Real.log b / N))

/-- The collapse of length `N` that ends at `|x|² = b`. -/
noncomputable def collapse (b N : ℝ) (x : E) : E :=
  collapseWeight b N x • x

variable {b N : ℝ}

omit [InnerProductSpace ℝ E] in
/-- The weight is at most one. -/
theorem collapseWeight_le_one (b N : ℝ) (x : E) : collapseWeight b N x ≤ 1 :=
  Real.smoothTransition.le_one _

omit [InnerProductSpace ℝ E] in
/-- The weight is not negative. -/
theorem collapseWeight_nonneg (b N : ℝ) (x : E) : 0 ≤ collapseWeight b N x :=
  Real.smoothTransition.nonneg _

/-- The collapse does not increase norms. -/
theorem norm_collapse_le (b N : ℝ) (x : E) : ‖collapse b N x‖ ≤ ‖x‖ := by
  rw [collapse, norm_smul, Real.norm_eq_abs, abs_of_nonneg (collapseWeight_nonneg b N x)]
  exact mul_le_of_le_one_left (norm_nonneg x) (collapseWeight_le_one b N x)

/-- The collapse fixes the kept side. -/
theorem collapse_of_ge (hN : 0 < N) (hb : 0 < b) (hx : b ≤ ‖x‖ ^ 2) : collapse b N x = x := by
  rw [collapse, collapseWeight, Real.smoothTransition.one_of_one_le, one_smul]
  have h : 0 ≤ (1 / N) * (Real.log (‖x‖ ^ 2) - Real.log b) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (Real.log_le_log hb hx))
  rw [mul_sub, one_div_mul_eq_div, one_div_mul_eq_div] at h
  rw [one_div_mul_eq_div]
  linarith

/-- The collapse sends the far side to the tip. -/
theorem collapse_of_le (hN : 0 < N) (hb : 0 < b) (hx : ‖x‖ ^ 2 ≤ b * Real.exp (-N)) :
    collapse b N x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [collapse]
  rw [collapse, collapseWeight, Real.smoothTransition.zero_of_nonpos, zero_smul]
  have h := Real.log_le_log (by positivity) hx
  rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 / N by positivity)
  rw [mul_add, mul_neg, one_div_mul_cancel hN.ne', one_div_mul_eq_div N (Real.log b)] at h'
  linarith

/-- The collapse is smooth. -/
theorem contDiff_collapse (hN : 0 < N) (hb : 0 < b) : ContDiff ℝ ∞ (collapse (E := E) b N) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · refine contDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
      ((isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds
        (show ‖(0 : E)‖ ^ 2 < b * Real.exp (-N) by simpa using mul_pos hb (Real.exp_pos _)))
      fun w hw => collapse_of_le hN hb (le_of_lt hw))
  · exact ((Real.smoothTransition.contDiff.contDiffAt).comp z
      (((contDiffAt_const.mul ((contDiff_norm_sq ℝ).contDiffAt.log (norm_sq_ne_zero hz)))).add
        contDiffAt_const)).smul contDiffAt_id

/-- The differential of the collapse has norm at most the weight plus a multiple of `1/N`. -/
theorem norm_fderiv_collapse_le (hN : 0 < N) (hx : x ≠ 0) {C : ℝ}
    (hC : |deriv Real.smoothTransition
      ((1 / N) * Real.log (‖x‖ ^ 2) + (1 - Real.log b / N))| ≤ C) (u : E) :
    ‖fderiv ℝ (collapse b N) x u‖ ≤ (collapseWeight b N x + 2 * C / N) * ‖u‖ := by
  set t := (1 / N) * Real.log (‖x‖ ^ 2) + (1 - Real.log b / N)
  have hT : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t).hasDerivAt
  have h : HasFDerivAt (collapse b N) _ x :=
    (hT.comp_hasFDerivAt x (hasFDerivAt_log_norm_sq (1 / N) _ hx)).smul (hasFDerivAt_id x)
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, Function.comp_apply, smul_eq_mul,
    innerSL_apply_apply]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, collapseWeight,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  refine add_le_add le_rfl ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 * (1 / N) / ‖x‖ ^ 2 by positivity)]
  have hxu := abs_real_inner_le_norm x u
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  calc |deriv Real.smoothTransition t| * (2 * (1 / N) / ‖x‖ ^ 2 * |⟪x, u⟫|) * ‖x‖
      ≤ C * (2 * (1 / N) / ‖x‖ ^ 2 * (‖x‖ * ‖u‖)) * ‖x‖ := by gcongr
    _ = 2 * C / N * ‖u‖ := by field_simp [norm_ne_zero_iff.2 hx]

/-- The surgered metric is at most a multiple of the cap where the old metric is close to the
cylinder. -/
theorem surgered_le_capCoord {a : ℝ} (hab : a < b) (hb1 : b ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E} (hy : ‖y‖ ^ 2 ≤ b)
    (hclose : a ≤ ‖y‖ ^ 2 → ‖g y - cylinder y‖ ≤ δ) (v : E) :
    surgered a b g y v v ≤ (1 + δ) * capCoord y v v := by
  have hcap : 0 ≤ capCoord y v v := by
    rw [capCoord_apply, real_inner_self_eq_norm_sq]
    positivity
  rcases lt_or_ge (‖y‖ ^ 2) a with h | h
  · rw [surgered_of_le hab h.le]
    exact le_mul_of_one_le_left hcap (by linarith)
  · have h1 := (g y - cylinder y).le_opNorm₂ v v
    rw [Real.norm_eq_abs] at h1
    have h1' := (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hclose h) (norm_nonneg v)) (norm_nonneg v)))
    have hl : 0 ≤ capFactor y := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hw0 : 0 ≤ weight a b y := Real.smoothTransition.nonneg _
    have hw1 : weight a b y ≤ 1 := Real.smoothTransition.le_one _
    simp only [surgered, add_apply, smul_apply, smul_eq_mul, add_mul, one_mul, add_le_add_iff_left]
    refine (mul_le_mul_of_nonneg_left h1' (mul_nonneg hw0 hl)).trans ?_
    rw [capCoord_apply, real_inner_self_eq_norm_mul_norm, capFactor]
    have h2 : weight a b y * ‖y‖ ^ 2 ≤ 2 := by nlinarith [sq_nonneg ‖y‖]
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg (mul_nonneg (Real.exp_pos
      (logFactor (‖y‖ ^ 2))).le hδ) (mul_self_nonneg ‖v‖))]

/-- The cylinder is not negative. -/
theorem cylinder_self_nonneg (x u : E) : 0 ≤ cylinder x u u := by
  rw [cylinder_apply, real_inner_self_eq_norm_mul_norm]
  positivity

/-- The cap after the collapse against the cylinder. -/
theorem capCoord_fderiv_collapse_le {θ C : ℝ} (hx : x ≠ 0) (hxb : ‖x‖ ^ 2 ≤ b) (hb : b ≤ 1)
    (hC : 0 ≤ C) (hN : 0 < N) (hθ : 0 ≤ θ) (hθ2 : b * Real.exp (logFactor b) ≤ θ ^ 2) {u v : E}
    (hv : ‖v‖ ≤ (collapseWeight b N x + 2 * C / N) * ‖u‖) :
    capCoord (collapse b N x) v v ≤
      (θ + Real.exp (logFactor 0 / 2) * (2 * C / N)) ^ 2 * cylinder x u u := by
  have hχ := collapseWeight_nonneg b N x
  set y := collapse b N x with hy
  set L := Real.exp (logFactor (‖y‖ ^ 2) / 2) with hL
  have hL2 : L ^ 2 = Real.exp (logFactor (‖y‖ ^ 2)) := by
    rw [hL, ← Real.exp_nat_mul]
    norm_num
    ring_nf
  have hy' : ‖x‖ * collapseWeight b N x = ‖y‖ := by
    rw [hy, collapse, norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ, mul_comm]
  have hyb : ‖y‖ ^ 2 ≤ b :=
    (pow_le_pow_left₀ (norm_nonneg y) (norm_collapse_le b N x) 2).trans hxb
  have e1 : L * ‖y‖ ≤ θ := by
    refine (pow_le_pow_iff_left₀ (by positivity) hθ two_ne_zero).1 (le_trans ?_ hθ2)
    rw [mul_pow, hL2, mul_comm]
    exact monotone_mul_exp_logFactor hyb
  have hx1 : ‖x‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).1 (hxb.trans hb)
  have e2 : L * (‖x‖ * (2 * C / N)) ≤ Real.exp (logFactor 0 / 2) * (1 * (2 * C / N)) := by
    gcongr
    exact Real.exp_le_exp.2 (by linarith [logFactor_antitone (sq_nonneg ‖y‖)])
  have h3 : L * (‖x‖ * ‖v‖) ≤ (θ + Real.exp (logFactor 0 / 2) * (2 * C / N)) * ‖u‖ := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (norm_nonneg x))
      (Real.exp_pos _).le) ?_
    rw [← mul_assoc ‖x‖, ← mul_assoc, mul_add ‖x‖, hy', mul_add L]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u)
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  rw [mul_pow, mul_pow, mul_pow, hL2] at h4
  rw [capCoord_apply, cylinder_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    show ∀ A : ℝ, A * (2 / ‖x‖ ^ 2 * ‖u‖ ^ 2) = 2 * (A * ‖u‖ ^ 2) / ‖x‖ ^ 2 from fun A => by ring,
    le_div_iff₀ (pow_pos (norm_pos_iff.2 hx) 2)]
  linarith

/-- **A collapse that does not increase lengths.** For radii `0 < a < b < 1` there are a smooth map
that fixes `b ≤ |x|²` and is `0` on a ball, a radius and a closeness such that, if `g` is close to
the cylinder in value from that radius to `b`, the map does not increase lengths from `g` to the
surgered metric. -/
theorem exists_collapse {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ (h : E → E) (r δ : ℝ), 0 < r ∧ r ≤ a ∧ 0 < δ ∧ ContDiff ℝ ∞ h ∧
      (∀ x, b ≤ ‖x‖ ^ 2 → h x = x) ∧ (∀ x, ‖x‖ ^ 2 ≤ r → h x = 0) ∧ (∀ x, ‖h x‖ ≤ ‖x‖) ∧
      ∀ (g : E → E →L[ℝ] E →L[ℝ] ℝ) (V : Set E), IsMetricOn g V →
        (∀ z : E, r ≤ ‖z‖ ^ 2 → ‖z‖ ^ 2 ≤ b → ‖g z - cylinder z‖ ≤ δ) →
        ∀ x ∈ V, ∀ u, surgered a b g (h x) (fderiv ℝ h x u) (fderiv ℝ h x u) ≤ g x u u := by
  have hb0 : 0 < b := ha.trans hab
  set θ := √(b * Real.exp (logFactor b)) with hθ
  have hθ0 : 0 ≤ θ := Real.sqrt_nonneg _
  have hθ1 : θ < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using mul_exp_logFactor_lt_one hb)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (left_mem_Icc.2 zero_le_one))
  set K := Real.exp (logFactor 0 / 2)
  set N := max (K * (2 * C) * (2 / (1 - θ))) (max 1 (Real.log (b / a))) + 1 with hN
  have hN1 : 1 ≤ N := by
    have := le_max_left (1 : ℝ) (Real.log (b / a))
    have := le_max_right (K * (2 * C) * (2 / (1 - θ))) (max 1 (Real.log (b / a)))
    linarith
  have hN0 : 0 < N := by linarith
  set μ := ((1 + θ) / 2) ^ 2 with hμ
  have hμ1 : μ < 1 := by rw [hμ]; nlinarith
  set δ := (1 - μ) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set r := b * Real.exp (-N) with hr
  have hra : r ≤ a := by
    have h1 : Real.log (b / a) ≤ N := by
      have := le_max_right (1 : ℝ) (Real.log (b / a))
      have := le_max_right (K * (2 * C) * (2 / (1 - θ))) (max 1 (Real.log (b / a)))
      linarith
    have h2 := Real.exp_le_exp.2 h1
    rw [Real.exp_log (div_pos hb0 ha), div_le_iff₀ ha] at h2
    rw [hr, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  refine ⟨collapse b N, r, δ, by positivity, hra, hδ0, contDiff_collapse hN0 hb0,
    fun x hx => collapse_of_ge hN0 hb0 hx, fun x hx => collapse_of_le hN0 hb0 hx,
    norm_collapse_le b N, fun g V hg hclose x hxV u => ?_⟩
  rcases lt_or_ge b (‖x‖ ^ 2) with hxb | hxb
  · -- the kept side
    rw [Filter.EventuallyEq.fderiv_eq (eventually_of_mem
      ((isOpen_lt continuous_const (continuous_norm.pow 2)).mem_nhds hxb)
      fun z (hz : b < ‖z‖ ^ 2) => collapse_of_ge hN0 hb0 hz.le), fderiv_fun_id,
      collapse_of_ge hN0 hb0 hxb.le]
    exact surgered_le ha hab hg hxV hxb.le u
  rcases lt_or_ge (‖x‖ ^ 2) r with hxr | hxr
  · -- the far side
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ : E => (0 : E)) (eventually_of_mem
      ((isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds hxr)
      fun z (hz : ‖z‖ ^ 2 < r) => collapse_of_le hN0 hb0 hz.le), fderiv_const_apply]
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · simpa using (hg.pos x hxV u hu).le
  have hr0 : 0 < r := by positivity
  have hx0 : x ≠ 0 := fun h => by simp [h] at hxr; linarith
  -- the arguments of the profile lie in the unit interval
  have hl1 := Real.log_le_log (by positivity) hxb
  have hl2 := Real.log_le_log hr0 hxr
  rw [hr, Real.log_mul hb0.ne' (Real.exp_pos _).ne', Real.log_exp] at hl2
  have ht : (1 / N) * Real.log (‖x‖ ^ 2) + (1 - Real.log b / N) ∈ Icc (0 : ℝ) 1 := by
    have e : (1 / N) * Real.log (‖x‖ ^ 2) + (1 - Real.log b / N) =
        (Real.log (‖x‖ ^ 2) - Real.log b + N) / N := by field_simp; ring
    rw [e, mem_Icc, le_div_iff₀ hN0, div_le_iff₀ hN0]
    exact ⟨by linarith, by linarith⟩
  have hD := norm_fderiv_collapse_le (b := b) hN0 hx0 (by simpa using hC _ ht) u
  set y := collapse b N x with hy
  have hyx : ‖y‖ ≤ ‖x‖ := norm_collapse_le b N x
  have hyb : ‖y‖ ^ 2 ≤ b := (pow_le_pow_left₀ (norm_nonneg y) hyx 2).trans hxb
  have h1 := surgered_le_capCoord hab hb.le hδ0.le hyb
    (fun h => hclose y (hra.trans h) hyb) (fderiv ℝ (collapse b N) x u)
  have h2 : capCoord y (fderiv ℝ (collapse b N) x u) (fderiv ℝ (collapse b N) x u) ≤
      μ * cylinder x u u := by
    refine (capCoord_fderiv_collapse_le (θ := θ) hx0 hxb hb.le hC0 hN0 hθ0
      (by rw [hθ, Real.sq_sqrt (by positivity)]) hD).trans
      (mul_le_mul_of_nonneg_right ?_ (cylinder_self_nonneg x u))
    rw [hμ]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have e2 : Real.exp (logFactor 0 / 2) * (2 * C / N) ≤ (1 - θ) / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hN0, ← div_le_iff₀' (by linarith),
        show K * (2 * C) / ((1 - θ) / 2) = K * (2 * C) * (2 / (1 - θ)) by
          rw [div_div_eq_mul_div]; ring]
      have := le_max_left (K * (2 * C) * (2 / (1 - θ))) (max 1 (Real.log (b / a)))
      linarith
    linarith
  have h5 : (1 - δ) * cylinder x u u ≤ g x u u := by
    have h6 := (g x - cylinder x).le_opNorm₂ u u
    rw [Real.norm_eq_abs, sub_apply, sub_apply, abs_le] at h6
    have h7 : ‖u‖ * ‖u‖ ≤ cylinder x u u := by
      rw [cylinder_apply, real_inner_self_eq_norm_mul_norm]
      exact le_mul_of_one_le_left (mul_self_nonneg _)
        ((one_le_div (by positivity)).2 (by linarith))
    have h8 := mul_le_mul_of_nonneg_right (hclose x hxr hxb) (mul_self_nonneg ‖u‖)
    nlinarith [mul_le_mul_of_nonneg_left h7 hδ0.le]
  refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))).trans (le_trans ?_ h5)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (cylinder_self_nonneg x u)
  rw [hδ]
  nlinarith

end Riemannian.MetricSurgery
