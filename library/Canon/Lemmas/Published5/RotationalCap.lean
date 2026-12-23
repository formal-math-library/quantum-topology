/-
Round cylinders closed by a ball, as conformal metrics on three-space.
-/
import Canon.Lemmas.Published5.RadialMetric
import Canon.Lemmas.Published5.VectorSpaceMetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Closing a round cylinder

* `Published5.capFactor ψ`: the function `f` with `f(1) = 2` and `f' = -ψ f`.
* `Published5.closing a k`: a smooth function `ψ` that is `1 / s` for `s ≥ a`; the metric
  `f(|y|²) |dy|²` is then the cylinder `2 |dy|² / |y|²` for `|y|² ≥ a`, closed by a ball.
-/

open scoped Topology ContDiff Manifold
open Bundle Filter Set

namespace Published5

/-- The function with value `2` at `1` and logarithmic derivative `-ψ`. -/
noncomputable def capFactor (ψ : ℝ → ℝ) (q : ℝ) : ℝ := 2 * Real.exp (-∫ s in (1 : ℝ)..q, ψ s)

variable {ψ : ℝ → ℝ} {q : ℝ}

/-- The function `capFactor` is positive. -/
theorem capFactor_pos (ψ : ℝ → ℝ) (q : ℝ) : 0 < capFactor ψ q := mul_pos two_pos (Real.exp_pos _)

/-- The differential equation for `capFactor`. -/
theorem hasDerivAt_capFactor (hψ : Continuous ψ) (q : ℝ) :
    HasDerivAt (capFactor ψ) (-ψ q * capFactor ψ q) q := by
  have h : HasDerivAt (capFactor ψ) (2 * (Real.exp (-∫ s in (1 : ℝ)..q, ψ s) * -ψ q)) q :=
    (hψ.integral_hasStrictDerivAt 1 q).hasDerivAt.neg.exp.const_mul 2
  refine h.congr_deriv ?_
  rw [capFactor]
  ring

/-- The function `capFactor` is smooth. -/
theorem contDiff_capFactor (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (capFactor ψ) := by
  have h : ContDiff ℝ ∞ fun q => ∫ s in (1 : ℝ)..q, ψ s := by
    rw [contDiff_infty_iff_deriv]
    have hd (q : ℝ) := (hψ.continuous.integral_hasStrictDerivAt 1 q).hasDerivAt
    exact ⟨fun q => (hd q).differentiableAt, by rwa [funext fun q => (hd q).deriv]⟩
  exact contDiff_const.mul h.neg.exp

/-- The value of `capFactor ψ` at `q` depends only on `ψ` between `1` and `q`. -/
theorem capFactor_congr {ψ' : ℝ → ℝ} (h : EqOn ψ ψ' (uIcc 1 q)) :
    capFactor ψ q = capFactor ψ' q := by
  rw [capFactor, capFactor, intervalIntegral.integral_congr h]

/-- The conformal metric with factor `capFactor ψ` on a Euclidean space. -/
theorem exists_metric_capFactor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hψ : ContDiff ℝ ∞ ψ) :
    ∃ G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : E => TangentSpace 𝓘(ℝ, E) x),
      ∀ y : E, G.inner y = radialMetric (capFactor ψ) y :=
  have h : Riemannian.IsMetricOn (radialMetric (capFactor ψ) : E → E →L[ℝ] E →L[ℝ] ℝ) univ :=
    isMetricOn_radialMetric isOpen_univ (fun _ _ => (contDiff_capFactor hψ).contDiffAt)
      fun _ _ => capFactor_pos ψ _
  exists_metric_inner_eq (contDiffOn_univ.1 h.contDiffOn) h.symm fun y => h.pos y (mem_univ y)

/-- Where the logarithmic derivative is `-1 / s` the function is `2 / q`. -/
theorem capFactor_eq (h0 : 0 < q) (h : ∀ s ∈ uIcc 1 q, ψ s = s⁻¹) : capFactor ψ q = 2 / q := by
  rw [capFactor, intervalIntegral.integral_congr h, integral_inv_of_pos one_pos h0, div_one,
    Real.exp_neg, Real.exp_log h0]
  rfl

/-- A smooth function that vanishes near the origin may be divided by its argument. -/
theorem contDiff_mul_inv {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) {b : ℝ} (hb : 0 < b)
    (h0 : ∀ s < b, τ s = 0) : ContDiff ℝ ∞ fun s => τ s * s⁻¹ := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases lt_or_ge s b with hs | hs
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with t ht
    rw [h0 t ht, zero_mul]
  · exact hτ.contDiffAt.mul (contDiffAt_inv ℝ (hb.trans_le hs).ne')

/-- The step from `0` to `1` between `a / 2` and `a (1 / 2 + 1 / k)`. -/
noncomputable def closingStep (a k s : ℝ) : ℝ := Real.smoothTransition (k * (s / a - 1 / 2))

/-- A function that is `1 / s` for `s ≥ a` and `1 / (2 a)` for `s ≤ a / 2`. -/
noncomputable def closing (a k s : ℝ) : ℝ :=
  (1 - closingStep a k s) / (2 * a) + closingStep a k s * s⁻¹

variable {a k s : ℝ}

/-- The step is smooth. -/
theorem contDiff_closingStep (a k : ℝ) : ContDiff ℝ ∞ (closingStep a k) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The step is `0` up to `a / 2`. -/
theorem closingStep_eq_zero (ha : 0 < a) (hk : 0 ≤ k) (hs : s ≤ a / 2) : closingStep a k s = 0 :=
  Real.smoothTransition.zero_of_nonpos <| mul_nonpos_of_nonneg_of_nonpos hk <| sub_nonpos.2 <|
    (div_le_iff₀ ha).2 (by linarith)

/-- The step is `1` from `a` on. -/
theorem closingStep_eq_one (ha : 0 < a) (hk : 2 ≤ k) (hs : a ≤ s) : closingStep a k s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have := (one_le_div ha).2 hs
  nlinarith

/-- The function `closing a k` is smooth. -/
theorem contDiff_closing (ha : 0 < a) (hk : 0 ≤ k) : ContDiff ℝ ∞ (closing a k) :=
  ((contDiff_const.sub (contDiff_closingStep a k)).div_const _).add
    (contDiff_mul_inv (contDiff_closingStep a k) (half_pos ha) fun _ hs =>
      closingStep_eq_zero ha hk hs.le)

/-- The function `closing a k` is `1 / s` for `s ≥ a`. -/
theorem closing_eq_inv (ha : 0 < a) (hk : 2 ≤ k) (hs : a ≤ s) : closing a k s = s⁻¹ := by
  rw [closing, closingStep_eq_one ha hk hs]
  simp

/-- The function `s ψ(s)` without division. -/
theorem mul_closing (ha : 0 < a) (hk : 0 ≤ k) (s : ℝ) :
    s * closing a k s = (1 - closingStep a k s) * s / (2 * a) + closingStep a k s := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [closingStep_eq_zero ha hk (half_pos ha).le]
    simp
  · rw [closing]
    field_simp

/-- There are metrics on a Euclidean space that are the cylinder `c |dy|² / |y|²` for `|y|² ≥ a`. -/
theorem exists_metric_eq_div {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {c : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∃ G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : E => TangentSpace 𝓘(ℝ, E) x),
      ∀ y : E, a ≤ ‖y‖ ^ 2 → G.inner y = radialMetric (fun q => c / q) y := by
  have hψ := contDiff_closing (k := 2) (lt_min ha one_pos) zero_le_two
  let f (q : ℝ) : ℝ := c / 2 * capFactor (closing (min a 1) 2) q
  have h : Riemannian.IsMetricOn (radialMetric f : E → E →L[ℝ] E →L[ℝ] ℝ) univ :=
    isMetricOn_radialMetric isOpen_univ
      (fun _ _ => (contDiff_const.mul (contDiff_capFactor hψ)).contDiffAt)
      fun _ _ => mul_pos (half_pos hc) (capFactor_pos _ _)
  obtain ⟨G, hG⟩ := exists_metric_inner_eq (contDiffOn_univ.1 h.contDiffOn) h.symm fun y =>
    h.pos y (mem_univ y)
  refine ⟨G, fun y hy => (hG y).trans ?_⟩
  have h0 : 0 < ‖y‖ ^ 2 := ha.trans_le hy
  have : f (‖y‖ ^ 2) = c / ‖y‖ ^ 2 := by
    rw [show f (‖y‖ ^ 2) = c / 2 * capFactor _ (‖y‖ ^ 2) from rfl, capFactor_eq h0 fun s hs => ?_]
    · field_simp
    · exact closing_eq_inv (lt_min ha one_pos) le_rfl
        ((le_min ((min_le_right _ _)) ((min_le_left _ _).trans hy)).trans hs.1)
  rw [radialMetric, this]
  rfl

/-- The step is nondecreasing. -/
theorem deriv_closingStep_nonneg (ha : 0 < a) (hk : 0 ≤ k) (s : ℝ) :
    0 ≤ deriv (closingStep a k) s :=
  Monotone.deriv_nonneg fun s t h => Real.smoothTransition.monotone (by gcongr)

/-- The derivative of `s ψ(s)`. -/
theorem closing_add_mul_deriv (ha : 0 < a) (hk : 0 ≤ k) (s : ℝ) :
    closing a k s + s * deriv (closing a k) s =
      (1 - closingStep a k s) / (2 * a) + deriv (closingStep a k) s * (1 - s / (2 * a)) := by
  have hτ := ((contDiff_closingStep a k).differentiable (by simp) s).hasDerivAt
  have h1 := (hasDerivAt_id s).mul ((contDiff_closing ha hk).differentiable (by simp) s).hasDerivAt
  have h2 := ((((hasDerivAt_const s 1).sub hτ).mul (hasDerivAt_id s)).div_const (2 * a)).add hτ
  have h := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall (mul_closing ha hk)))
  simp only [one_mul, id_eq, zero_sub, neg_mul, Pi.sub_apply, mul_one] at h
  rw [h]
  ring

/-- The step has values between `0` and `1`. -/
theorem closingStep_mem (a k s : ℝ) : closingStep a k s ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The function `closing a k` is positive. -/
theorem closing_pos (ha : 0 < a) (hk : 0 ≤ k) (s : ℝ) : 0 < closing a k s := by
  obtain ⟨h0, h1⟩ := closingStep_mem a k s
  rw [closing]
  rcases h0.eq_or_lt with h | h
  · rw [← h, sub_zero, zero_mul, add_zero]
    positivity
  · have : 0 < s := (half_pos ha).trans (not_le.1 fun hs => h.ne' (closingStep_eq_zero ha hk hs))
    exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.2 h1) (by positivity)) (by positivity)

/-- The function `s ψ(s)` is at most one. -/
theorem mul_closing_le_one (ha : 0 < a) (hk : 2 ≤ k) (s : ℝ) : s * closing a k s ≤ 1 := by
  obtain ⟨h0, h1⟩ := closingStep_mem a k s
  rcases le_total a s with hs | hs
  · rw [closing_eq_inv ha hk hs, mul_inv_cancel₀ (ha.trans_le hs).ne']
  · rw [mul_closing ha (zero_le_two.trans hk)]
    have : (1 - closingStep a k s) * s / (2 * a) ≤ 1 - closingStep a k s := by
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 h1)
    linarith

/-- The function `s ψ(s)` is nondecreasing. -/
theorem closing_add_mul_deriv_nonneg (ha : 0 < a) (hk : 2 ≤ k) (s : ℝ) :
    0 ≤ closing a k s + s * deriv (closing a k) s := by
  rw [closing_add_mul_deriv ha (zero_le_two.trans hk)]
  refine add_nonneg (div_nonneg (sub_nonneg.2 (closingStep_mem a k s).2) (by positivity)) ?_
  rcases lt_or_ge a s with hs | hs
  · have h : closingStep a k =ᶠ[𝓝 s] fun _ => 1 :=
      eventually_of_mem (Ioi_mem_nhds hs) fun t ht => closingStep_eq_one ha hk ht.le
    rw [h.deriv_eq, deriv_const, zero_mul]
  · refine mul_nonneg (deriv_closingStep_nonneg ha (zero_le_two.trans hk) s) ?_
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith

/-- The scalar curvature of the metric with conformal factor `capFactor ψ` on three-space. -/
theorem scal_capFactor (hψ : ContDiff ℝ ∞ ψ) (y : EuclideanSpace ℝ (Fin 3)) :
    Riemannian.Coord.scal (radialMetric (capFactor ψ)) y =
      2 * (ψ (‖y‖ ^ 2) * (2 - ‖y‖ ^ 2 * ψ (‖y‖ ^ 2)) +
        4 * (ψ (‖y‖ ^ 2) + ‖y‖ ^ 2 * deriv ψ (‖y‖ ^ 2))) / capFactor ψ (‖y‖ ^ 2) := by
  have h := scal_radialMetric (f := capFactor ψ) (φ := fun q => -ψ q) (y := y)
    (Eventually.of_forall fun q => ⟨capFactor_pos ψ q, hasDerivAt_capFactor hψ.continuous q⟩)
    ((hψ.differentiable (by simp) _).hasDerivAt.neg)
  rw [h]
  ring

/-- The scalar curvature is positive where the logarithmic derivative of the factor is that of a
closed cylinder. -/
theorem scal_capFactor_pos (hψ : ContDiff ℝ ∞ ψ) (ha : 0 < a) (hk : 2 ≤ k)
    {y : EuclideanSpace ℝ (Fin 3)} (h : ψ =ᶠ[𝓝 (‖y‖ ^ 2)] closing a k) :
    0 < Riemannian.Coord.scal (radialMetric (capFactor ψ)) y := by
  rw [scal_capFactor hψ, h.deriv_eq, h.self_of_nhds]
  refine div_pos (mul_pos two_pos (add_pos_of_pos_of_nonneg (mul_pos
    (closing_pos ha (zero_le_two.trans hk) _) ?_) ?_)) (capFactor_pos _ _)
  · have := mul_closing_le_one ha hk (‖y‖ ^ 2)
    linarith
  · exact mul_nonneg zero_le_four (closing_add_mul_deriv_nonneg ha hk _)

/-- The function `closing a k`, cut off between `B` and `2 B`: the metric is flat far out. -/
noncomputable def bubble (a k B s : ℝ) : ℝ :=
  closing a k s - Real.smoothTransition (s / B - 1) * s⁻¹

variable {B : ℝ}

/-- The function `bubble a k B` is smooth. -/
theorem contDiff_bubble (ha : 0 < a) (hk : 0 ≤ k) (hB : 0 < B) : ContDiff ℝ ∞ (bubble a k B) :=
  (contDiff_closing ha hk).sub <| contDiff_mul_inv (Real.smoothTransition.contDiff.comp
    (by fun_prop)) hB fun s hs => Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.2 ((div_le_one hB).2 hs.le))

/-- Up to `B` nothing is cut off. -/
theorem bubble_eq_closing (hB : 0 < B) (hs : s ≤ B) : bubble a k B s = closing a k s := by
  rw [bubble, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((div_le_one hB).2 hs)), zero_mul,
    sub_zero]

/-- From `2 B` on the function is `0`. -/
theorem bubble_eq_zero (ha : 0 < a) (hk : 2 ≤ k) (hB : a ≤ B) (hs : 2 * B ≤ s) :
    bubble a k B s = 0 := by
  have hB' := ha.trans_le hB
  rw [bubble, closing_eq_inv ha hk (by linarith), Real.smoothTransition.one_of_one_le, one_mul,
    sub_self]
  rw [le_sub_iff_add_le, le_div_iff₀ hB']
  linarith

/-- Where `|y|²` is between `a` and `B` the metric is the cylinder. -/
theorem capFactor_bubble_eq_div (ha : 0 < a) (ha1 : a ≤ 1) (hk : 2 ≤ k) (hB : 1 ≤ B) {q : ℝ}
    (hq : q ∈ Icc a B) : capFactor (bubble a k B) q = 2 / q := by
  refine capFactor_eq (ha.trans_le hq.1) fun s hs => ?_
  have hs' : s ∈ Icc a B := ⟨(le_min ha1 hq.1).trans hs.1, hs.2.trans (max_le hB hq.2)⟩
  rw [bubble_eq_closing (one_pos.trans_le hB) hs'.2, closing_eq_inv ha hk hs'.1]

/-- Outside the unit ball the metric does not depend on how it is closed. -/
theorem capFactor_bubble_congr {a' k' : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hk : 2 ≤ k) (ha' : 0 < a')
    (ha1' : a' ≤ 1) (hk' : 2 ≤ k') {q : ℝ} (hq : 1 ≤ q) :
    capFactor (bubble a k B) q = capFactor (bubble a' k' B) q := by
  refine capFactor_congr fun s hs => ?_
  rw [uIcc_of_le hq] at hs
  rw [bubble, bubble, closing_eq_inv ha hk (ha1.trans hs.1), closing_eq_inv ha' hk'
    (ha1'.trans hs.1)]

/-- The scalar curvature is positive where the metric is not cut off. -/
theorem scal_bubble_pos (ha : 0 < a) (hk : 2 ≤ k) (hB : 0 < B) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : ‖y‖ ^ 2 < B) : 0 < Riemannian.Coord.scal (radialMetric (capFactor (bubble a k B))) y :=
  scal_capFactor_pos (contDiff_bubble ha (zero_le_two.trans hk) hB) ha hk <|
    eventually_of_mem (Iio_mem_nhds hy) fun _ hs => bubble_eq_closing hB hs.le

/-- The metric is flat far out. -/
theorem scal_bubble_eq_zero (ha : 0 < a) (hk : 2 ≤ k) (hB : a ≤ B) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : 2 * B < ‖y‖ ^ 2) :
    Riemannian.Coord.scal (radialMetric (capFactor (bubble a k B))) y = 0 := by
  have h : bubble a k B =ᶠ[𝓝 (‖y‖ ^ 2)] fun _ => 0 :=
    eventually_of_mem (Ioi_mem_nhds hy) fun s hs => bubble_eq_zero ha hk hB hs.le
  rw [scal_capFactor (contDiff_bubble ha (zero_le_two.trans hk) (ha.trans_le hB)), h.deriv_eq,
    h.self_of_nhds]
  simp

/-- The function `closing a k` is bounded. -/
theorem closing_le (ha : 0 < a) (hk : 0 ≤ k) (s : ℝ) : closing a k s ≤ 5 / (2 * a) := by
  obtain ⟨h0, h1⟩ := closingStep_mem a k s
  have h2 : (1 - closingStep a k s) / (2 * a) ≤ 1 / (2 * a) := by gcongr; linarith
  have h3 : closingStep a k s * s⁻¹ ≤ 2 / a := by
    rcases le_or_gt s (a / 2) with hs | hs
    · rw [closingStep_eq_zero ha hk hs, zero_mul]
      positivity
    · have := (half_pos ha).trans hs
      calc closingStep a k s * s⁻¹ ≤ 1 * (a / 2)⁻¹ := by gcongr
        _ = 2 / a := by rw [one_mul, inv_div]
  calc closing a k s ≤ 1 / (2 * a) + 2 / a := add_le_add h2 h3
    _ = 5 / (2 * a) := by field_simp; norm_num

/-- A quick transition makes the curvature large. -/
theorem exists_le_scal_bubble (ha : 0 < a) (ha1 : a ≤ 1) (hB : 1 ≤ B) (m : ℝ) :
    ∃ k, 2 ≤ k ∧ ∃ y : EuclideanSpace ℝ (Fin 3), ‖y‖ < 1 ∧
      m ≤ Riemannian.Coord.scal (radialMetric (capFactor (bubble a k B))) y := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max 2 (m * (a * Real.exp (5 / (2 * a))) / 2))
  have hk2 : (2 : ℝ) ≤ k := (le_max_left _ _).trans hk
  have hkm : m * (a * Real.exp (5 / (2 * a))) / 2 ≤ k := (le_max_right _ _).trans hk
  have hk0 : (0 : ℝ) < k := two_pos.trans_le hk2
  have hB0 := one_pos.trans_le hB
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := exists_deriv_eq_slope (closingStep a k)
    (show a / 2 < a / 2 + a / k by linarith [div_pos ha hk0])
    (contDiff_closingStep a k).continuous.continuousOn
    ((contDiff_closingStep a k).differentiable (by simp)).differentiableOn
  have h1 : closingStep a k (a / 2 + a / k) = 1 := by
    refine Real.smoothTransition.one_of_one_le (le_of_eq ?_)
    field_simp
    ring
  rw [h1, closingStep_eq_zero ha hk0.le le_rfl, sub_zero, add_sub_cancel_left, one_div_div] at hs
  have hs0 : 0 < s := (half_pos ha).trans hs1
  have hsa : s < a := hs2.trans_le (by
    have : a / k ≤ a / 2 := by gcongr
    linarith)
  obtain ⟨y, hy⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) (Real.sqrt_nonneg s)
  refine ⟨k, hk2, y, hy ▸ (Real.sqrt_lt' one_pos).2 (by linarith), ?_⟩
  have hb : bubble a k B =ᶠ[𝓝 s] closing a k :=
    eventually_of_mem (Iic_mem_nhds (hsa.trans_le (ha1.trans hB))) fun s hs =>
      bubble_eq_closing hB0 hs
  have hf : capFactor (bubble a k B) s ≤ 2 * Real.exp (5 / (2 * a)) := by
    have h2 : ‖∫ t in (1 : ℝ)..s, bubble a k B t‖ ≤ 5 / (2 * a) * |s - 1| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [uIoc_of_ge (hsa.le.trans ha1)] at ht
      rw [bubble_eq_closing hB0 (ht.2.trans hB), Real.norm_of_nonneg (closing_pos ha hk0.le _).le]
      exact closing_le ha hk0.le t
    have h3 : 5 / (2 * a) * |s - 1| ≤ 5 / (2 * a) := by
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [abs_le]
      constructor <;> linarith
    have h4 := neg_le_of_abs_le (h2.trans h3)
    rw [capFactor]
    gcongr
    linarith
  rw [scal_capFactor (contDiff_bubble ha hk0.le hB0), hy, Real.sq_sqrt hs0.le, hb.deriv_eq,
    hb.self_of_nhds, closing_add_mul_deriv ha hk0.le, hs]
  have h5 : k / a / 2 ≤ (1 - closingStep a k s) / (2 * a) + k / a * (1 - s / (2 * a)) := by
    have h0 : 0 ≤ (1 - closingStep a k s) / (2 * a) :=
      div_nonneg (sub_nonneg.2 (closingStep_mem a k s).2) (by positivity)
    have h1 : s / (2 * a) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    have h2 : k / a * (1 / 2) ≤ k / a * (1 - s / (2 * a)) := by
      gcongr
      linarith
    linarith
  have h6 : 0 ≤ closing a k s * (2 - s * closing a k s) := by
    have := mul_closing_le_one ha hk2 s
    exact mul_nonneg (closing_pos ha hk0.le s).le (by linarith)
  rw [le_div_iff₀ (capFactor_pos _ _)]
  have h7 : 0 < (k : ℝ) / a := div_pos hk0 ha
  rcases le_total m 0 with hm | hm
  · have := mul_nonpos_of_nonpos_of_nonneg hm (capFactor_pos (bubble a k B) s).le
    linarith
  · have h8 : m * (2 * Real.exp (5 / (2 * a))) ≤ 4 * (k / a) := by
      rw [← mul_div_assoc, le_div_iff₀ ha]
      linarith
    have h9 := mul_le_mul_of_nonneg_left hf hm
    linarith

end Published5
