/-
The radial gauge for sections near the pullback of a vortex.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.SectionChange
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.RadialPrimitive
import Canon.Lemmas.SeibergWitten.VortexPosition.Curvature

/-!
# The radial gauge

A section near the pullback of a vortex stays one after a change of gauge. In the radial gauge the
connection vanishes on the rays from the origin. Then it is an integral of the curvature over a ray,
so the connection and the derivatives of the section are bounded on balls.

## Main results

* `SeibergWitten.VortexPosition.IsNearPullback.exists_radial`: the radial gauge.
* `SeibergWitten.VortexPosition.eq_integral_of_radial`: the connection from the curvature.
* `SeibergWitten.VortexPosition.IsNearPullback.norm_fderiv_le`: the size of the derivative.
-/

open Complex EmbeddedContact MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexPosition

variable {κ K δ R : ℝ} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}

/-- Changes of gauge. -/
theorem IsNearPullback.exp_mul (h : IsNearPullback κ K δ R w A) {θ : ℂ × ℂ → ℝ}
    (hθ : ContDiffOn ℝ ∞ θ (ball 0 R)) :
    IsNearPullback κ K δ R (fun p => exp (θ p * I) * w p) fun p => A p - fderiv ℝ θ p := by
  have hc : ContDiffOn ℝ ∞ (fun p => exp (θ p * I)) (ball 0 R) :=
    ((ofRealCLM.contDiff.comp_contDiffOn hθ).mul contDiffOn_const).cexp
  have hc1 (p : ℂ × ℂ) (_ : p ∈ ball 0 R) : ‖exp (θ p * I)‖ = 1 := norm_exp_ofReal_mul_I _
  have hn (p : ℂ × ℂ) : ‖exp (θ p * I) * w p‖ = ‖w p‖ := by
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have hA' (p : ℂ × ℂ) (hp : p ∈ ball 0 R) (x : ℂ × ℂ) : (A p - fderiv ℝ θ p) x =
      A p x - (conj (exp (θ p * I)) * fderiv ℝ (fun p => exp (θ p * I)) p x).im := by
    have h1 := ((hθ.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun p => exp (θ p * I)) _ p :=
      ((ofRealCLM.hasFDerivAt.comp p h1).mul_const I).cexp
    have h3 : conj (exp (θ p * I)) * exp (θ p * I) = 1 := by
      rw [conj_mul', hc1 p hp]
      simp
    have h4 : fderiv ℝ (fun p => exp (θ p * I)) p x = exp (θ p * I) * (fderiv ℝ θ p x * I) := by
      rw [h2.fderiv]
      simp [mul_comm]
    rw [h4, ← mul_assoc, h3, one_mul, sub_apply]
    simp
  have hD (p : ℂ × ℂ) (hp : p ∈ ball 0 R) (x : ℂ × ℂ) :=
    covariantDeriv_mul isOpen_ball h.contDiffOn hc hc1 hA' hp x
  have hF (p : ℂ × ℂ) (hp : p ∈ ball 0 R) (x y : ℂ × ℂ) :=
    connectionCurvature_sub isOpen_ball h.contDiffOn_form hc hc1 hA' hp x y
  exact {
    contDiffOn := hc.mul h.contDiffOn
    contDiffOn_form := h.contDiffOn_form.sub (hθ.fderiv_of_isOpen isOpen_ball (by simp))
    norm_le p hp := by
      rw [hn]
      exact h.norm_le p hp
    norm_covariantDeriv_le p hp x := by
      rw [hD p hp, norm_mul, hc1 p hp, one_mul]
      exact h.norm_covariantDeriv_le p hp x
    norm_sub_le p hp x := by
      rw [hD p hp, hD p hp, mul_left_comm, ← mul_sub, norm_mul, hc1 p hp, one_mul]
      exact h.norm_sub_le p hp x
    curvature_le p hp x := by
      rw [hF p hp]
      exact h.curvature_le p hp x
    abs_curvature_sub_le p hp x y := by
      rw [hF p hp, hF p hp]
      exact h.abs_curvature_sub_le p hp x y
    abs_trace_le p hp := by
      rw [hF p hp, hF p hp, hn]
      exact h.abs_trace_le p hp
    one_sub_le p hp := by
      rw [hn]
      exact h.one_sub_le p hp }

/-- **The radial gauge**: the connection vanishes on the rays from the origin. -/
theorem IsNearPullback.exists_radial (h : IsNearPullback κ K δ R w A) : ∃ θ : ℂ × ℂ → ℝ,
    ContDiffOn ℝ ∞ θ (ball 0 R) ∧
      IsNearPullback κ K δ R (fun p => exp (θ p * I) * w p) (fun p => A p - fderiv ℝ θ p) ∧
        ∀ p ∈ ball 0 R, (A p - fderiv ℝ θ p) p = 0 := by
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨fun _ => 0, contDiffOn_const, h.exp_mul contDiffOn_const, by
      simp [ball_eq_empty.2 hR]⟩
  obtain ⟨θ, hθ, -, hθA⟩ := ConvexPrimitive.exists_radial_primitive (convex_ball (0 : ℂ × ℂ) R)
    isOpen_ball (mem_ball_self hR) h.contDiffOn_form 0
  refine ⟨θ, hθ, h.exp_mul hθ, fun p hp => ?_⟩
  have h1 := hθA p hp
  rw [sub_zero] at h1
  rw [sub_apply, h1, sub_self]

/-- **In the radial gauge** the connection is determined by its curvature. -/
theorem eq_integral_of_radial (hA : ContDiffOn ℝ ∞ A (ball 0 R)) (hr : ∀ p ∈ ball 0 R, A p p = 0)
    {p : ℂ × ℂ} (hp : p ∈ ball 0 R) (v : ℂ × ℂ) :
    A p v = ∫ t in (0 : ℝ)..1, t * connectionCurvature A (t • p) p v := by
  have hm (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : t • p ∈ ball (0 : ℂ × ℂ) R := by
    rw [uIcc_of_le zero_le_one] at ht
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg p) ht.2).trans_lt hp
  have hd (q : ℂ × ℂ) (hq : q ∈ ball 0 R) : HasFDerivAt A (fderiv ℝ A q) q :=
    ((hA.contDiffAt (isOpen_ball.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have h1 (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => t * A (t • p) v) (t * connectionCurvature A (t • p) p v) t := by
    have h2 : HasDerivAt (fun t : ℝ => t • p) p t := by
      simpa using (hasDerivAt_id t).smul_const p
    have h3 : HasDerivAt (fun t : ℝ => A (t • p)) (fderiv ℝ A (t • p) p) t :=
      (hd _ (hm t ht)).comp_hasDerivAt t h2
    have h4 : HasDerivAt (fun t : ℝ => A (t • p) v) (fderiv ℝ A (t • p) p v) t := by
      simpa using h3.clm_apply (hasDerivAt_const t v)
    refine ((hasDerivAt_id' t).mul h4).congr_deriv ?_
    -- the derivative of the gauge condition across the ray
    have h5 : HasFDerivAt (fun q => A q q) _ (t • p) :=
      (hd _ (hm t ht)).clm_apply (hasFDerivAt_id (t • p))
    have h6 := h5.unique ((hasFDerivAt_const 0 (t • p)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_ball.mem_nhds (hm t ht)] with q hq using hr q hq))
    have h7 := congrArg (fun L => L v) h6
    simp at h7
    rw [connectionCurvature]
    linarith
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (ContinuousOn.intervalIntegrable
    (continuousOn_id.mul ((contDiffOn_connectionCurvature isOpen_ball hA p v).continuousOn.comp
      (by fun_prop) hm)))
  rw [h2]
  simp

/-- The size of the curvature. -/
theorem IsNearPullback.abs_curvature_le (h : IsNearPullback κ K δ R w A) (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hδ : δ ≤ 1) {p : ℂ × ℂ} (hp : p ∈ ball 0 R) (x y : ℂ × ℂ) :
    |connectionCurvature A p x y| ≤ (20 * (κ * K + κ + 3) + 60) * ‖x‖ * ‖y‖ := by
  obtain ⟨τ, -, -, hτ⟩ := exists_twoForm isOpen_ball h.contDiffOn_form
  have hT := hτ p hp
  obtain ⟨h1, h2⟩ := h.curvature_bounds hκ hK hp hT
  have h3 := h.isNearlyPositive hp hT
  have h4 : κ * K * Real.exp (-(‖p.2‖ / K)) ≤ κ * K :=
    mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by
      rw [neg_nonpos]
      positivity))
  have h5 : (κ + 3) * δ ≤ κ + 3 := mul_le_of_le_one_right (by positivity) hδ
  have h6 : ‖τ p‖ ≤ 20 * (κ * K + κ + 3) + 60 := by
    linarith [h3.norm_le, le_abs_self (τ p ![(1, 0), (I, 0)]), h3.nonneg]
  rw [← abs_neg, ← hT]
  have h7 := (τ p).le_of_opNorm_le h6 ![x, y]
  simpa [mul_assoc] using h7

/-- The size of the connection in the radial gauge. -/
theorem IsNearPullback.norm_form_le (h : IsNearPullback κ K δ R w A) (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hδ : δ ≤ 1) (hr : ∀ p ∈ ball 0 R, A p p = 0) {p : ℂ × ℂ} (hp : p ∈ ball 0 R) :
    ‖A p‖ ≤ (20 * (κ * K + κ + 3) + 60) * ‖p‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [eq_integral_of_radial h.contDiffOn_form hr hp]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_).trans_eq
    (by rw [sub_zero, abs_one, mul_one])
  rw [uIoc_of_le zero_le_one] at ht
  have h1 : t • p ∈ ball (0 : ℂ × ℂ) R := by
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg p) ht.2).trans_lt hp
  rw [norm_mul, Real.norm_of_nonneg ht.1.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (h.abs_curvature_le hκ hK hδ h1 p v)

/-- The size of the derivative in the radial gauge. -/
theorem IsNearPullback.norm_fderiv_le (h : IsNearPullback κ K δ R w A) (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hδ : δ ≤ 1) (hr : ∀ p ∈ ball 0 R, A p p = 0) {p : ℂ × ℂ} (hp : p ∈ ball 0 R) :
    ‖fderiv ℝ w p‖ ≤ K + (20 * (κ * K + κ + 3) + 60) * ‖p‖ * 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 : fderiv ℝ w p v = covariantDeriv A w p v - I * A p v * w p := by
    rw [covariantDeriv]
    ring
  rw [h1, add_mul]
  refine (_root_.norm_sub_le _ _).trans (add_le_add (h.norm_covariantDeriv_le p hp v) ?_)
  rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, mul_right_comm]
  have h2 := (A p).le_of_opNorm_le (h.norm_form_le hκ hK hδ hr hp) v
  exact mul_le_mul h2 ((h.norm_le p hp).trans (by linarith)) (norm_nonneg _) (by positivity)

end SeibergWitten.VortexPosition
