/-
The power sums of the zeros of nearly holomorphic sections on discs.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Flux
import Canon.Lemmas.SeibergWitten.PlaneVortex.Potential
import Canon.Lemmas.SeibergWitten.PlaneVortex.Zeros
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The power sums of the zeros

The power sums of the zeros of a section of a line bundle on a disc are integrals over the disc. The
integrals make sense for all sections without zeros near the boundary.

## Main definition

* `SeibergWitten.VortexPosition.zeroSum`: these integrals.

## Main results

* `SeibergWitten.VortexPosition.exists_norm_zeroSum_sub_le`: **the power sums** for sections that
  are near a polynomial times a function without zeros.
-/

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The power `z ^ k`, cut off near the boundary of the disc of radius `d`. -/
def cutPower (d : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  (Real.smoothTransition (4 - 8 * (‖z‖ ^ 2 / d ^ 2)) : ℂ) * z ^ k

/-- The integral over the disc of radius `d` that gives the sum of the `k`-th powers of the zeros of
the section `w` of a line bundle with the connection `q`. -/
def zeroSum (d : ℝ) (q w : ℂ → ℂ) (k : ℕ) : ℂ :=
  -(Real.pi : ℂ)⁻¹ * ((∫ z, wirtingerBar (cutPower d k) z * (wirtinger w z / w z)) -
    I / 2 * ∫ z, wirtinger (cutPower d k) z * q z)

variable {d : ℝ} {k : ℕ} {z : ℂ}

theorem contDiff_cutPower (d : ℝ) (k : ℕ) : ContDiff ℝ ∞ (cutPower d k) :=
  (ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul ((contDiff_norm_sq ℝ).div_const _))))).mul (contDiff_id.pow k)

theorem cutPower_eq_zero (hd : 0 < d) (hz : 3 / 4 * d ≤ ‖z‖) : cutPower d k z = 0 := by
  have h1 : 1 / 2 ≤ ‖z‖ ^ 2 / d ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [cutPower, Real.smoothTransition.zero_of_nonpos (by linarith), ofReal_zero, zero_mul]

theorem tsupport_cutPower_subset (hd : 0 < d) :
    tsupport (cutPower d k) ⊆ closedBall 0 (3 / 4 * d) :=
  closure_minimal (fun z hz => by
    rw [mem_closedBall_zero_iff]
    by_contra! h
    exact hz (cutPower_eq_zero hd h.le)) isClosed_closedBall

theorem hasCompactSupport_cutPower (hd : 0 < d) : HasCompactSupport (cutPower d k) :=
  (isCompact_closedBall 0 (3 / 4 * d)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_cutPower_subset hd)

/-- Near the centre nothing is cut off. -/
theorem cutPower_eventuallyEq (hd : 0 < d) (hz : ‖z‖ < 3 / 5 * d) :
    cutPower d k =ᶠ[𝓝 z] fun z => z ^ k := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with y hy
  have h1 : ‖y‖ ^ 2 / d ^ 2 ≤ 3 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg y]
  rw [cutPower, Real.smoothTransition.one_of_one_le (by linarith), ofReal_one, one_mul]

theorem tsupport_wirtingerBar_cutPower_subset (hd : 0 < d) :
    tsupport (wirtingerBar (cutPower d k)) ⊆ {z | d / 2 < ‖z‖ ∧ ‖z‖ ≤ 3 / 4 * d} := fun z hz => by
  refine ⟨?_, mem_closedBall_zero_iff.1 (tsupport_cutPower_subset hd
    ((tsupport_wirtinger_subset _).2 hz))⟩
  by_contra! h
  refine notMem_tsupport_iff_eventuallyEq.2 ?_ hz
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖z‖ < 3 / 5 * d by linarith))] with y hy
  rw [(wirtinger_congr (cutPower_eventuallyEq hd hy)).2]
  exact (wirtinger_of_differentiableAt (differentiable_pow k y)).2

/-- **The power sums of the zeros** of a section that is near a polynomial times a function without
zeros. -/
theorem exists_norm_zeroSum_sub_le (hd : 0 < d) {R : ℝ} (hR : 3 / 4 * d < R) (k : ℕ) :
    ∃ C, ∀ {q w v : ℂ → ℂ} {P : ℂ[X]} {δ : ℝ}, P ≠ 0 → ContDiffOn ℝ ∞ w (ball 0 R) →
      ContDiffOn ℝ ∞ v (ball 0 R) → (∀ z ∈ ball 0 R, wirtingerBar v z = I / 2 * q z) →
      (∀ z, P.eval z = 0 → ‖z‖ < d / 2) → δ ≤ 1 / 2 → (∀ z ∈ ball 0 R, d / 2 ≤ ‖z‖ →
        ‖w z - P.eval z * exp (v z)‖ ≤ δ * ‖P.eval z * exp (v z)‖) →
      ‖zeroSum d q w k - (P.roots.map (· ^ k)).sum‖ ≤ C * δ := by
  set Y := cutPower d k
  have hY : ContDiff ℝ ∞ Y := contDiff_cutPower d k
  have hc : HasCompactSupport Y := hasCompactSupport_cutPower hd
  have hY' := contDiff_wirtinger hY
  have hc' := hasCompactSupport_wirtinger hc
  refine ⟨3 / 2 * ∫ z, ‖wirtinger (wirtingerBar Y) z‖, fun {q w v P δ} hPn hw hv hvq hP hδ h => ?_⟩
  set V : Set ℂ := annulus (d / 2) R
  have hV : IsOpen V := isOpen_annulus _ _
  have hVR : V ⊆ ball 0 R := fun z hz => mem_ball_zero_iff.2 hz.2
  have hsV : tsupport (wirtingerBar Y) ⊆ V := fun z hz =>
    ⟨(tsupport_wirtingerBar_cutPower_subset hd hz).1,
      (tsupport_wirtingerBar_cutPower_subset hd hz).2.trans_lt hR⟩
  have hsR : tsupport Y ⊆ ball 0 R :=
    (tsupport_cutPower_subset hd).trans (closedBall_subset_ball hR)
  have hP0 (z : ℂ) (hz : z ∈ V) : P.eval z ≠ 0 := fun h => (hP z h).not_gt hz.1
  have hPe (z : ℂ) (hz : z ∈ V) : P.eval z * exp (v z) ≠ 0 := mul_ne_zero (hP0 z hz) (exp_ne_zero _)
  -- the logarithm of the quotient
  set ρ : ℂ → ℂ := fun z => w z / (P.eval z * exp (v z))
  have hρ (z : ℂ) (hz : z ∈ V) : ‖ρ z - 1‖ ≤ δ := by
    have h1 : ρ z - 1 = (w z - P.eval z * exp (v z)) / (P.eval z * exp (v z)) := by
      rw [sub_div, div_self (hPe z hz)]
    rw [h1, norm_div, div_le_iff₀ (norm_pos_iff.2 (hPe z hz))]
    exact h z (hVR hz) hz.1.le
  have hρs (z : ℂ) (hz : z ∈ V) : ρ z ∈ slitPlane := by
    have h1 := mem_slitPlane_of_norm_lt_one ((hρ z hz).trans_lt (by linarith))
    rwa [add_sub_cancel] at h1
  set L : ℂ → ℂ := fun z => log (ρ z)
  have hPs : ContDiff ℝ ∞ fun z => P.eval z := P.differentiable.contDiff.restrict_scalars ℝ
  have hρc : ContDiffOn ℝ ∞ ρ V :=
    ((hw.mono hVR).mul ((hPs.contDiffOn.mul (hv.mono hVR).cexp).inv hPe)).congr
      fun z _ => div_eq_mul_inv _ _
  have hL : ContDiffOn ℝ ∞ L V := fun z hz =>
    ((contDiffAt_log (hρs z hz)).restrict_scalars ℝ).comp_contDiffWithinAt z (hρc z hz)
  have hLn (z : ℂ) (hz : z ∈ V) : ‖L z‖ ≤ 3 / 2 * δ := by
    have h1 := norm_log_one_add_half_le_self ((hρ z hz).trans hδ)
    rw [add_sub_cancel] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hρ z hz) (by norm_num))
  have hwL (z : ℂ) (hz : z ∈ V) : w z = P.eval z * exp (v z + L z) := by
    rw [exp_add, exp_log (slitPlane_ne_zero (hρs z hz)), ← mul_assoc, mul_div_cancel₀ _ (hPe z hz)]
  have hdw (z : ℂ) (hz : z ∈ V) : wirtinger w z / w z =
      P.derivative.eval z / P.eval z + wirtinger v z + wirtinger L z := by
    have e1 := (hv.contDiffAt (isOpen_ball.mem_nhds (hVR hz))).differentiableAt (by simp)
    have e2 := (hL.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
    have e3 : wirtinger w z = P.derivative.eval z * exp (v z + L z) +
        P.eval z * (exp (v z + L z) * (wirtinger v z + wirtinger L z)) := by
      rw [(wirtinger_congr (eventually_of_mem (hV.mem_nhds hz) hwL)).1,
        (wirtinger_mul (P.differentiable.restrictScalars ℝ z) (e1.fun_add e2).cexp).1,
        (wirtinger_exp (e1.fun_add e2)).1, (wirtinger_add e1 e2).1,
        (wirtinger_of_differentiableAt P.differentiableAt).1, Polynomial.deriv]
    rw [e3, hwL z hz]
    have := hP0 z hz
    have := exp_ne_zero (v z + L z)
    field_simp
    ring
  -- the integrals
  have i1 := integrable_mul_of_tsupport_subset (p := fun z => P.derivative.eval z / P.eval z) hV
    (P.derivative.continuous.continuousOn.div P.continuous.continuousOn hP0) hY'.2.continuous hc'.2
      hsV
  have hv' := contDiffOn_wirtinger isOpen_ball hv
  have i2 := integrable_mul_of_tsupport_subset isOpen_ball hv'.1.continuousOn hY'.2.continuous hc'.2
    (hsV.trans hVR)
  have i2' := integrable_mul_of_tsupport_subset isOpen_ball hv'.2.continuousOn hY'.1.continuous
    hc'.1 ((tsupport_wirtinger_subset Y).1.trans hsR)
  have i3 := integrable_mul_of_tsupport_subset hV (contDiffOn_wirtinger hV hL).1.continuousOn
    hY'.2.continuous hc'.2 hsV
  have e1 : (∫ z, wirtingerBar Y z * (wirtinger w z / w z)) - I / 2 * ∫ z, wirtinger Y z * q z =
      -Real.pi * (P.roots.map (· ^ k)).sum - ∫ z, L z * wirtinger (wirtingerBar Y) z := by
    have e2 : P.roots.map Y = P.roots.map (· ^ k) := Multiset.map_congr rfl fun a ha =>
      (cutPower_eventuallyEq hd ((hP a ((mem_roots hPn).1 ha)).trans (by linarith))).eq_of_nhds
    have e3 := integral_wirtinger_mul_sub_eq_zero isOpen_ball (hv.of_le (by simp))
      (hY.of_le (by simp)) hc hsR
    have e4 := (integral_mul_wirtinger hV hL hY'.2 hc'.2 hsV).1
    have e5 := integral_derivative_div_mul hPn hY hc fun z hz hz' => hP0 z (hsV hz') hz
    have e6 (z : ℂ) : wirtingerBar Y z * (wirtinger w z / w z) =
        P.derivative.eval z / P.eval z * wirtingerBar Y z + wirtinger v z * wirtingerBar Y z +
          wirtinger L z * wirtingerBar Y z := by
      by_cases hz : z ∈ V
      · rw [hdw z hz]
        ring
      · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hsV h)]
        ring
    have e7 (z : ℂ) : I / 2 * (wirtinger Y z * q z) = wirtingerBar v z * wirtinger Y z := by
      by_cases hz : z ∈ ball 0 R
      · rw [hvq z hz]
        ring
      · rw [(wirtinger_of_notMem_tsupport fun h => hz (hsR h)).1]
        ring
    rw [integral_sub i2 i2'] at e3
    simp only [e6, ← integral_const_mul, e7]
    rw [integral_add (i1.fun_add i2) i3, integral_add i1 i2, e5, e2, e4]
    linear_combination e3
  have e2 : zeroSum d q w k - (P.roots.map (· ^ k)).sum =
      (Real.pi : ℂ)⁻¹ * ∫ z, L z * wirtinger (wirtingerBar Y) z := by
    have := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [zeroSum, e1]
    field_simp
    ring
  have i4 : Integrable fun z => ‖wirtinger (wirtingerBar Y) z‖ :=
    ((contDiff_wirtinger hY'.2).1.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_wirtinger hc'.2).1).norm
  have h1 : ‖∫ z, L z * wirtinger (wirtingerBar Y) z‖ ≤
      ∫ z, 3 / 2 * δ * ‖wirtinger (wirtingerBar Y) z‖ := by
    refine norm_integral_le_of_norm_le (i4.const_mul _) (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    by_cases hz : z ∈ V
    · exact mul_le_mul_of_nonneg_right (hLn z hz) (norm_nonneg _)
    · rw [(wirtinger_of_notMem_tsupport fun h => hz (hsV h)).1]
      simp
  rw [integral_const_mul] at h1
  have h2 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  rw [e2, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans (h1.trans_eq (by ring))

/-- The power sums of the zeros turn with the section. -/
theorem zeroSum_comp_mul (hd : 0 < d) {q w q' w' : ℂ → ℂ} (hw : DifferentiableOn ℝ w (ball 0 d))
    (c : Circle) (hw' : ∀ z ∈ ball 0 d, w' z = w (c * z))
    (hq' : ∀ z ∈ ball 0 d, q (c * z) = c * q' z) (k : ℕ) :
    zeroSum d q w k = c ^ k * zeroSum d q' w' k := by
  set Y := cutPower d k
  have hY : ContDiff ℝ ∞ Y := contDiff_cutPower d k
  have hs : tsupport Y ⊆ ball 0 d :=
    (tsupport_cutPower_subset hd).trans (closedBall_subset_ball (by linarith))
  have hrot (f : ℂ → ℂ) : ∫ z, f z = ∫ z, f (c * z) :=
    ((rotation c).measurePreserving.integral_comp (rotation c).toHomeomorph.measurableEmbedding
      f).symm
  have hc : conj (c : ℂ) * c = 1 := by
    rw [← normSq_eq_conj_mul_self, Circle.normSq_coe, ofReal_one]
  have hYc (z : ℂ) : wirtinger Y (c * z) * c = c ^ k * wirtinger Y z ∧
      wirtingerBar Y (c * z) * conj (c : ℂ) = c ^ k * wirtingerBar Y z := by
    have h1 := (wirtinger_comp_mul_left (f := Y) (c := c) (hY.differentiable (by simp) (c * z))).2
    have h2 : (fun z => Y (c * z)) = fun z => c ^ k * Y z := by
      ext z
      simp only [Y, cutPower, norm_mul, Circle.norm_coe, one_mul, mul_pow]
      ring
    have h3 := wirtinger_const_mul ((c : ℂ) ^ k) (hY.differentiable (by simp) z)
    rw [h2, h3.1, h3.2] at h1
    exact ⟨h1.1.symm, h1.2.symm⟩
  have h0 : (c : ℂ) ≠ 0 := c.coe_ne_zero
  have e1 : ∫ z, wirtingerBar Y z * (wirtinger w z / w z) =
      c ^ k * ∫ z, wirtingerBar Y z * (wirtinger w' z / w' z) := by
    rw [hrot, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    by_cases hz : z ∈ ball 0 d
    · have hz' : (c : ℂ) * z ∈ ball 0 d := by
        rwa [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul, ← mem_ball_zero_iff]
      have h1 := (wirtinger_comp_mul_left (f := w) (c := c)
        (hw.differentiableAt (isOpen_ball.mem_nhds hz'))).2.1
      rw [← mul_assoc, ← (hYc z).2, (wirtinger_congr (eventually_of_mem
        (isOpen_ball.mem_nhds hz) hw')).1, h1, hw' z hz]
      linear_combination -(wirtingerBar Y (c * z) * wirtinger w (c * z) / w (c * z)) * hc
    · have h1 := (hYc z).2
      rw [(wirtinger_of_notMem_tsupport fun h => hz (hs h)).2] at h1 ⊢
      rw [mul_zero, mul_eq_zero] at h1
      rw [h1.resolve_right (by simp)]
      ring
  have e2 : ∫ z, wirtinger Y z * q z = c ^ k * ∫ z, wirtinger Y z * q' z := by
    rw [hrot, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    by_cases hz : z ∈ ball 0 d
    · rw [hq' z hz, ← mul_assoc, ← mul_assoc, (hYc z).1]
    · have h1 := (hYc z).1
      rw [(wirtinger_of_notMem_tsupport fun h => hz (hs h)).1] at h1 ⊢
      rw [mul_zero, mul_eq_zero] at h1
      rw [h1.resolve_right h0]
      ring
  rw [zeroSum, zeroSum, e1, e2]
  ring

end SeibergWitten.VortexPosition
