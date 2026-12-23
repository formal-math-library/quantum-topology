/-
Nearly holomorphic sections on discs.
-/
import Canon.Lemmas.Analysis.LogPotential
import Canon.Lemmas.EmbeddedContact.Ends.PolynomialWinding
import Canon.Lemmas.EmbeddedContact.Ends.WindingNumbers
import Canon.Lemmas.SeibergWitten.PlaneVortex.DiscLimit
import Canon.Lemmas.SeibergWitten.VortexLine.Slices
import Canon.Lemmas.SeibergWitten.VortexLine.Winding
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Nearly holomorphic sections on discs

Let `w` be a section of a line bundle on a disc that is holomorphic up to a small error `η`, with a
curvature of size `r` that is nearly positive, and without zeros near the boundary. Then `w` is a
polynomial times a function without zeros, up to an error of size `η r ^ N`.

## Main definition

* `SeibergWitten.VortexPosition.IsDiscSection`: these sections.

## Main results

* `SeibergWitten.VortexPosition.IsDiscSection.exists_gauge`: a complex gauge transformation that
  makes the bundle trivial.
-/

open Complex EmbeddedContact.Ends Filter MeasureTheory Metric Polynomial Set Topology
open ContinuousLog MeasurableRiemann SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Laplacian

noncomputable section

namespace SeibergWitten.VortexPosition

/-- On a disc of radius `d`, the section `w` of a line bundle with the connection `q` is holomorphic
up to `η`. The curvature is at most `K r`, and nearly positive. On the outer half of the disc there
are no zeros, and the section turns `m` times. -/
structure IsDiscSection (K r η d : ℝ) (m : ℕ) (q w : ℂ → ℂ) : Prop where
  contDiffOn_connection : ContDiffOn ℝ ∞ q (ball 0 d)
  contDiffOn : ContDiffOn ℝ ∞ w (ball 0 d)
  norm_le (z : ℂ) (hz : z ∈ ball 0 d) : ‖w z‖ ≤ 2
  norm_dbar_le (z : ℂ) (hz : z ∈ ball 0 d) : ‖dbar q w z‖ ≤ η
  abs_curvature_le (z : ℂ) (hz : z ∈ ball 0 d) : |2 * (wirtinger q z).im| ≤ K * r
  neg_le_curvature (z : ℂ) (hz : z ∈ ball 0 d) : -K ≤ 2 * (wirtinger q z).im
  le_norm_sq (z : ℂ) (hz : z ∈ ball 0 d) (hd : d / 2 ≤ ‖z‖) : 3 / 4 ≤ ‖w z‖ ^ 2
  hasWinding : HasWinding (fun t => w (3 / 4 * d * exp (2 * Real.pi * t * I))) 1 m

namespace IsDiscSection

variable {K r η d : ℝ} {m : ℕ} {q w : ℂ → ℂ}

/-- The section is long on the outer half of the disc. -/
theorem half_lt_norm (h : IsDiscSection K r η d m q w) {z : ℂ} (hz : ‖z‖ < d) (hz' : d / 2 ≤ ‖z‖) :
    1 / 2 < ‖w z‖ := by
  have h1 := h.le_norm_sq z (mem_ball_zero_iff.2 hz) hz'
  nlinarith [norm_nonneg (w z)]

/-- The section has a winding number on the outer half of the disc. -/
theorem hasLogOn (h : IsDiscSection K r η d m q w) (hd : 0 < d) :
    HasLogOn (fun z => w z * z ^ (-(m : ℤ))) (annulus (d / 2) d) := by
  have hw : ContinuousOn w {z | d / 2 ≤ ‖z‖ ∧ ‖z‖ < d} :=
    h.contDiffOn.continuousOn.mono fun z hz => mem_ball_zero_iff.2 hz.2
  have h0 (z : ℂ) (hz : d / 2 ≤ ‖z‖) (hz' : ‖z‖ < d) : w z ≠ 0 :=
    norm_pos_iff.1 (one_half_pos.trans (h.half_lt_norm hz' hz))
  obtain ⟨k, hk⟩ := VortexLine.exists_hasWinding (α := fun _ => w) (half_pos hd)
    (hw.comp continuous_snd.continuousOn fun p hp => hp) fun _ => h0
  have hk' := (hk 0).hasLogOn (half_pos hd) (hw.mono fun z hz => ⟨hz.1.le, hz.2⟩)
    fun z hz => h0 z hz.1.le hz.2
  obtain ⟨θ, hθ, h1⟩ := hk 0
  have h2 (t : ℝ) : ‖3 / 4 * d * exp (2 * Real.pi * t * I)‖ = 3 / 4 * d := by
    have h3 := norm_exp_ofReal_mul_I (2 * Real.pi * t)
    push_cast at h3
    rw [norm_mul, norm_mul, h3, norm_real, Real.norm_of_nonneg hd.le]
    norm_num
  have h3 (t : ℝ) : d / 2 ≤ ‖3 / 4 * d * exp (2 * Real.pi * t * I)‖ ∧
      ‖3 / 4 * d * exp (2 * Real.pi * t * I)‖ < d := by
    rw [h2]
    constructor <;> linarith
  have h4 : HasWinding (fun t => w (3 / 4 * d * exp (2 * Real.pi * t * I))) 1 k := by
    refine ⟨fun t => h0 _ (h3 t).1 (h3 t).2, fun t => k * t +
      θ (3 / 4 * d * exp (2 * Real.pi * t * I)) / (2 * Real.pi), ?_, fun t => ?_, by simp⟩
    · exact (continuous_const.mul continuous_id).add
        ((hθ.comp_continuous (by fun_prop) h3).div_const _)
    · refine (h1 _ (h3 t).1 (h3 t).2).trans ?_
      have h5 : (3 / 4 * d * exp (2 * Real.pi * t * I)) /
          ‖3 / 4 * d * exp (2 * Real.pi * t * I)‖ = exp (2 * Real.pi * t * I) := by
        have := ofReal_ne_zero.2 hd.ne'
        rw [h2]
        push_cast
        field_simp
      rw [h5, ← exp_int_mul, mul_assoc, ← exp_add]
      congr 2
      have := Real.pi_ne_zero
      push_cast
      field_simp
  obtain rfl := h4.unique h.hasWinding
  exact hk'

/-- The curvature, cut off near the boundary, is smooth. -/
theorem contDiff_curvature (h : IsDiscSection K r η d m q w) {χ : ContDiffBump (0 : ℂ)}
    (hχ : χ.rOut < d) : ContDiff ℝ ∞ fun z => χ z * (2 * (wirtinger q z).im) := by
  have h1 : ContDiff ℝ ∞ fun z => (χ z : ℂ) := ofRealCLM.contDiff.comp χ.contDiff
  have h2 : tsupport (fun z => (χ z : ℂ)) ⊆ ball 0 d := by
    refine (tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) ofReal_zero χ).trans ?_
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball hχ
  have h3 := contDiff_mul_of_tsupport isOpen_ball (ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_const (c := (2 : ℝ)).mul (imCLM.contDiff.comp_contDiffOn
      (contDiffOn_wirtinger isOpen_ball h.contDiffOn_connection).1))) h1 h2
  simpa [Function.comp_def, mul_comm] using reCLM.contDiff.comp h3

/-- **The total curvature** is bounded. -/
theorem exists_integral_abs_le (hd : 0 < d) (K : ℝ) (m : ℕ) {χ : ContDiffBump (0 : ℂ)}
    (hχ : d / 2 < χ.rIn) (hχ' : χ.rOut < d) : ∃ B, ∀ {r η : ℝ} {q w : ℂ → ℂ}, η ≤ 1 →
      IsDiscSection K r η d m q w → ∫ z, |χ z * (2 * (wirtinger q z).im)| ≤ B := by
  set X : ℂ → ℂ := fun z => (χ z : ℂ)
  have hX : ContDiff ℝ ∞ X := ofRealCLM.contDiff.comp χ.contDiff
  have hs : tsupport X ⊆ closedBall 0 χ.rOut := by
    refine (tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) ofReal_zero χ).trans ?_
    rw [χ.tsupport_eq]
  have hc : HasCompactSupport X := χ.hasCompactSupport.comp_left ofReal_zero
  have hs' : tsupport (wirtinger X) ⊆ annulus (d / 2) d := fun z hz => by
    refine ⟨?_, (mem_closedBall_zero_iff.1 (hs ((tsupport_wirtinger_subset X).1 hz))).trans_lt hχ'⟩
    by_contra! h
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hz
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (h.trans_lt hχ))] with y hy
    have h1 : X =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hy] with x hx
      simp [X, χ.one_of_mem_closedBall (ball_subset_closedBall hx)]
    rw [(wirtinger_congr h1).1]
    simp [wirtinger]
  have hX' := contDiff_wirtinger hX
  have hc' := hasCompactSupport_wirtinger hc
  have i1 : Integrable fun z => 4 * ‖wirtingerBar (wirtinger X) z‖ :=
    ((contDiff_wirtinger hX'.1).2.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_wirtinger hc'.1).2).norm.const_mul 4
  have i2 : Integrable fun z => 2 * ‖wirtinger X z‖ :=
    (hX'.1.continuous.integrable_of_hasCompactSupport hc'.1).norm.const_mul 2
  have i3 : Integrable χ := χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  refine ⟨2 * Real.pi * m + (∫ z, 4 * ‖wirtingerBar (wirtinger X) z‖) +
    2 * (∫ z, 2 * ‖wirtinger X z‖) + 2 * |K| * ∫ z, χ z, fun {r η q w} hη h => ?_⟩
  have h1 := integral_curvature_mul (half_pos hd) h.contDiffOn_connection h.contDiffOn
    (h.hasLogOn hd) χ.contDiff hc (hs.trans (closedBall_subset_ball hχ')) hs'
    (χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le))
  have h2 : ‖∫ z, Real.log ‖w z‖ * Δ (χ : ℂ → ℝ) z‖ ≤ ∫ z, 4 * ‖wirtingerBar (wirtinger X) z‖ := by
    refine norm_integral_le_of_norm_le i1 (ae_of_all _ fun z => ?_)
    have e1 : |Δ (χ : ℂ → ℝ) z| = 4 * ‖wirtingerBar (wirtinger X) z‖ := by
      rw [wirtingerBar_wirtinger_ofReal χ.contDiff.contDiffAt, norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (zero_lt_four' ℝ), mul_div_cancel₀ _ four_ne_zero]
    rw [norm_mul, ← e1]
    by_cases hz : z ∈ annulus (d / 2) d
    · refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ?_)
      have e2 := h.half_lt_norm hz.2 hz.1.le
      have e3 : 0 < ‖w z‖ := one_half_pos.trans e2
      have e4 := Real.log_le_sub_one_of_pos e3
      have e5 := Real.one_sub_inv_le_log_of_pos e3
      have e6 : ‖w z‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ e3 two_pos]
        linarith
      constructor <;> linarith [h.norm_le z (mem_ball_zero_iff.2 hz.2)]
    · have e2 : Δ (χ : ℂ → ℝ) z = 0 := abs_eq_zero.1 (by
        rw [e1, (wirtinger_of_notMem_tsupport fun h => hz (hs' h)).2, norm_zero, mul_zero])
      simp [e2]
  have h3 : ‖∫ z, dbar q w z / w z * wirtinger X z‖ ≤ ∫ z, 2 * ‖wirtinger X z‖ := by
    refine norm_integral_le_of_norm_le i2 (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    by_cases hz : z ∈ annulus (d / 2) d
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have e2 := h.half_lt_norm hz.2 hz.1.le
      rw [norm_div, div_le_iff₀ (one_half_pos.trans e2)]
      linarith [h.norm_dbar_le z (mem_ball_zero_iff.2 hz.2)]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hs' h)]
      simp
  have i4 := (h.contDiff_curvature hχ').continuous
  have i5 : Integrable fun z => χ z * (2 * (wirtinger q z).im) :=
    i4.integrable_of_hasCompactSupport χ.hasCompactSupport.mul_right
  calc ∫ z, |χ z * (2 * (wirtinger q z).im)|
      ≤ ∫ z, (χ z * (2 * (wirtinger q z).im) + 2 * |K| * χ z) := by
        refine integral_mono i5.abs (i5.add (i3.const_mul _)) fun z => ?_
        beta_reduce
        rw [abs_mul, abs_of_nonneg χ.nonneg, mul_comm (2 * |K|), ← mul_add]
        by_cases hz : z ∈ ball (0 : ℂ) d
        · refine mul_le_mul_of_nonneg_left (abs_le.2 ?_) χ.nonneg
          have := h.neg_le_curvature z hz
          constructor <;> linarith [le_abs_self K, abs_nonneg K]
        · rw [χ.zero_of_le_dist (by
            rw [dist_zero_right]
            linarith [not_lt.1 fun h => hz (mem_ball_zero_iff.2 h)]), zero_mul, zero_mul]
    _ = (∫ z, 2 * (wirtinger q z).im * χ z) + 2 * |K| * ∫ z, χ z := by
        rw [integral_add i5 (i3.const_mul _), integral_const_mul]
        simp only [mul_comm (χ _)]
    _ ≤ _ := by
        have h4 := (abs_le.1 h2).1
        have h5 := (abs_le.1 ((abs_re_le_norm _).trans h3)).1
        rw [h1]
        push_cast
        linarith

/-- **A complex gauge transformation** of polynomial size that makes the bundle trivial. -/
theorem exists_gauge (hd : 0 < d) (K : ℝ) (m : ℕ) {R : ℝ} (hR : d / 2 < R) (hRd : R < d) :
    ∃ n : ℕ, ∀ {r η : ℝ} {q w : ℂ → ℂ}, n ≤ r → η ≤ 1 → IsDiscSection K r η d m q w →
      ∃ u : ℂ → ℂ, ContDiffOn ℝ ∞ u (ball 0 R) ∧ ∀ z ∈ ball 0 R, wirtingerBar u z = I / 2 * q z ∧
        ‖exp (u z)‖ ≤ r ^ n ∧ ‖exp (-u z)‖ ≤ r ^ n := by
  have hR0 : 0 < R := (half_pos hd).trans hR
  obtain ⟨R', hR1, hR2⟩ := exists_between hRd
  let χ : ContDiffBump (0 : ℂ) := ⟨R, R', hR0, hR1⟩
  obtain ⟨B, hB⟩ := exists_integral_abs_le hd K m (χ := χ) hR hR2
  obtain ⟨C, hC, hlog⟩ := exists_abs_sub_le_log (hR0.trans hR1).le (convex_ball (0 : ℂ) R)
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hR1.le))
  set a := C * (1 + |B| * (1 + Real.log (|K| + 1))) + C * |B|
  refine ⟨⌈a⌉₊ + 3, fun {r η q w} hr hη h => ?_⟩
  push_cast at hr
  have hr3 : 3 ≤ r := by linarith [(Nat.cast_nonneg ⌈a⌉₊ : (0 : ℝ) ≤ _)]
  have hconst {f : ℂ → ℂ} : TendstoUniformlyOn (fun _ : ℕ => f) f atTop (ball 0 d) :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => .of_forall fun _ x _ => by simpa
  have h0 : dbar q (fun _ => 0) = fun _ => 0 := by
    ext z
    simp [dbar, wirtingerBar]
  obtain ⟨u, _, hu, -, hu'⟩ := exists_eq_exp_mul (χ := χ) hR2 (q := fun _ => q) (α := fun _ _ => 0)
    (fun _ => h.contDiffOn_connection) (fun _ => contDiffOn_const) hconst hconst hconst
      (by simpa only [h0] using hconst)
  set μ : ℂ → ℝ := fun z => χ z * (2 * (wirtinger q z).im)
  have hμ : ContDiff ℝ ∞ μ := h.contDiff_curvature hR2
  have hμ0 (z : ℂ) (hz : z ∉ closedBall (0 : ℂ) R') : μ z = 0 := by
    simp only [μ, χ.zero_of_le_dist (not_le.1 hz).le, zero_mul]
  set T := cauchyTransform fun z => (μ z : ℂ)
  have hT : ContDiff ℝ ∞ T := (contDiff_cauchyTransform (ofRealCLM.contDiff.comp hμ)
    (χ.hasCompactSupport.mul_right.comp_left ofReal_zero)).1
  replace hu' (z : ℂ) (hz : z ∈ ball 0 R) : wirtingerBar u z = I / 2 * q z ∧
      wirtinger u z = -(1 / 2) * T z + I / 2 * conj (q z) := by
    have h1 := (hu' z hz).2
    simpa [T, μ] using h1
  replace hu : ContDiffOn ℝ ∞ u (ball 0 R) := by
    have hq := h.contDiffOn_connection.mono (ball_subset_ball hRd.le)
    have h1 : ContDiffOn ℝ ∞ (wirtinger u) (ball 0 R) :=
      ((contDiff_const.mul hT).contDiffOn.add (contDiffOn_const.mul
        (conjCLE.contDiff.comp_contDiffOn hq))).congr fun z hz => (hu' z hz).2
    have h2 : ContDiffOn ℝ ∞ (wirtingerBar u) (ball 0 R) :=
      (contDiffOn_const.mul hq).congr fun z hz => (hu' z hz).1
    exact contDiffOn_infty.2 fun n => (contDiffOn_succ_of_wirtinger isOpen_ball hu
      (contDiffOn_infty.1 h1 n) (contDiffOn_infty.1 h2 n)).of_le (mod_cast n.le_succ)
  have hud (z : ℂ) (hz : z ∈ ball 0 R) : DifferentiableAt ℝ u z :=
    (hu.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hlog' := hlog (μ := μ) (h := fun z => -2 * (u z).re) (B := |B|) (M := (|K| + 1) * r)
    hμ.continuous hμ0 (by nlinarith [abs_nonneg K]) (fun z => ?_)
    ((hB hη h).trans (le_abs_self B)) fun z hz => ?_
  · refine ⟨fun z => u z - u 0, hu.sub contDiffOn_const, fun z hz => ⟨?_, ?_⟩⟩
    · rw [← (hu' z hz).1, wirtingerBar, wirtingerBar, fderiv_sub_const]
    have h1 := hlog' z hz 0 (mem_ball_self hR0)
    have hl : 1 ≤ Real.log r := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have h2 : |(u z).re - (u 0).re| ≤ Real.log r * a := by
      have e1 : |-2 * (u z).re - -2 * (u 0).re| = 2 * |(u z).re - (u 0).re| := by
        rw [← mul_sub, abs_mul]
        norm_num
      rw [e1, Real.log_mul (by positivity) (by positivity)] at h1
      have e2 : 0 ≤ Real.log (|K| + 1) := Real.log_nonneg (by linarith [abs_nonneg K])
      have e3 := mul_le_mul_of_nonneg_left hl
        (show 0 ≤ C * (1 + |B| * (1 + Real.log (|K| + 1))) by positivity)
      simp only [a]
      linarith [abs_nonneg ((u z).re - (u 0).re)]
    replace h2 : Real.exp |(u z).re - (u 0).re| ≤ r ^ (⌈a⌉₊ + 3) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
      refine Real.exp_le_exp.2 (h2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith)))
      push_cast
      linarith [Nat.le_ceil a]
    rw [norm_exp, norm_exp]
    refine ⟨(Real.exp_le_exp.2 ?_).trans h2, (Real.exp_le_exp.2 ?_).trans h2⟩
    · exact le_abs_self _
    · rw [neg_re]
      exact neg_le_abs _
  · by_cases hz : z ∈ ball (0 : ℂ) d
    · have h1 : |χ z| ≤ 1 := abs_le.2 ⟨by linarith [χ.nonneg (x := z)], χ.le_one⟩
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans ((h.abs_curvature_le z hz).trans ?_)
      nlinarith [le_abs_self K]
    · rw [hμ0 z fun h => hz (closedBall_subset_ball hR2 h), abs_zero]
      positivity
  · have h1 : HasFDerivAt (fun z => -2 * (u z).re) ((-2 : ℝ) • reCLM.comp (fderiv ℝ u z)) z :=
      (reCLM.hasFDerivAt.comp z (hud z hz).hasFDerivAt).const_mul (-2)
    refine ⟨h1.differentiableAt, fun v => ?_⟩
    rw [h1.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, fderiv_apply_eq, hu' z hz]
    simp
    ring

end IsDiscSection

end SeibergWitten.VortexPosition
