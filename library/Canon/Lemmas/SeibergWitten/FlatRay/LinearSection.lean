/-
The equation for the displacement of zeros along a flat ray.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ClosedForm.SubmeanValue
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger

/-!
# The displacement of zeros along a ray

To first order the distance `g` of the zeros of a spinor from a flat ray solves a linear equation on
the plane, whose coefficients are given by the length `k` of the field on the ray. If `k` is nearly
constant, the equation has the sign for which solutions decrease towards the middle of a disc.

## Main results

* `SeibergWitten.FlatRay.exists_norm_centre_le`: the displacement is smaller in the middle.
-/

open Complex Filter Metric Set Topology
open StableMappingClass.Moduli (wirtingerBar)
open scoped ComplexConjugate ContDiff RealInnerProductSpace

namespace SeibergWitten.FlatRay

/-- The second derivatives of the square of the length, compared with a quadratic function. -/
private theorem fderiv_fderiv_norm_sq_sub {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 2 g z) (c : ℝ)
    (v : ℂ) : fderiv ℝ (fderiv ℝ fun w => ‖g w‖ ^ 2 - c * ‖w‖ ^ 2) z v v =
      2 * (‖fderiv ℝ g z v‖ ^ 2 + ⟪g z, fderiv ℝ (fderiv ℝ g) z v v⟫ - c * ‖v‖ ^ 2) := by
  have h1 : (fderiv ℝ fun w => ‖g w‖ ^ 2 - c * ‖w‖ ^ 2) =ᶠ[𝓝 z]
      fun w => 2 • (innerSL ℝ (g w)).comp (fderiv ℝ g w) - (c • 2 • innerSL ℝ (E := ℂ)) w := by
    filter_upwards [hg.eventually (by simp)] with w hw
    exact ((hw.differentiableAt (by simp)).hasFDerivAt.norm_sq.sub
      ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul c)).fderiv
  have h2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) z :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fun w => innerSL ℝ (g w)) ((innerSL ℝ).comp (fderiv ℝ g z)) z :=
    (innerSL ℝ (E := ℂ)).hasFDerivAt.comp z (hg.differentiableAt (by simp)).hasFDerivAt
  rw [h1.fderiv_eq, (((h3.clm_comp h2).fun_const_smul 2).fun_sub
    (ContinuousLinearMap.hasFDerivAt _)).fderiv]
  have h4 : innerSL ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  simp
  linear_combination -2 * c * h4

/-- The Laplacian of a solution of the linear equation, in the direction of the solution. -/
private theorem inner_add_eq {k : ℝ → ℝ} {g : ℂ → ℂ} {z : ℂ} (hk : ContDiff ℝ ∞ k)
    (hg : ContDiffAt ℝ 2 g z)
    (h : ∀ᶠ ζ in 𝓝 z, k ζ.im * (fderiv ℝ g ζ 1 + I * fderiv ℝ g ζ I) =
      I * (conj (g ζ) - (deriv k ζ.im * (g ζ).re : ℝ))) :
    k z.im ^ 2 * ⟪g z, fderiv ℝ (fderiv ℝ g) z 1 1 + fderiv ℝ (fderiv ℝ g) z I I⟫ =
      ((1 - deriv k z.im) ^ 2 - k z.im * iteratedDeriv 2 k z.im) * (g z).re ^ 2 + (g z).im ^ 2 -
        k z.im * deriv k z.im * ⟪g z, fderiv ℝ g z I⟫ := by
  have hs : fderiv ℝ (fderiv ℝ g) z 1 I = fderiv ℝ (fderiv ℝ g) z I 1 :=
    (hg.isSymmSndFDerivAt (by simp)).eq 1 I
  have h0 := h.self_of_nhds
  have hg1 := (hg.differentiableAt (by simp)).hasFDerivAt
  have hg2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) z :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hk1 : HasFDerivAt (fun ζ : ℂ => k ζ.im) (deriv k z.im • imCLM) z :=
    (hk.differentiable (by simp) z.im).hasDerivAt.comp_hasFDerivAt z imCLM.hasFDerivAt
  have hk2 : HasFDerivAt (fun ζ : ℂ => deriv k ζ.im) (iteratedDeriv 2 k z.im • imCLM) z := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hk.deriv' (n := ∞)).differentiable (by simp) z.im).hasDerivAt.comp_hasFDerivAt z
      imCLM.hasFDerivAt
  have h1 := ((ofRealCLM.hasFDerivAt.comp z hk1).mul ((hg2.clm_apply (hasFDerivAt_const 1 z)).add
    ((hg2.clm_apply (hasFDerivAt_const I z)).const_mul I)))
  have h2 := (((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hg1).sub (ofRealCLM.hasFDerivAt.comp z
    (hk2.mul (reCLM.hasFDerivAt.comp z hg1)))).const_mul I
  have h3 := h1.unique (h2.congr_of_eventuallyEq h)
  have h4 := DFunLike.congr_fun h3 1
  have h5 := DFunLike.congr_fun h3 I
  simp at h4 h5
  rw [hs] at h4
  have r0 := congrArg re h0
  have i0 := congrArg im h0
  have r1 := congrArg re h4
  have i1 := congrArg im h4
  have r2 := congrArg re h5
  have i2 := congrArg im h5
  simp at r0 i0 r1 i1 r2 i2
  simp only [Complex.inner, mul_re, add_re, add_im, conj_re, conj_im]
  linear_combination (g z).re * (k z.im * (r1 + i2) + (1 - deriv k z.im) * i0) +
    (g z).im * (k z.im * (i1 - r2) + r0)

/-- The Laplacian of the square of a solution is positive if the field is nearly constant. -/
private theorem norm_sq_le {k : ℝ → ℝ} {g : ℂ → ℂ} {z : ℂ} {C θ : ℝ} (hk : ContDiff ℝ ∞ k)
    (hg : ContDiffAt ℝ 2 g z)
    (h : ∀ᶠ ζ in 𝓝 z, k ζ.im * (fderiv ℝ g ζ 1 + I * fderiv ℝ g ζ I) =
      I * (conj (g ζ) - (deriv k ζ.im * (g ζ).re : ℝ)))
    (hθ : θ * (4 + 2 * C) = 1) (hk1 : 1 ≤ k z.im) (hk2 : k z.im ≤ C) (hk3 : |deriv k z.im| ≤ θ)
    (hk4 : |iteratedDeriv 2 k z.im| ≤ θ) :
    ‖g z‖ ^ 2 / 2 ≤ k z.im ^ 2 * (‖fderiv ℝ g z 1‖ ^ 2 + ⟪g z, fderiv ℝ (fderiv ℝ g) z 1 1⟫ +
      (‖fderiv ℝ g z I‖ ^ 2 + ⟪g z, fderiv ℝ (fderiv ℝ g) z I I⟫)) := by
  have hL := inner_add_eq hk hg h
  rw [inner_add_right] at hL
  generalize k z.im = K at *
  generalize deriv k z.im = K₁ at *
  generalize iteratedDeriv 2 k z.im = K₂ at *
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans hk3
  have h3 : K * K₂ ≤ 1 / 2 - 2 * θ := by nlinarith [le_abs_self K₂]
  have h4 : K₁ ≤ θ := (le_abs_self _).trans hk3
  have h5 : K₁ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hk3.trans (by nlinarith))
  -- the mixed term
  have h6 : K * K₁ * ⟪g z, fderiv ℝ g z I⟫ ≤
      K ^ 2 * ‖fderiv ℝ g z I‖ ^ 2 + K₁ ^ 2 / 4 * ‖g z‖ ^ 2 := by
    have h7 := abs_real_inner_le_norm (g z) (fderiv ℝ g z I)
    have h8 : K * K₁ * ⟪g z, fderiv ℝ g z I⟫ ≤ K * |K₁| * (‖g z‖ * ‖fderiv ℝ g z I‖) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ K)]
      gcongr
    nlinarith [sq_nonneg (K * ‖fderiv ℝ g z I‖ - |K₁| / 2 * ‖g z‖), sq_abs K₁]
  have h7 : ‖g z‖ ^ 2 = (g z).re ^ 2 + (g z).im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    ring
  have h8 : 1 / 2 * (g z).re ^ 2 ≤ ((1 - K₁) ^ 2 - K * K₂ - K₁ ^ 2 / 4) * (g z).re ^ 2 := by
    gcongr
    nlinarith [sq_nonneg K₁]
  have h9 : 1 / 2 * (g z).im ^ 2 ≤ (1 - K₁ ^ 2 / 4) * (g z).im ^ 2 := by
    gcongr
    linarith
  have h10 : 0 ≤ K ^ 2 * ‖fderiv ℝ g z 1‖ ^ 2 := by positivity
  rw [h7] at h6 ⊢
  linarith

/-- **The displacement of zeros** is smaller in the middle of a disc. -/
theorem exists_norm_centre_le (C : ℝ) : ∃ θ q : ℝ, 0 < θ ∧ 0 ≤ q ∧ q < 1 ∧ ∀ {k : ℝ → ℝ} {g : ℂ → ℂ}
    {m : ℝ}, ContDiff ℝ ∞ k → (∀ t, |t| < 1 → 1 ≤ k t ∧ k t ≤ C ∧ |deriv k t| ≤ θ ∧
      |iteratedDeriv 2 k t| ≤ θ) → ContDiffOn ℝ ∞ g (ball 0 1) → (∀ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ ≤ m ∧
        wirtingerBar g ζ = I / 2 * ((conj (g ζ) - (deriv k ζ.im * (g ζ).re : ℝ)) / k ζ.im)) →
      ‖g 0‖ ≤ q * m := by
  have ha0 : 0 < 1 / (4 * C ^ 2 + 1) := by positivity
  have ha1 : 1 / (4 * C ^ 2 + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg C]
  set a := 1 / (4 * C ^ 2 + 1) with ha
  refine ⟨1 / (4 + 2 * |C|), √(1 - a), by positivity, Real.sqrt_nonneg _,
    (Real.sqrt_lt' one_pos).2 (by linarith), fun {k g m} hk hkt hg hgζ => ?_⟩
  have hm : 0 ≤ m := (norm_nonneg _).trans (hgζ 0 (mem_ball_self one_pos)).1
  by_contra! h
  have h0 : (1 - a) * m ^ 2 < ‖g 0‖ ^ 2 := by
    have h1 := pow_lt_pow_left₀ h (by positivity) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt (by linarith)] at h1
  -- a maximum inside
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (1 - a * r ^ 2) * m ^ 2 < ‖g 0‖ ^ 2 := by
    have h1 : ContinuousAt (fun r : ℝ => (1 - a * r ^ 2) * m ^ 2) 1 := by fun_prop
    have h2 := h1.eventually_lt (continuousAt_const (y := ‖g 0‖ ^ 2)) (by simpa using h0)
    obtain ⟨r, hr, hr0⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
    exact ⟨r, hr0.1, hr0.2, hr⟩
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    (nonempty_closedBall.2 hr0.le) (f := fun ζ => ‖g ζ‖ ^ 2 - m ^ 2 * a * ‖ζ‖ ^ 2)
    (((hg.continuousOn.mono hsub).norm.pow 2).sub (by fun_prop))
  have hz0 : ‖g 0‖ ^ 2 ≤ ‖g z‖ ^ 2 - m ^ 2 * a * ‖z‖ ^ 2 := by
    simpa using hmax (mem_closedBall_self hr0.le)
  have hz1 : ‖z‖ < r := by
    refine (mem_closedBall_zero_iff.1 hz).lt_of_ne fun h1 => ?_
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hgζ z (hsub hz)).1 2
    rw [h1] at hz0
    nlinarith
  have hzb : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds (hsub hz)
  have hloc : IsLocalMax (fun ζ => ‖g ζ‖ ^ 2 - m ^ 2 * a * ‖ζ‖ ^ 2) z :=
    hmax.isLocalMax (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hz1))
  have hgz : ContDiffAt ℝ 2 g z := (hg.contDiffAt hzb).of_le (by norm_cast)
  -- the second derivatives there
  have hv : ∀ v : ℂ, ‖fderiv ℝ g z v‖ ^ 2 + ⟪g z, fderiv ℝ (fderiv ℝ g) z v v⟫ ≤
      m ^ 2 * a * ‖v‖ ^ 2 := fun v => by
    have h1 := hloc.fderiv_fderiv_apply_nonpos
      ((hgz.norm_sq ℝ).sub (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt)) v
    rw [fderiv_fderiv_norm_sq_sub hgz] at h1
    linarith
  obtain ⟨hk1, hk2, hk3, hk4⟩ := hkt z.im ((abs_im_le_norm z).trans_lt (hz1.trans hr1))
  have hL : ∀ᶠ ζ in 𝓝 z, k ζ.im * (fderiv ℝ g ζ 1 + I * fderiv ℝ g ζ I) =
      I * (conj (g ζ) - (deriv k ζ.im * (g ζ).re : ℝ)) := by
    filter_upwards [hzb] with ζ hζ
    have h1 := (hgζ ζ hζ).2
    have h2 : (k ζ.im : ℂ) ≠ 0 := by
      have := (hkt ζ.im ((abs_im_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ))).1
      exact_mod_cast (by linarith : k ζ.im ≠ 0)
    rw [StableMappingClass.Moduli.wirtingerBar] at h1
    field_simp at h1
    linear_combination h1
  have hC : 1 ≤ C := hk1.trans hk2
  rw [abs_of_nonneg (by linarith : 0 ≤ C)] at hk3 hk4
  have h3 := norm_sq_le hk hgz hL (one_div_mul_cancel (by linarith)) hk1 hk2 hk3 hk4
  have h1 := hv 1
  have h2 := hv I
  rw [norm_one, one_pow, mul_one] at h1
  rw [norm_I, one_pow, mul_one] at h2
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg (k z.im))
  have h5 : k z.im ^ 2 * (m ^ 2 * a + m ^ 2 * a) ≤ C ^ 2 * (m ^ 2 * a + m ^ 2 * a) := by gcongr
  have h6 : 1 - a = 4 * C ^ 2 * a := by
    rw [ha]
    field_simp
    ring
  rw [h6] at h0
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg m) ha0.le) (sq_nonneg ‖z‖)]

end SeibergWitten.FlatRay
