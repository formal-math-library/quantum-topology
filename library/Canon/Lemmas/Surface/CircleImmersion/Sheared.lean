/-
A sheared circle: the image of an immersion of the circle of class C¹ and of no smooth one.
-/
import Canon.Lemmas.Surface.CircleImmersion
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# A sheared circle

The unit circle `x² + y² = 1` pushed by the shear `(x, y) ↦ (x + |y|^(3/2), y)`, which is of class
`C¹`, is the image of an injective immersion of the circle of class `C¹`, and of no smooth
immersion of the circle: at the point `1` it turns too sharply.

## Main statements

* `Surface.CircleImmersion.not_exists_of_rpow_le`: a subset of the plane that leaves a vertical
  line at a point at least as fast as `|y|^(3/2)` is not the image of a smooth immersion of the
  circle.
* `Surface.CircleImmersion.sheared`: the sheared circle, an injective immersion of class `C¹`.
* `Surface.CircleImmersion.not_exists_sheared`: its image is not the image of a smooth immersion.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Asymptotics

namespace Surface.CircleImmersion

/-- A function with two continuous derivatives that is stationary at a point differs from its
value there by at most a multiple of the square of the distance. -/
theorem isBigO_sub_sq_of_deriv_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {t₀ : ℝ}
    (h : deriv f t₀ = 0) : (fun t => f t - f t₀) =O[𝓝 t₀] fun t => (t - t₀) ^ 2 := by
  have h1 := taylor_isLittleO_univ (x₀ := t₀) (n := 2) (f := f) (by exact_mod_cast hf)
  have h2 : (fun t => f t - f t₀) = fun t => (f t - taylorWithinEval f 2 univ t₀ t) +
      (iteratedDeriv 2 f t₀ / 2) * (t - t₀) ^ 2 := by
    funext t
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_univ, iteratedDerivWithin_univ]
    simp [iteratedDeriv_one, h, Nat.factorial]
    ring
  rw [h2]
  exact h1.isBigO.add ((isBigO_refl _ _).const_mul_left _)

/-- A subset of the plane that near one of its points `p` lies to the right of the curve
`x = c |y|^(3/2)` through `p`, with `c > 0`, is not the image of a smooth immersion of the
circle. -/
theorem not_exists_of_rpow_le {C : Set ℂ} {p : ℂ} (hp : p ∈ C) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ w in 𝓝[C] p, c * |w.im - p.im| ^ (3 / 2 : ℝ) ≤ w.re - p.re) :
    ¬ ∃ γ : Circle → ℂ, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ ∧
      (∀ z, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) γ z)) ∧ range γ = C := by
  rintro ⟨γ, hsm, hd, rfl⟩
  obtain ⟨z₀, rfl⟩ := hp
  obtain ⟨t₀, rfl⟩ := Circle.exp_surjective z₀
  have hh : ContDiff ℝ ∞ (γ ∘ Circle.exp) := (hsm.comp contMDiff_circleExp).contDiff
  have hdiff : DifferentiableAt ℝ (γ ∘ Circle.exp) t₀ := hh.differentiable (by simp) t₀
  have hre : ContDiff ℝ ∞ fun t => ((γ ∘ Circle.exp) t).re := Complex.reCLM.contDiff.comp hh
  have hre' : HasDerivAt (fun t => ((γ ∘ Circle.exp) t).re) (deriv (γ ∘ Circle.exp) t₀).re t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hdiff.hasDerivAt
  have him' : HasDerivAt (fun t => ((γ ∘ Circle.exp) t).im) (deriv (γ ∘ Circle.exp) t₀).im t₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hdiff.hasDerivAt
  have hlim : Tendsto (γ ∘ Circle.exp) (𝓝 t₀) (𝓝[range γ] γ (Circle.exp t₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hdiff.continuousAt, Eventually.of_forall fun t => ⟨_, rfl⟩⟩
  have h' : ∀ᶠ t in 𝓝 t₀, c * |((γ ∘ Circle.exp) t).im - ((γ ∘ Circle.exp) t₀).im| ^ (3 / 2 : ℝ) ≤
      ((γ ∘ Circle.exp) t).re - ((γ ∘ Circle.exp) t₀).re := hlim.eventually h
  have h1 : (deriv (γ ∘ Circle.exp) t₀).re = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero (h'.mono fun t ht => ?_) hre'
    have h0 : 0 ≤ c * |((γ ∘ Circle.exp) t).im - ((γ ∘ Circle.exp) t₀).im| ^ (3 / 2 : ℝ) := by
      positivity
    exact sub_nonneg.1 (h0.trans ht)
  have h2 : (deriv (γ ∘ Circle.exp) t₀).im ≠ 0 := by
    intro h0
    refine Manifold.mfderiv_comp_circleExp_ne_zero (hsm.mdifferentiableAt (by simp))
      (hd (Circle.exp t₀)) ?_
    have h3 : deriv (γ ∘ Circle.exp) t₀ = 0 := Complex.ext h1 h0
    rw [mfderiv_eq_fderiv, hdiff.hasDerivAt.hasFDerivAt.fderiv, h3]
    refine ContinuousLinearMap.ext_ring ?_
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_zero]
    rfl
  have h2' : (fun t => t - t₀) =O[𝓝 t₀]
      fun t => ((γ ∘ Circle.exp) t).im - ((γ ∘ Circle.exp) t₀).im := by
    have h3 := (him'.isTheta_sub h2).isBigO_symm
    rwa [prod_pure, isBigO_map] at h3
  have h3 : (fun t => ((γ ∘ Circle.exp) t).re - ((γ ∘ Circle.exp) t₀).re) =O[𝓝 t₀]
      fun t => (((γ ∘ Circle.exp) t).im - ((γ ∘ Circle.exp) t₀).im) ^ 2 :=
    (isBigO_sub_sq_of_deriv_eq_zero (contDiff_infty.1 hre 2)
      (hre'.deriv.trans h1)).trans (h2'.pow 2)
  obtain ⟨K, hK⟩ := h3.bound
  have h4 : Tendsto (fun t => K * |((γ ∘ Circle.exp) t).im - ((γ ∘ Circle.exp) t₀).im| ^
      (1 / 2 : ℝ)) (𝓝 t₀) (𝓝 0) := by
    have h5 : ContinuousAt (fun t => K * |((γ ∘ Circle.exp) t).im - ((γ ∘ Circle.exp) t₀).im| ^
        (1 / 2 : ℝ)) t₀ :=
      continuousAt_const.mul (((him'.continuousAt.sub continuousAt_const).abs).rpow_const
        (Or.inr (by norm_num)))
    have h6 := h5.tendsto
    simpa using h6
  obtain ⟨t, ⟨⟨h5, h6⟩, h7⟩, h8⟩ := (((h'.and hK).and (h4.eventually (gt_mem_nhds hc))).filter_mono
    nhdsWithin_le_nhds |>.and (him'.eventually_ne h2 (c := ((γ ∘ Circle.exp) t₀).im))).exists
  have h9 : 0 < |((γ ∘ Circle.exp) t).im - ((γ ∘ Circle.exp) t₀).im| := abs_pos.2 (sub_ne_zero.2 h8)
  rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs] at h6
  have h10 := h5.trans ((le_abs_self _).trans h6)
  generalize |((γ ∘ Circle.exp) t).im - ((γ ∘ Circle.exp) t₀).im| = a at h7 h9 h10
  have h11 : a ^ 2 = a ^ (1 / 2 : ℝ) * a ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add h9, ← Real.rpow_natCast]
    norm_num
  rw [h11, ← mul_assoc] at h10
  exact absurd (le_of_mul_le_mul_right h10 (Real.rpow_pos_of_pos h9 _)) (not_le.2 h7)

/-- The sheared circle: the unit circle `x² + y² = 1` pushed by `(x, y) ↦ (x + |y|^(3/2), y)`. -/
noncomputable def sheared (z : Circle) : ℂ := ⟨(z : ℂ).re + |(z : ℂ).im| ^ (3 / 2 : ℝ), (z : ℂ).im⟩

/-- The shears `(x, y) ↦ (x + c |y|^(3/2), y)` of the plane are of class `C¹`. -/
theorem contDiff_shear (c : ℝ) :
    ContDiff ℝ 1 fun w : ℂ => (⟨w.re + c * |w.im| ^ (3 / 2 : ℝ), w.im⟩ : ℂ) := by
  have hre : ContDiff ℝ 1 fun w : ℂ => w.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 fun w : ℂ => w.im := Complex.imCLM.contDiff
  have h1 : ContDiff ℝ 1 fun w : ℂ => |w.im| ^ (3 / 2 : ℝ) := him.norm_rpow (by norm_num)
  have h2 : (fun w : ℂ => (⟨w.re + c * |w.im| ^ (3 / 2 : ℝ), w.im⟩ : ℂ)) =
      fun w : ℂ => ((w.re + c * |w.im| ^ (3 / 2 : ℝ) : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
    funext w
    apply Complex.ext <;> simp
  rw [h2]
  exact (Complex.ofRealCLM.contDiff.comp (hre.add (contDiff_const.mul h1))).add
    ((Complex.ofRealCLM.contDiff.comp him).mul contDiff_const)

/-- The sheared circle is of class `C¹`. -/
theorem contMDiff_sheared : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 sheared := by
  have h := (contDiff_shear 1).contMDiff.comp (Manifold.contMDiff_circle_coe (n := 1))
  simp only [one_mul] at h
  exact h

/-- The sheared circle is injective. -/
theorem injective_sheared : Injective sheared := by
  intro z w h
  obtain ⟨h2, h1⟩ := Complex.ext_iff.1 h
  change (z : ℂ).im = (w : ℂ).im at h1
  change (z : ℂ).re + |(z : ℂ).im| ^ (3 / 2 : ℝ) = (w : ℂ).re + |(w : ℂ).im| ^ (3 / 2 : ℝ) at h2
  rw [h1] at h2
  exact Circle.ext (Complex.ext (add_right_cancel h2) h1)

/-- The sheared circle is an immersion. -/
theorem injective_mfderiv_sheared (z : Circle) :
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) sheared z) := by
  refine injective_mfderiv_of_comp (I' := 𝓘(ℝ, ℂ))
    (φ := fun w : ℂ => (⟨w.re + (-1) * |w.im| ^ (3 / 2 : ℝ), w.im⟩ : ℂ))
    ((contDiff_shear (-1)).contMDiff.mdifferentiableAt (by simp))
    (contMDiff_sheared.mdifferentiableAt (by simp)) ?_
  have h : (fun w : ℂ => (⟨w.re + (-1) * |w.im| ^ (3 / 2 : ℝ), w.im⟩ : ℂ)) ∘ sheared =
      fun z : Circle => (z : ℂ) := by
    funext z
    apply Complex.ext <;> simp [sheared]
  rw [h]
  exact injective_mfderiv_coe z

/-- The image of the sheared circle. -/
theorem range_sheared : range sheared =
    {w : ℂ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ w.re = x + |y| ^ (3 / 2 : ℝ) ∧ w.im = y} := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(z : ℂ).re, (z : ℂ).im, coord_sq z, rfl, rfl⟩
  · rintro ⟨x, y, h, h1, h2⟩
    obtain ⟨z, rfl, rfl⟩ := exists_coord h
    exact ⟨z, Complex.ext h1.symm h2.symm⟩

/-- The sheared circle is not the image of a smooth immersion of the circle. -/
theorem not_exists_sheared : ¬ ∃ γ : Circle → ℂ, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ ∧
    (∀ z, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) γ z)) ∧ range γ =
      {w : ℂ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ w.re = x + |y| ^ (3 / 2 : ℝ) ∧ w.im = y} := by
  refine not_exists_of_rpow_le (p := 1) ⟨1, 0, by norm_num, by simp, by simp⟩
    (c := 1 / 2) (by norm_num) ?_
  have h1 : ∀ᶠ w : ℂ in 𝓝 1, 1 / 2 < w.re :=
    Complex.continuous_re.continuousAt.eventually_const_lt (by simp; norm_num)
  have h2 : ∀ᶠ w : ℂ in 𝓝 1, |w.im| < 1 / 4 :=
    (Complex.continuous_im.abs.continuousAt (x := (1 : ℂ))).eventually_lt_const (by simp)
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
  rintro w h3 h4 ⟨x, y, h, h5, rfl⟩
  rw [Complex.one_im, sub_zero, Complex.one_re]
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, 0 ≤ s ∧ |w.im| = s ^ 2 :=
    ⟨√|w.im|, Real.sqrt_nonneg _, (Real.sq_sqrt (abs_nonneg _)).symm⟩
  have h6 : |w.im| ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [hs', ← Real.rpow_natCast, ← Real.rpow_mul hs, ← Real.rpow_natCast]
    norm_num
  have h7 : w.im ^ 2 = s ^ 4 := by
    rw [← sq_abs, hs']
    ring
  rw [h6] at h5 ⊢
  rw [h7] at h
  rw [hs'] at h4
  have h8 : s < 1 / 2 := by nlinarith
  have h9 : s ^ 3 ≤ 1 / 8 := by
    have := pow_le_pow_left₀ hs h8.le 3
    norm_num at this ⊢
    exact this
  have h10 : s ^ 4 ≤ s ^ 3 / 2 := by
    have := mul_le_mul_of_nonneg_left h8.le (pow_nonneg hs 3)
    linarith [pow_succ s 3]
  have h11 : x ≤ 1 := by nlinarith [pow_nonneg hs 4]
  nlinarith

end Surface.CircleImmersion
