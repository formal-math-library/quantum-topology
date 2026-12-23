/-
Smooth immersions of the circle: descent of periodic curves, a teardrop and a figure eight.
-/
import Canon.Surface.Curve
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Surface.Curve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Canon.Lemmas.Surface.CircleImmersion.Basic

/-!
# Smooth immersions of the circle

A smooth closed curve on a manifold is a smooth map of the unit circle `Circle`; it is an
immersion when its differential is injective at every point.  This file collects the facts about
such maps that are used for loops on surfaces (`Canon.Surface.SmoothLoop`).

## Main statements

* `Surface.CircleImmersion.exists_of_periodic`: a smooth curve of period `2π` on the line with
  nowhere vanishing velocity descends to a smooth immersion of the circle.
* `Surface.CircleImmersion.injective_mfderiv_of_comp`: if `φ ∘ γ` has injective differential at
  a point, so has `γ`.
* `Surface.CircleImmersion.not_exists_of_re_im_min`: no smooth immersion of the circle into the
  plane has an image on which both coordinates are least at the same point (a corner).
* `Surface.CircleImmersion.teardrop`: a smooth injective map of the circle whose image has a
  cusp at the origin.
* `Surface.CircleImmersion.exists_figureEight`,
  `Surface.CircleImmersion.not_isSimpleClosedCurve_figureEight`: the figure eight
  `{(y, x y) : x² + y² = 1}` is the image of an immersion of the circle and is not a simple
  closed curve.
-/

open scoped Manifold ContDiff
open Set Function

namespace Surface.CircleImmersion

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']

/-- A smooth curve of period `2π` with nowhere vanishing velocity descends to a smooth immersion
of the circle with the same image. -/
theorem exists_of_periodic {γ : ℝ → S} (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hper : Periodic γ (2 * Real.pi)) (hd : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) :
    ∃ e : Circle → S, ContMDiff (𝓡 1) I ∞ e ∧ (∀ z, Injective (mfderiv (𝓡 1) I e z)) ∧
      range e = range γ ∧ ∀ t, e (Circle.exp t) = γ t := by
  have hsm' := Manifold.contMDiff_circleDescent hsm hper
  refine ⟨Manifold.circleDescent γ, hsm', fun z => ?_, Manifold.range_circleDescent hper,
    Manifold.circleDescent_exp hper⟩
  have hcomp : Manifold.circleDescent γ ∘ Circle.exp = γ :=
    funext (Manifold.circleDescent_exp hper)
  have h1 := Manifold.injective_mfderiv_of_comp_circleExp (e := Manifold.circleDescent γ)
    (t := Complex.arg z) (hsm'.mdifferentiableAt (by simp)) (by rw [hcomp]; exact hd _)
  rwa [Circle.exp_arg] at h1

/-- If a differentiable map `φ` after a differentiable map `γ` has injective differential at a
point, then so has `γ`. -/
theorem injective_mfderiv_of_comp {N : Type*} [TopologicalSpace N] {EN : Type*}
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
    {J : ModelWithCorners ℝ EN HN} [ChartedSpace HN N] {γ : N → S} {φ : S → S'} {z : N}
    (hφ : MDifferentiableAt I I' φ (γ z)) (hγ : MDifferentiableAt J I γ z)
    (h : Injective (mfderiv J I' (φ ∘ γ) z)) : Injective (mfderiv J I γ z) := by
  rw [mfderiv_comp z hφ hγ] at h
  exact Injective.of_comp (f := mfderiv I I' φ (γ z)) h

/-- A smooth curve run at a constant non-zero speed has non-zero velocity where the curve
has. -/
theorem mfderiv_comp_mul_ne_zero {γ : ℝ → S} (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {c : ℝ}
    (hc : c ≠ 0) {t : ℝ} (hd : mfderiv 𝓘(ℝ, ℝ) I γ (c * t) ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (c * t)) t ≠ 0 := by
  intro h0
  apply hd
  have hφ : DifferentiableAt ℝ (fun t : ℝ => c * t) t := differentiableAt_id.const_mul c
  have hcomp : mfderiv 𝓘(ℝ, ℝ) I (γ ∘ fun t : ℝ => c * t) t =
      (mfderiv 𝓘(ℝ, ℝ) I γ (c * t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => c * t) t) :=
    mfderiv_comp t (hsm.mdifferentiableAt (by simp)) hφ.mdifferentiableAt
  have h1 : mfderiv 𝓘(ℝ, ℝ) I γ (c * t)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => c * t) t (1 : ℝ)) = 0 :=
    DFunLike.congr_fun (hcomp.symm.trans h0) (1 : ℝ)
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => c * t) t (1 : ℝ) = c := by
    rw [mfderiv_eq_fderiv]
    show fderiv ℝ (fun t : ℝ => c * t) t 1 = c
    rw [fderiv_apply_one_eq_deriv, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  rw [h2] at h1
  have key : ∀ A : ℝ →L[ℝ] E, A c = 0 → A = 0 := by
    intro A hA
    refine ContinuousLinearMap.ext_ring ?_
    have h3 : A 1 = c⁻¹ • A c := by
      rw [← map_smul, smul_eq_mul, inv_mul_cancel₀ hc]
    rw [h3, hA, smul_zero]
    rfl
  exact key _ h1

end General

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth closed curve of period `2π` in a normed space with nowhere vanishing derivative is
a smooth immersion of the circle: it factors through `t ↦ exp (i t)`. -/
theorem exists_of_hasDerivAt {f f' : ℝ → V} (hf : ContDiff ℝ ∞ f)
    (hper : Periodic f (2 * Real.pi)) (hd : ∀ t, HasDerivAt f (f' t) t) (h0 : ∀ t, f' t ≠ 0) :
    ∃ e : Circle → V, ContMDiff (𝓡 1) 𝓘(ℝ, V) ∞ e ∧
      (∀ z, Injective (mfderiv (𝓡 1) 𝓘(ℝ, V) e z)) ∧ range e = range f ∧
      ∀ t, e (Circle.exp t) = f t :=
  exists_of_periodic hf.contMDiff hper fun t => mfderiv_ne_zero_of_hasDerivAt (hd t) (h0 t)

end NormedSpace

/-! ### The unit circle of the plane -/

/-- A point of the unit circle with given coordinates. -/
theorem exists_coord {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ z : Circle, (z : ℂ).re = x ∧ (z : ℂ).im = y := by
  have h1 : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, h, Real.sqrt_one]
  exact ⟨⟨⟨x, y⟩, mem_sphere_zero_iff_norm.2 h1⟩, rfl, rfl⟩

/-- The coordinates of a point of the unit circle. -/
theorem coord_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  nlinarith [h]

/-! ### Corners -/

/-- No smooth immersion of the circle into the plane has an image on which both coordinates take
their least value at the same point, a corner: a smooth curve through the corner has zero
velocity there. -/
theorem not_exists_of_re_im_min {C : Set ℂ} {p : ℂ} (hp : p ∈ C)
    (hre : ∀ z ∈ C, p.re ≤ z.re) (him : ∀ z ∈ C, p.im ≤ z.im) :
    ¬ ∃ γ : Circle → ℂ, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ ∧
      (∀ z, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) γ z)) ∧ range γ = C := by
  rintro ⟨γ, hsm, hd, rfl⟩
  obtain ⟨z₀, rfl⟩ := hp
  obtain ⟨t₀, rfl⟩ := Circle.exp_surjective z₀
  have hh : ContDiff ℝ ∞ (γ ∘ Circle.exp) := (hsm.comp contMDiff_circleExp).contDiff
  have hdiff : DifferentiableAt ℝ (γ ∘ Circle.exp) t₀ := hh.differentiable (by simp) t₀
  refine Manifold.mfderiv_comp_circleExp_ne_zero (hsm.mdifferentiableAt (by simp))
    (hd (Circle.exp t₀)) ?_
  rw [mfderiv_eq_fderiv]
  have hd' := hdiff.hasDerivAt
  have hre' : HasDerivAt (fun t => ((γ ∘ Circle.exp) t).re) (deriv (γ ∘ Circle.exp) t₀).re t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hd'
  have him' : HasDerivAt (fun t => ((γ ∘ Circle.exp) t).im) (deriv (γ ∘ Circle.exp) t₀).im t₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hd'
  have h1 : (deriv (γ ∘ Circle.exp) t₀).re = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => hre _ ⟨_, rfl⟩) hre'
  have h2 : (deriv (γ ∘ Circle.exp) t₀).im = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => him _ ⟨_, rfl⟩) him'
  have h3 : deriv (γ ∘ Circle.exp) t₀ = 0 := Complex.ext h1 h2
  rw [hd'.hasFDerivAt.fderiv, h3]
  refine ContinuousLinearMap.ext_ring ?_
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_zero]
  rfl

/-! ### A teardrop -/

/-- The teardrop: the unit circle `x² + y² = 1` pulled to a cusp at the origin by
`(x, y) ↦ (1 - x, (1 - x) (2 + y))`. -/
def teardrop (z : Circle) : ℂ := ⟨1 - (z : ℂ).re, (1 - (z : ℂ).re) * (2 + (z : ℂ).im)⟩

/-- The teardrop map is smooth. -/
theorem contMDiff_teardrop : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ teardrop := by
  have h1 : ContDiff ℝ ∞ fun w : ℂ =>
      ((1 - w.re : ℝ) : ℂ) + (((1 - w.re) * (2 + w.im) : ℝ) : ℂ) * Complex.I := by
    have hre : ContDiff ℝ ∞ fun w : ℂ => w.re := Complex.reCLM.contDiff
    have him : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hre)).add
      ((Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.sub hre).mul (contDiff_const.add him))).mul contDiff_const)
  have h2 : teardrop = (fun w : ℂ =>
      ((1 - w.re : ℝ) : ℂ) + (((1 - w.re) * (2 + w.im) : ℝ) : ℂ) * Complex.I) ∘
        fun z : Circle => (z : ℂ) := by
    funext z
    apply Complex.ext <;> simp [teardrop]
  rw [h2]
  exact h1.contMDiff.comp Manifold.contMDiff_circle_coe

/-- The teardrop map is injective. -/
theorem injective_teardrop : Injective teardrop := by
  intro z w h
  have h1 : 1 - (z : ℂ).re = 1 - (w : ℂ).re := congrArg Complex.re h
  have h2 : (1 - (z : ℂ).re) * (2 + (z : ℂ).im) = (1 - (w : ℂ).re) * (2 + (w : ℂ).im) :=
    congrArg Complex.im h
  have hre : (z : ℂ).re = (w : ℂ).re := by linarith
  apply Circle.ext
  apply Complex.ext hre
  by_cases h0 : 1 - (w : ℂ).re = 0
  · have hz := coord_sq z
    have hw := coord_sq w
    have hz1 : (z : ℂ).re = 1 := by linarith
    have hw1 : (w : ℂ).re = 1 := by linarith
    have hz2 : (z : ℂ).im = 0 := by nlinarith
    have hw2 : (w : ℂ).im = 0 := by nlinarith
    rw [hz2, hw2]
  · rw [h1] at h2
    have := mul_left_cancel₀ h0 h2
    linarith

/-- The image of the teardrop map. -/
theorem range_teardrop : range teardrop =
    {w : ℂ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ w.re = 1 - x ∧ w.im = (1 - x) * (2 + y)} := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(z : ℂ).re, (z : ℂ).im, coord_sq z, rfl, rfl⟩
  · rintro ⟨x, y, h, h1, h2⟩
    obtain ⟨z, rfl, rfl⟩ := exists_coord h
    exact ⟨z, Complex.ext h1.symm h2.symm⟩

/-- The teardrop has a corner at the origin: it is not the image of a smooth immersion of the
circle. -/
theorem not_exists_teardrop : ¬ ∃ γ : Circle → ℂ, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ ∧
    (∀ z, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) γ z)) ∧ range γ =
      {w : ℂ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ w.re = 1 - x ∧ w.im = (1 - x) * (2 + y)} := by
  refine not_exists_of_re_im_min (p := 0) ⟨1, 0, by norm_num, by simp, by simp⟩ ?_ ?_
  · rintro w ⟨x, y, h, h1, -⟩
    rw [h1, Complex.zero_re]
    nlinarith [sq_nonneg y]
  · rintro w ⟨x, y, h, -, h2⟩
    rw [h2, Complex.zero_im]
    have hx : x ≤ 1 := by nlinarith [sq_nonneg y]
    have hy : -1 ≤ y := by nlinarith [sq_nonneg x]
    exact mul_nonneg (by linarith) (by linarith)

/-! ### A figure eight -/

/-- The figure eight `{(y, x y) : x² + y² = 1}` is not a simple closed curve: removing its double
point, the origin, disconnects it. -/
theorem not_isSimpleClosedCurve_figureEight : ¬ IsSimpleClosedCurve
    {w : ℂ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ w.re = y ∧ w.im = x * y} := by
  intro h
  have h0 : (0 : ℂ) ∈ {w : ℂ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ w.re = y ∧ w.im = x * y} :=
    ⟨1, 0, by norm_num, by simp, by simp⟩
  have hconn := (h.isConnected_diff_singleton h0).isPreconnected
  have hu : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hv : IsOpen {w : ℂ | w.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  have hsub : {w : ℂ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ w.re = y ∧ w.im = x * y} \ {0} ⊆
      {w : ℂ | 0 < w.re} ∪ {w : ℂ | w.re < 0} := by
    rintro w ⟨⟨x, y, -, h1, h2⟩, hw0⟩
    rcases lt_trichotomy w.re 0 with hlt | heq | hgt
    · exact Or.inr hlt
    · refine absurd (Complex.ext heq ?_) hw0
      rw [h2, ← h1, heq, mul_zero, Complex.zero_im]
    · exact Or.inl hgt
  obtain ⟨w, -, hw1, hw2⟩ := hconn _ _ hu hv hsub
    ⟨1, ⟨⟨0, 1, by norm_num, by simp, by simp⟩, by simp⟩, by simp⟩
    ⟨-1, ⟨⟨0, -1, by norm_num, by simp, by simp⟩, by simp⟩, by simp⟩
  have hw1' : 0 < w.re := hw1
  have hw2' : w.re < 0 := hw2
  exact lt_asymm hw1' hw2'

theorem re_ofReal_add_ofReal_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by
  simp

theorem im_ofReal_add_ofReal_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by
  simp

/-- The figure eight `{(y, x y) : x² + y² = 1}` is the image of a smooth immersion of the
circle. -/
theorem exists_figureEight :
    ∃ e : Circle → ℂ, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ e ∧
      (∀ z, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) e z)) ∧
      range e = {w : ℂ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ w.re = y ∧ w.im = x * y} := by
  have hf : ContDiff ℝ ∞ fun t : ℝ =>
      ((Real.sin t : ℝ) : ℂ) + ((Real.cos t * Real.sin t : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).add
      ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.mul Real.contDiff_sin)).mul
        contDiff_const)
  have hper : Periodic (fun t : ℝ =>
      ((Real.sin t : ℝ) : ℂ) + ((Real.cos t * Real.sin t : ℝ) : ℂ) * Complex.I)
      (2 * Real.pi) := by
    intro t
    simp only [Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ =>
      ((Real.sin t : ℝ) : ℂ) + ((Real.cos t * Real.sin t : ℝ) : ℂ) * Complex.I)
      (((Real.cos t : ℝ) : ℂ) +
        ((-Real.sin t * Real.sin t + Real.cos t * Real.cos t : ℝ) : ℂ) * Complex.I) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => ((Real.sin t : ℝ) : ℂ)) ((Real.cos t : ℝ) : ℂ) t :=
      (Real.hasDerivAt_sin t).ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ => ((Real.cos t * Real.sin t : ℝ) : ℂ))
        ((-Real.sin t * Real.sin t + Real.cos t * Real.cos t : ℝ) : ℂ) t :=
      ((Real.hasDerivAt_cos t).mul (Real.hasDerivAt_sin t)).ofReal_comp
    exact h1.add (h2.mul_const Complex.I)
  have hne : ∀ t : ℝ, ((Real.cos t : ℝ) : ℂ) +
      ((-Real.sin t * Real.sin t + Real.cos t * Real.cos t : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro t h
    have h1 : Real.cos t = 0 := by
      have := congrArg Complex.re h
      rwa [re_ofReal_add_ofReal_mul_I] at this
    have h2 : -Real.sin t * Real.sin t + Real.cos t * Real.cos t = 0 := by
      have := congrArg Complex.im h
      rwa [im_ofReal_add_ofReal_mul_I] at this
    have h3 := Real.sin_sq_add_cos_sq t
    rw [h1] at h2 h3
    nlinarith
  obtain ⟨e, he, hd', hr, -⟩ := exists_of_hasDerivAt hf hper hd hne
  refine ⟨e, he, hd', ?_⟩
  rw [hr]
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Real.cos t, Real.sin t, by rw [add_comm]; exact Real.sin_sq_add_cos_sq t,
      re_ofReal_add_ofReal_mul_I _ _, im_ofReal_add_ofReal_mul_I _ _⟩
  · rintro ⟨x, y, h, h1, h2⟩
    obtain ⟨z, rfl, rfl⟩ := exists_coord h
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have hre : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have him : ((Circle.exp t : Circle) : ℂ).im = Real.sin t := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    refine ⟨t, Complex.ext ?_ ?_⟩
    · rw [h1, re_ofReal_add_ofReal_mul_I, him]
    · rw [h2, im_ofReal_add_ofReal_mul_I, hre, him]

end Surface.CircleImmersion
