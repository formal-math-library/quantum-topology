/-
Components of links of the torus lift to the plane with a primitive period.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Surface.SimpleLoopTorus
import Canon.Lemmas.Torus.Covering
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Lifting the components of a link of the torus

A component of a link of the torus `Circle × Circle` is a smooth simple closed curve.  Through
the covering `(x, y) ↦ (exp (2πi x), exp (2πi y))` of the torus by the plane it lifts to a
smooth curve `c : ℝ → ℝ × ℝ` with `c (s + 1) = c s + (p, q)` for a pair of integers `(p, q)`,
the class of the curve, which is zero or primitive.

## Main results

* `Manifold.contMDiff_of_circleExp_comp`: a continuous real function whose exponential is a
  smooth map to the circle is smooth.
* `Knot.Link.exists_torus_lift`: the lift of a component of a link of the torus: it is smooth
  with nowhere vanishing velocity, injective modulo the lattice `ℤ²` on a period, and its
  period vector is zero or primitive
  (by `Surface.SimpleLoop.isCoprime_loopClass_of_injective`).
-/

open scoped Manifold ContDiff Topology
open Real

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- A continuous lift through `Circle.exp` of a `C^n` map to the circle is `C^n`: near each
point it is a branch of the argument of the map, up to a constant. -/
theorem contMDiff_of_circleExp_comp {n : ℕ∞ω} {F : N → ℝ} (hF : Continuous F)
    (h : ContMDiff J (𝓡 1) n fun x => Circle.exp (F x)) : ContMDiff J 𝓘(ℝ, ℝ) n F := by
  intro x₀
  set z₀ : Circle := Circle.exp (F x₀) with hz₀
  have hG : ContMDiffAt J 𝓘(ℝ, ℝ) n (fun x => circleSection z₀ (Circle.exp (F x))) x₀ :=
    (contMDiffAt_circleSection z₀).comp x₀ (h x₀)
  set c : ℝ := circleSection z₀ z₀ - F x₀ with hc
  have hG' : ContMDiffAt J 𝓘(ℝ, ℝ) n (fun x => circleSection z₀ (Circle.exp (F x)) - c) x₀ :=
    hG.sub contMDiffAt_const
  refine hG'.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun x => circleSection z₀ (Circle.exp (F x)) - c - F x) x₀ :=
    hG'.continuousAt.sub hF.continuousAt
  have h0 : circleSection z₀ (Circle.exp (F x₀)) - c - F x₀ = 0 := by
    rw [hc, ← hz₀]
    ring
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hev : ∀ᶠ x in 𝓝 x₀, |circleSection z₀ (Circle.exp (F x)) - c - F x| < 2 * π := by
    have := hcont.tendsto.abs
    rw [h0, abs_zero] at this
    exact this.eventually (gt_mem_nhds hpi)
  have hexpc : Circle.exp c = 1 := by
    rw [hc, Circle.exp_sub, circleExp_circleSection, ← hz₀, div_self']
  filter_upwards [hev] with x hx
  have hexp : Circle.exp (circleSection z₀ (Circle.exp (F x)) - c) = Circle.exp (F x) := by
    rw [Circle.exp_sub, circleExp_circleSection, hexpc, div_one]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
  have hm0 : m = 0 := by
    have h1 : |(m : ℝ) * (2 * π)| < 2 * π := by
      have : circleSection z₀ (Circle.exp (F x)) - c - F x = m * (2 * π) := by linarith
      rwa [this] at hx
    rw [abs_mul, abs_of_pos hpi] at h1
    have h2 : |(m : ℝ)| < 1 := by
      by_contra hge
      push Not at hge
      nlinarith
    have h3 : |m| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.1 h3
  rw [hm0] at hm
  simp at hm
  linarith

/-- The differential of `t ↦ exp (i F t)` vanishes where the derivative of `F` does. -/
theorem mfderiv_circleExp_comp_eq_zero {F : ℝ → ℝ} {t : ℝ} (hF : DifferentiableAt ℝ F t)
    (h : deriv F t = 0) : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t => Circle.exp (F t)) t = 0 := by
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t => Circle.exp (F t)) t =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (F t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F t) :=
    mfderiv_comp t (SmoothCover.mdifferentiableAt_circleExp _) hF.mdifferentiableAt
  rw [h1, mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h,
    ContinuousLinearMap.toSpanSingleton_zero]
  exact ContinuousLinearMap.comp_zero _

end Manifold

namespace Knot.Link

variable {n : ℕ}

/-- **Components of a link of the torus lift to the plane.** Let `K` be a link of the torus
`Circle × Circle`. Its `i`-th component, parametrized by the circle of length `1`, lifts
through the covering `(x, y) ↦ (exp (2πi x), exp (2πi y))` to a smooth curve `c` of the plane
with `c (s + 1) = c s + (p, q)` for integers `p` and `q`; the velocity of `c` vanishes
nowhere; two parameters whose images differ by a vector of the lattice `ℤ²` differ by an
integer; and the pair `(p, q)` is zero or primitive. -/
theorem exists_torus_lift (K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) n) (i : Fin n) :
    ∃ (c : ℝ → ℝ × ℝ) (p q : ℤ), ContDiff ℝ ∞ c ∧
      (∀ s, (Circle.exp (2 * π * (c s).1), Circle.exp (2 * π * (c s).2)) = K i (2 * π * s)) ∧
      (∀ s, c (s + 1) = c s + ((p : ℝ), (q : ℝ))) ∧
      (∀ s, deriv c s ≠ 0) ∧
      (∀ s s' (a b : ℤ), c s' = c s + ((a : ℝ), (b : ℝ)) → ∃ k : ℤ, s' = s + k) ∧
      ((p = 0 ∧ q = 0) ∨ IsCoprime p q) := by
  have hpi : (2 * π) ≠ 0 := by positivity
  -- the component as an injective loop on the torus
  have hsm : ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ (Manifold.circleDescent (K i)) :=
    Manifold.contMDiff_circleDescent (K.contMDiff i) (K.periodic i)
  let Γ : C(Circle, Circle × Circle) := ⟨Manifold.circleDescent (K i), hsm.continuous⟩
  have hΓ : ∀ t, Γ (Circle.exp t) = K i t := Manifold.circleDescent_exp (K.periodic i)
  have hΓinj : Function.Injective Γ :=
    Manifold.injective_circleDescent fun _ _ h => (K.injective h).2
  -- continuous lifts of its two coordinates
  obtain ⟨F₁, hF₁⟩ := Circle.exists_lift (ContinuousMap.fst.comp Γ)
  obtain ⟨F₂, hF₂⟩ := Circle.exists_lift (ContinuousMap.snd.comp Γ)
  have hF₁' : ∀ t, Circle.exp (F₁ t) = (K i t).1 := fun t => by
    rw [hF₁, ← hΓ t]
    rfl
  have hF₂' : ∀ t, Circle.exp (F₂ t) = (K i t).2 := fun t => by
    rw [hF₂, ← hΓ t]
    rfl
  have hK : K i = fun t => (Circle.exp (F₁ t), Circle.exp (F₂ t)) := by
    funext t
    rw [hF₁', hF₂']
  -- the lifts are smooth
  have hF₁sm : ContDiff ℝ ∞ F₁ := by
    refine contMDiff_iff_contDiff.1 (Manifold.contMDiff_of_circleExp_comp F₁.continuous ?_)
    exact ((K.contMDiff i).fst).congr fun t => hF₁' t
  have hF₂sm : ContDiff ℝ ∞ F₂ := by
    refine contMDiff_iff_contDiff.1 (Manifold.contMDiff_of_circleExp_comp F₂.continuous ?_)
    exact ((K.contMDiff i).snd).congr fun t => hF₂' t
  -- their derivatives do not vanish together
  have hder : ∀ t, ¬ (deriv F₁ t = 0 ∧ deriv F₂ t = 0) := by
    rintro t ⟨h1, h2⟩
    have hd1 : DifferentiableAt ℝ F₁ t := hF₁sm.differentiable (by simp) t
    have hd2 : DifferentiableAt ℝ F₂ t := hF₂sm.differentiable (by simp) t
    have e1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun t => Circle.exp (F₁ t)) t :=
      (SmoothCover.mdifferentiableAt_circleExp _).comp t hd1.mdifferentiableAt
    have e2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun t => Circle.exp (F₂ t)) t :=
      (SmoothCover.mdifferentiableAt_circleExp _).comp t hd2.mdifferentiableAt
    apply K.mfderiv_ne_zero i t
    rw [hK, mfderiv_prodMk e1 e2, Manifold.mfderiv_circleExp_comp_eq_zero hd1 h1,
      Manifold.mfderiv_circleExp_comp_eq_zero hd2 h2]
    exact ContinuousLinearMap.ext fun _ => rfl
  -- the translation numbers of the lifts are the degrees of the coordinates
  have hper₁ : ∀ t, F₁ (t + 2 * π) = F₁ t + Circle.degree (ContinuousMap.fst.comp Γ) * (2 * π) :=
    Circle.lift_add_two_pi F₁.continuous hF₁
  have hper₂ : ∀ t, F₂ (t + 2 * π) = F₂ t + Circle.degree (ContinuousMap.snd.comp Γ) * (2 * π) :=
    Circle.lift_add_two_pi F₂.continuous hF₂
  refine ⟨fun s => ((2 * π)⁻¹ * F₁ (2 * π * s), (2 * π)⁻¹ * F₂ (2 * π * s)),
    Circle.degree (ContinuousMap.fst.comp Γ), Circle.degree (ContinuousMap.snd.comp Γ),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.mul (hF₁sm.comp (contDiff_const.mul contDiff_id))).prodMk
      (contDiff_const.mul (hF₂sm.comp (contDiff_const.mul contDiff_id)))
  · intro s
    simp only
    rw [mul_inv_cancel_left₀ hpi, mul_inv_cancel_left₀ hpi, hF₁', hF₂']
  · intro s
    simp only [Prod.mk_add_mk, Prod.mk.injEq]
    rw [mul_add, mul_one, hper₁, hper₂]
    constructor <;> field_simp
  · intro s
    have key : ∀ F : ℝ → ℝ, Differentiable ℝ F →
        HasDerivAt (fun s => (2 * π)⁻¹ * F (2 * π * s)) (deriv F (2 * π * s)) s := by
      intro F hF
      have hin : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * π)
      have h := ((hF (2 * π * s)).hasDerivAt.comp s hin).const_mul (2 * π)⁻¹
      have e : (2 * π)⁻¹ * (deriv F (2 * π * s) * (2 * π)) = deriv F (2 * π * s) := by
        field_simp
      rw [e] at h
      exact h
    rw [(HasDerivAt.prodMk (key F₁ (hF₁sm.differentiable (by simp)))
      (key F₂ (hF₂sm.differentiable (by simp)))).deriv]
    intro h0
    exact hder (2 * π * s) (Prod.mk_eq_zero.1 h0)
  · intro s s' a b h
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : F₁ (2 * π * s') = F₁ (2 * π * s) + a * (2 * π) := by
      field_simp at h1
      linarith
    have e2 : F₂ (2 * π * s') = F₂ (2 * π * s) + b * (2 * π) := by
      field_simp at h2
      linarith
    have hKK : K i (2 * π * s') = K i (2 * π * s) := by
      rw [hK]
      simp only
      rw [e1, e2, Circle.exp_add, Circle.exp_add, Circle.exp_int_mul_two_pi,
        Circle.exp_int_mul_two_pi, mul_one, mul_one]
    obtain ⟨k, hk⟩ := (K.injective hKK).2
    refine ⟨k, ?_⟩
    have h3 : 2 * π * (s' - (s + k)) = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left hpi
    linarith
  · by_cases h0 : Torus.loopClass Γ = 0
    · exact Or.inl ⟨congrFun h0 0, congrFun h0 1⟩
    · exact Or.inr (Surface.SimpleLoop.isCoprime_loopClass_of_injective Γ hΓinj h0)

end Knot.Link
