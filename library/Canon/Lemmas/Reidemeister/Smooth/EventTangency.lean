/-
Local analysis of a nondegenerate tangency of two moving plane curves.
-/
import Canon.Lemmas.Reidemeister.Smooth.EventCross
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Tangencies of moving plane curves

At a nondegenerate tangency of two moving plane curves, the curves are disjoint near the point of
tangency for the times on one side of the time of tangency, and meet in exactly two points, both
transversal and with opposite orientations, for the times on the other side.

The common points of the two curves near the tangency form a curve in the space of the time and
the two parameters, which the inverse function theorem parametrises by the area `d` spanned by the
two velocities.  Along this curve the time has a nondegenerate extremum at `d = 0`.

## Main results

* `Reidemeister.Smooth.exists_tangency_graph`: the curve of common points.
* `Reidemeister.Smooth.exists_tangency`: the local description of the common points.
-/

open Set Filter Topology Module
open scoped ContDiff

namespace Reidemeister.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →L[ℝ] E →L[ℝ] ℝ}
  {γ₁ γ₂ : ℝ → ℝ → E}

/-- The area spanned by the velocities of two moving curves is a smooth function of the time and
the two parameters. -/
theorem contDiff_area_deriv (hγ₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (hγ₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => A (deriv (γ₁ x.1) x.2.1) (deriv (γ₂ x.1) x.2.2) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => deriv (γ₁ x.1) x.2.1 :=
    (contDiff_deriv_moving hγ₁).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => deriv (γ₂ x.1) x.2.2 :=
    (contDiff_deriv_moving hγ₂).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  exact (A.contDiff.comp h1).clm_apply h2

/-- The tangency map of two moving curves is smooth. -/
theorem contDiff_tangencyMap (hγ₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (hγ₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2) :
    ContDiff ℝ ∞ (tangencyMap A γ₁ γ₂) :=
  (contDiff_diffMap hγ₁ hγ₂).prodMk (contDiff_area_deriv hγ₁ hγ₂)

/-- The first component of the derivative of the tangency map is the derivative of the difference
map. -/
theorem fderiv_tangencyMap_fst (hγ₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (hγ₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2) (x y : ℝ × ℝ × ℝ) :
    (fderiv ℝ (tangencyMap A γ₁ γ₂) x y).1 = fderiv ℝ (diffMap γ₁ γ₂) x y := by
  have h1 : HasFDerivAt (diffMap γ₁ γ₂) (fderiv ℝ (diffMap γ₁ γ₂) x) x :=
    (((contDiff_diffMap hγ₁ hγ₂).differentiable (by simp)) x).hasFDerivAt
  have h2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => A (deriv (γ₁ x.1) x.2.1) (deriv (γ₂ x.1) x.2.2))
      (fderiv ℝ (fun x : ℝ × ℝ × ℝ => A (deriv (γ₁ x.1) x.2.1) (deriv (γ₂ x.1) x.2.2)) x) x :=
    (((contDiff_area_deriv hγ₁ hγ₂).differentiable (by simp)) x).hasFDerivAt
  have h3 : HasFDerivAt (tangencyMap A γ₁ γ₂) ((fderiv ℝ (diffMap γ₁ γ₂) x).prod
      (fderiv ℝ (fun x : ℝ × ℝ × ℝ => A (deriv (γ₁ x.1) x.2.1) (deriv (γ₂ x.1) x.2.2)) x)) x :=
    h1.prodMk h2
  rw [h3.fderiv]
  rfl

/-- A vector relation between the relative velocity and the velocities of two curves, paired with
the first velocity. -/
theorem area_of_smul_add_eq_zero (hA : IsAreaForm A) {w v₁ v₂ : E} {σ τ τ' : ℝ}
    (h : σ • w + τ • v₁ - τ' • v₂ = 0) : σ * A w v₁ = -(τ' * A v₁ v₂) := by
  have h1 : A (σ • w + τ • v₁ - τ' • v₂) v₁ = 0 := by rw [h]; simp
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, hA.self,
    smul_eq_mul, mul_zero, add_zero] at h1
  rw [hA.swap v₂ v₁] at h1
  linarith

/-- The curve of common points near a nondegenerate tangency of two moving plane curves.  Let
`γ₁ s₀` and `γ₂ s₀` be tangent at the parameters `t₁`, `t₂`, the velocity of the first being
nonzero, and let the derivative of the tangency map be injective there.  Then there are a curve `ψ` in the space of the
time and the two parameters, a constant `κ ≠ 0` and a radius `r > 0` such that for `|d| < r` the
point `ψ d` is a common point of the two curves at which the velocities span the area `d`, the
function `d ↦ κ * (time of ψ d - s₀)` is strictly increasing on `[0, r)` and strictly decreasing
on `(-r, 0]`, and every common point close enough to the tangency is a point `ψ d`. -/
theorem exists_tangency_graph (hA : IsAreaForm A)
    (hγ₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (hγ₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2) {s₀ t₁ t₂ : ℝ}
    (h0 : γ₁ s₀ t₁ = γ₂ s₀ t₂) (hv₁ : deriv (γ₁ s₀) t₁ ≠ 0)
    (htan : A (deriv (γ₁ s₀) t₁) (deriv (γ₂ s₀) t₂) = 0)
    (hnd : Function.Injective (fderiv ℝ (tangencyMap A γ₁ γ₂) (s₀, t₁, t₂))) :
    ∃ ψ : ℝ → ℝ × ℝ × ℝ, ∃ κ : ℝ, κ ≠ 0 ∧ ∃ r > 0, ψ 0 = (s₀, t₁, t₂) ∧
      ContinuousOn ψ (Ioo (-r) r) ∧
      (∀ d ∈ Ioo (-r) r, γ₁ (ψ d).1 (ψ d).2.1 = γ₂ (ψ d).1 (ψ d).2.2 ∧
        A (deriv (γ₁ (ψ d).1) (ψ d).2.1) (deriv (γ₂ (ψ d).1) (ψ d).2.2) = d) ∧
      StrictMonoOn (fun d => κ * ((ψ d).1 - s₀)) (Ico 0 r) ∧
      StrictAntiOn (fun d => κ * ((ψ d).1 - s₀)) (Ioc (-r) 0) ∧
      ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ y : ℝ × ℝ × ℝ, dist y (s₀, t₁, t₂) < δ →
        γ₁ y.1 y.2.1 = γ₂ y.1 y.2.2 → ∃ d ∈ Ioo (-r) r, y = ψ d := by
  have := hA.finiteDimensional
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set x₀ : ℝ × ℝ × ℝ := (s₀, t₁, t₂) with hx₀
  set Φ := tangencyMap A γ₁ γ₂ with hΦ
  have hΦc : ContDiff ℝ ∞ Φ := contDiff_tangencyMap hγ₁ hγ₂
  have hΦ0 : Φ x₀ = 0 := by
    rw [hΦ, tangencyMap, Prod.mk_eq_zero]
    exact ⟨sub_eq_zero.2 h0, htan⟩
  -- the implicit equation `Φ y = (0, d)`
  let f : ℝ × (ℝ × ℝ × ℝ) → E × ℝ := fun z => Φ z.2 - ((0 : E), z.1)
  have hfc : ContDiff ℝ ∞ f :=
    (hΦc.comp contDiff_snd).sub (contDiff_const.prodMk contDiff_fst)
  have hfu : f (0, x₀) = 0 := by
    change Φ x₀ - ((0 : E), (0 : ℝ)) = 0
    rw [hΦ0]
    simp
  have hfd : ∀ (σ : ℝ) (y : ℝ × ℝ × ℝ), fderiv ℝ f (0, x₀) (σ, y) =
      fderiv ℝ Φ x₀ y - ((0 : E), σ) := by
    intro σ y
    have h1 : HasFDerivAt (fun z : ℝ × (ℝ × ℝ × ℝ) => Φ z.2)
        ((fderiv ℝ Φ x₀).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) (0, x₀) :=
      HasFDerivAt.comp (0, x₀) (f := Prod.snd) (g := Φ)
        ((hΦc.differentiable (by simp)) x₀).hasFDerivAt hasFDerivAt_snd
    have h2 : HasFDerivAt (fun z : ℝ × (ℝ × ℝ × ℝ) => ((0 : E), z.1))
        ((ContinuousLinearMap.inr ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)))
        (0, x₀) :=
      ((ContinuousLinearMap.inr ℝ E ℝ).comp
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ))).hasFDerivAt
    have h3 : HasFDerivAt f ((fderiv ℝ Φ x₀).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)) -
        (ContinuousLinearMap.inr ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)))
        (0, x₀) := h1.sub h2
    rw [h3.fderiv]
    rfl
  have hinr : ∀ y : ℝ × ℝ × ℝ, (fderiv ℝ f (0, x₀) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ)) y = fderiv ℝ Φ x₀ y := by
    intro y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hfd]
    simp
  have hinj : Function.Injective (fderiv ℝ f (0, x₀) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ)) := by
    intro y y' h
    rw [hinr, hinr] at h
    exact hnd h
  have hinv := isInvertible_of_injective _ hinj (by
    rw [hA.finrank_prod_real, Module.finrank_prod, Module.finrank_prod, Module.finrank_self])
  obtain ⟨ψ, hψ0, hψc, ⟨ψ', hψ', hlin⟩, hloc⟩ :=
    exists_implicit (hfc.contDiffAt (x := (0, x₀))) (by simp) hinv
  have hψ0' : ψ 0 = x₀ := hψ0
  -- the data at the tangency
  set v₁ := deriv (γ₁ s₀) t₁ with hv₁def
  set v₂ := deriv (γ₂ s₀) t₂ with hv₂def
  set w₀ := timeDeriv γ₁ s₀ t₁ - timeDeriv γ₂ s₀ t₂ with hw₀
  obtain ⟨c, hc⟩ := hA.exists_eq_smul hv₁ htan
  have hfst : ∀ σ τ τ' : ℝ, (fderiv ℝ Φ x₀ (σ, τ, τ')).1 = σ • w₀ + τ • v₁ - τ' • v₂ := by
    intro σ τ τ'
    rw [hΦ, fderiv_tangencyMap_fst hγ₁ hγ₂, hx₀, fderiv_diffMap_apply hγ₁ hγ₂]
  -- the relative velocity is transverse to the common tangent
  have hg₀ : A w₀ v₁ ≠ 0 := by
    intro hzero
    have hzero' : A v₁ w₀ = 0 := by rw [hA.swap, hzero, neg_zero]
    obtain ⟨μ, hμ⟩ := hA.exists_eq_smul hv₁ hzero'
    have he₁ : (fderiv ℝ Φ x₀ (1, -μ, 0)).1 = 0 := by
      rw [hfst, hμ]
      module
    have he₂ : (fderiv ℝ Φ x₀ (0, c, 1)).1 = 0 := by
      rw [hfst, hc]
      module
    set α := (fderiv ℝ Φ x₀ (1, -μ, 0)).2
    set β := (fderiv ℝ Φ x₀ (0, c, 1)).2
    have hz : fderiv ℝ Φ x₀ (β • ((1 : ℝ), -μ, (0 : ℝ)) - α • ((0 : ℝ), c, (1 : ℝ))) = 0 := by
      rw [map_sub, map_smul, map_smul]
      ext
      · simp [he₁, he₂]
      · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
        ring
    have hz0 := hnd (hz.trans (map_zero _).symm)
    have hβ : β = 0 := by simpa using congrArg Prod.fst hz0
    have hα : α = 0 := by simpa using congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hz0
    have he : fderiv ℝ Φ x₀ (1, -μ, 0) = 0 := Prod.ext he₁ hα
    have h1 := hnd (he.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst h1)
  -- the derivative of the curve at `0`
  have hψ'1 : fderiv ℝ Φ x₀ (ψ' 1) = ((0 : E), (1 : ℝ)) := by
    have h1 := hlin 1
    rw [hfd] at h1
    exact sub_eq_zero.1 h1
  have hτ₀ : (ψ' 1).2.2 ≠ 0 := by
    intro hzero
    have h1 : (fderiv ℝ Φ x₀ (ψ' 1)).1 = 0 := by rw [hψ'1]
    have h2 : ψ' 1 = ((ψ' 1).1, (ψ' 1).2.1, (ψ' 1).2.2) := rfl
    rw [h2, hfst, hzero, zero_smul, sub_zero] at h1
    have h3 := area_of_smul_add_eq_zero hA (w := w₀) (v₁ := v₁) (v₂ := v₂) (σ := (ψ' 1).1)
      (τ := (ψ' 1).2.1) (τ' := 0) (by rw [zero_smul, sub_zero]; exact h1)
    rw [zero_mul, neg_zero] at h3
    have hσ : (ψ' 1).1 = 0 := (mul_eq_zero.1 h3).resolve_right hg₀
    rw [hσ, zero_smul, zero_add] at h1
    have hτ : (ψ' 1).2.1 = 0 := (smul_eq_zero.1 h1).resolve_right hv₁
    have h4 : ψ' 1 = 0 := by
      rw [h2, hσ, hτ, hzero]
      rfl
    rw [h4, map_zero] at hψ'1
    exact zero_ne_one (congrArg Prod.snd hψ'1)
  set κ : ℝ := -((ψ' 1).2.2 * A w₀ v₁) with hκ
  have hκ0 : κ ≠ 0 := neg_ne_zero.2 (mul_ne_zero hτ₀ hg₀)
  -- the curve is continuously differentiable near `0`
  obtain ⟨U, hU, hψU⟩ := (hψc.of_le (show ((1 : ℕ∞) : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)).contDiffOn le_rfl (by simp)
  obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.mem_nhds_iff.1 hU
  have hψB : ContDiffOn ℝ 1 ψ (Metric.ball (0 : ℝ) ρ₀) := hψU.mono hball₀
  have hdiff : ∀ d ∈ Metric.ball (0 : ℝ) ρ₀, HasDerivAt ψ (deriv ψ d) d := fun d hd =>
    ((hψB.differentiableOn one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hd)).hasDerivAt
  have hdcont : ContinuousOn (deriv ψ) (Metric.ball (0 : ℝ) ρ₀) :=
    hψB.continuousOn_deriv_of_isOpen Metric.isOpen_ball le_rfl
  have hψcont : ContinuousOn ψ (Metric.ball (0 : ℝ) ρ₀) := hψB.continuousOn
  have h0mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ρ₀ := Metric.mem_ball_self hρ₀
  have hderiv0 : deriv ψ 0 = ψ' 1 := hψ'.hasFDerivAt.hasDerivAt.deriv
  -- local uniqueness of the solutions of `Φ y = (0, d)`
  obtain ⟨δ₁, hδ₁, -, ε₁, hε₁, hall⟩ := hloc 1 one_pos
  -- the functions along the curve
  let W : ℝ × ℝ × ℝ → E := fun y => timeDeriv γ₁ y.1 y.2.1 - timeDeriv γ₂ y.1 y.2.2
  let V₁ : ℝ × ℝ × ℝ → E := fun y => deriv (γ₁ y.1) y.2.1
  have hW : Continuous W :=
    (((contDiff_timeDeriv hγ₁).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).sub
      ((contDiff_timeDeriv hγ₂).comp
        (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))).continuous
  have hV₁ : Continuous V₁ :=
    ((contDiff_deriv_moving hγ₁).comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).continuous
  let g : ℝ × ℝ × ℝ → ℝ := fun y => A (W y) (V₁ y)
  have hg : Continuous g := (A.continuous.comp hW).clm_apply hV₁
  -- near `0` the product of the derivative of the last parameter and `g` keeps its sign
  have hPcont : ContinuousAt (fun d => κ * -((deriv ψ d).2.2 * g (ψ d))) 0 := by
    have h1 : ContinuousAt (deriv ψ) 0 := hdcont.continuousAt (Metric.isOpen_ball.mem_nhds h0mem)
    have h2 : ContinuousAt ψ 0 := hψcont.continuousAt (Metric.isOpen_ball.mem_nhds h0mem)
    have h3 : ContinuousAt (fun d => (deriv ψ d).2.2) 0 :=
      (continuous_snd.comp continuous_snd).continuousAt.comp h1
    have h4 : ContinuousAt (fun d => g (ψ d)) 0 := hg.continuousAt.comp h2
    exact continuousAt_const.mul (h3.mul h4).neg
  have hP0 : 0 < κ * -((deriv ψ 0).2.2 * g (ψ 0)) := by
    have h1 : g (ψ 0) = A w₀ v₁ := by rw [hψ0']
    rw [hderiv0, h1, ← hκ]
    exact mul_self_pos.2 hκ0
  have hgcont : ContinuousAt (fun d => g (ψ d)) 0 :=
    hg.continuousAt.comp (hψcont.continuousAt (Metric.isOpen_ball.mem_nhds h0mem))
  have hg0' : g (ψ 0) ≠ 0 := by
    have h1 : g (ψ 0) = A w₀ v₁ := by rw [hψ0']
    rw [h1]
    exact hg₀
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.eventually_nhds_iff.1
    ((hPcont.eventually (lt_mem_nhds hP0)).and (hgcont.eventually_ne hg0'))
  -- the radius
  set r := min (min ρ₀ ρ₁) ε₁ with hr
  have hr0 : 0 < r := lt_min (lt_min hρ₀ hρ₁) hε₁
  have hrρ₀ : ∀ d ∈ Ioo (-r) r, d ∈ Metric.ball (0 : ℝ) ρ₀ := by
    intro d hd
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have : r ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hrρ₁ : ∀ d ∈ Ioo (-r) r, dist d 0 < ρ₁ := by
    intro d hd
    rw [Real.dist_eq, sub_zero, abs_lt]
    have : r ≤ ρ₁ := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hrε₁ : ∀ d ∈ Ioo (-r) r, dist d 0 < ε₁ := by
    intro d hd
    rw [Real.dist_eq, sub_zero, abs_lt]
    have : r ≤ ε₁ := min_le_right _ _
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  -- the points of the curve are common points with area `d`
  have hcurve : ∀ d ∈ Ioo (-r) r, Φ (ψ d) = ((0 : E), d) := by
    intro d hd
    have h1 := (hall d (hrε₁ d hd)).2.1
    rw [hfu] at h1
    exact sub_eq_zero.1 h1
  have hcommon : ∀ d ∈ Ioo (-r) r, γ₁ (ψ d).1 (ψ d).2.1 = γ₂ (ψ d).1 (ψ d).2.2 ∧
      A (deriv (γ₁ (ψ d).1) (ψ d).2.1) (deriv (γ₂ (ψ d).1) (ψ d).2.2) = d := by
    intro d hd
    have h1 := hcurve d hd
    exact ⟨sub_eq_zero.1 (congrArg Prod.fst h1), congrArg Prod.snd h1⟩
  -- the derivative of the time along the curve
  have hsign : ∀ d ∈ Ioo (-r) r, d ≠ 0 → 0 < κ * (deriv ψ d).1 * d := by
    intro d hd hd0
    have hdψ := hdiff d (hrρ₀ d hd)
    -- the difference map vanishes along the curve
    have h1 : HasDerivAt (fun d => diffMap γ₁ γ₂ (ψ d))
        (fderiv ℝ (diffMap γ₁ γ₂) (ψ d) (deriv ψ d)) d :=
      ((((contDiff_diffMap hγ₁ hγ₂).differentiable (by simp)) (ψ d)).hasFDerivAt).comp_hasDerivAt
        d hdψ
    have h2 : (fun d => diffMap γ₁ γ₂ (ψ d)) =ᶠ[𝓝 d] fun _ => (0 : E) := by
      filter_upwards [isOpen_Ioo.mem_nhds hd] with d' hd'
      exact sub_eq_zero.2 (hcommon d' hd').1
    have h3 : fderiv ℝ (diffMap γ₁ γ₂) (ψ d) (deriv ψ d) = 0 :=
      h1.unique ((hasDerivAt_const d (0 : E)).congr_of_eventuallyEq h2)
    have h4 : deriv ψ d = ((deriv ψ d).1, (deriv ψ d).2.1, (deriv ψ d).2.2) := rfl
    have h5 : ψ d = ((ψ d).1, (ψ d).2.1, (ψ d).2.2) := rfl
    rw [h4, h5, fderiv_diffMap_apply hγ₁ hγ₂] at h3
    have h6 := area_of_smul_add_eq_zero hA h3
    rw [(hcommon d hd).2] at h6
    have h7 : (deriv ψ d).1 * g (ψ d) = -((deriv ψ d).2.2 * d) := h6
    obtain ⟨h8, h9⟩ := hball₁ (hrρ₁ d hd)
    have h10 : κ * (deriv ψ d).1 * d * g (ψ d) ^ 2 =
        κ * -((deriv ψ d).2.2 * g (ψ d)) * d ^ 2 := by
      have : κ * (deriv ψ d).1 * d * g (ψ d) ^ 2 =
          κ * ((deriv ψ d).1 * g (ψ d)) * d * g (ψ d) := by ring
      rw [this, h7]
      ring
    have h11 : 0 < κ * (deriv ψ d).1 * d * g (ψ d) ^ 2 := by
      rw [h10]
      exact mul_pos h8 (by positivity)
    have h12 : 0 < g (ψ d) ^ 2 := by positivity
    exact (mul_pos_iff_of_pos_right h12).1 h11
  -- monotonicity of the time along the curve
  set h : ℝ → ℝ := fun d => κ * ((ψ d).1 - s₀) with hh
  have hhderiv : ∀ d ∈ Ioo (-r) r, HasDerivAt h (κ * (deriv ψ d).1) d := by
    intro d hd
    have h1 : HasDerivAt (fun d => (ψ d).1) (deriv ψ d).1 d :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt d (hdiff d (hrρ₀ d hd))
    exact (h1.sub_const s₀).const_mul κ
  have hhcont : ContinuousOn h (Ioo (-r) r) := fun d hd =>
    (hhderiv d hd).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn h (Ico 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 r)
      (hhcont.mono fun d hd => ⟨by linarith [hd.1, hr0], hd.2⟩)
    intro d hd
    rw [interior_Ico] at hd
    have hd' : d ∈ Ioo (-r) r := ⟨by linarith [hd.1], hd.2⟩
    rw [(hhderiv d hd').deriv]
    exact (mul_pos_iff_of_pos_right hd.1).1 (hsign d hd' hd.1.ne')
  have hanti : StrictAntiOn h (Ioc (-r) 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc (-r) 0)
      (hhcont.mono fun d hd => ⟨hd.1, by linarith [hd.2, hr0]⟩)
    intro d hd
    rw [interior_Ioc] at hd
    have hd' : d ∈ Ioo (-r) r := ⟨hd.1, by linarith [hd.2]⟩
    rw [(hhderiv d hd').deriv]
    have h1 := hsign d hd' hd.2.ne
    by_contra hcon
    rw [not_lt] at hcon
    have h2 : κ * (deriv ψ d).1 * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcon hd.2.le
    linarith
  refine ⟨ψ, κ, hκ0, r, hr0, hψ0', hψcont.mono fun d hd => hrρ₀ d hd, hcommon, hmono, hanti,
    fun δ₀ hδ₀ => ?_⟩
  have hac : ContinuousAt
      (fun y : ℝ × ℝ × ℝ => A (deriv (γ₁ y.1) y.2.1) (deriv (γ₂ y.1) y.2.2)) x₀ :=
    (contDiff_area_deriv hγ₁ hγ₂).continuous.continuousAt
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.1 hac r hr0
  refine ⟨min (min δ₀ δ₁) δ₂, lt_min (lt_min hδ₀ hδ₁) hδ₂,
    (min_le_left _ _).trans (min_le_left _ _), fun y hy hyc => ?_⟩
  have hy1 : dist y x₀ < δ₁ := lt_of_lt_of_le hy ((min_le_left _ _).trans (min_le_right _ _))
  have hy2 : dist y x₀ < δ₂ := lt_of_lt_of_le hy (min_le_right _ _)
  have hd := hball₂ hy2
  have ha0 : A (deriv (γ₁ x₀.1) x₀.2.1) (deriv (γ₂ x₀.1) x₀.2.2) = 0 := htan
  rw [ha0, Real.dist_eq, sub_zero, abs_lt] at hd
  have hdmem : A (deriv (γ₁ y.1) y.2.1) (deriv (γ₂ y.1) y.2.2) ∈ Ioo (-r) r := hd
  refine ⟨_, hdmem, ?_⟩
  refine (hall _ (hrε₁ _ hdmem)).2.2 y hy1 ?_
  rw [hfu]
  exact sub_eq_zero.2 (Prod.ext (sub_eq_zero.2 hyc) rfl)

/-- A nondegenerate tangency of two moving plane curves.  Let `γ₁ s₀` and `γ₂ s₀` be tangent at
the parameters `t₁`, `t₂`, the velocity of the first being nonzero, and let the derivative of the
tangency map be injective there.  Then there is a constant `κ ≠ 0` such that, for arbitrarily
small `δ` and all times `s` close enough to `s₀`, the common points of `γ₁ s` and `γ₂ s` with
parameters within `δ` of `(t₁, t₂)` are: the tangency alone for `s = s₀`; none when
`κ * (s - s₀) < 0`; exactly two when `κ * (s - s₀) > 0`, the area spanned by the velocities being
positive at one and negative at the other. -/
theorem exists_tangency (hA : IsAreaForm A)
    (hγ₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (hγ₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2) {s₀ t₁ t₂ : ℝ}
    (h0 : γ₁ s₀ t₁ = γ₂ s₀ t₂) (hv₁ : deriv (γ₁ s₀) t₁ ≠ 0)
    (htan : A (deriv (γ₁ s₀) t₁) (deriv (γ₂ s₀) t₂) = 0)
    (hnd : Function.Injective (fderiv ℝ (tangencyMap A γ₁ γ₂) (s₀, t₁, t₂))) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ ε > 0,
      (∀ t t', |t - t₁| < δ → |t' - t₂| < δ → γ₁ s₀ t = γ₂ s₀ t' → t = t₁ ∧ t' = t₂) ∧
      (∀ s, |s - s₀| < ε → κ * (s - s₀) < 0 →
        ∀ t t', |t - t₁| < δ → |t' - t₂| < δ → γ₁ s t ≠ γ₂ s t') ∧
      ∀ s, |s - s₀| < ε → 0 < κ * (s - s₀) → ∃ a b a' b' : ℝ,
        |a - t₁| < δ ∧ |b - t₂| < δ ∧ |a' - t₁| < δ ∧ |b' - t₂| < δ ∧
        γ₁ s a = γ₂ s b ∧ γ₁ s a' = γ₂ s b' ∧
        0 < A (deriv (γ₁ s) a) (deriv (γ₂ s) b) ∧ A (deriv (γ₁ s) a') (deriv (γ₂ s) b') < 0 ∧
        ∀ t t', |t - t₁| < δ → |t' - t₂| < δ → γ₁ s t = γ₂ s t' →
          (t = a ∧ t' = b) ∨ (t = a' ∧ t' = b') := by
  obtain ⟨ψ, κ, hκ, r, hr, hψ0, hψc, hcommon, hmono, hanti, hsurj⟩ :=
    exists_tangency_graph hA hγ₁ hγ₂ h0 hv₁ htan hnd
  refine ⟨κ, hκ, fun δ₀ hδ₀ => ?_⟩
  obtain ⟨δ, hδ, hδ₀', hδsurj⟩ := hsurj δ₀ hδ₀
  set h : ℝ → ℝ := fun d => κ * ((ψ d).1 - s₀) with hh
  have hh0 : h 0 = 0 := by simp [hh, hψ0]
  have hhcont : ContinuousOn h (Ioo (-r) r) :=
    continuousOn_const.mul ((continuous_fst.comp_continuousOn hψc).sub continuousOn_const)
  have h0mem : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.2 hr, hr⟩
  have hc0 : ContinuousAt ψ 0 := hψc.continuousAt (isOpen_Ioo.mem_nhds h0mem)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.continuousAt_iff.1 hc0 δ hδ
  rw [hψ0] at hball
  set r₂ := min r₁ r / 2 with hr₂
  have hr₂0 : 0 < r₂ := by positivity
  have hr₂r : r₂ < r := by
    have : min r₁ r ≤ r := min_le_right _ _
    rw [hr₂]; linarith
  have hr₂r₁ : r₂ < r₁ := by
    have : min r₁ r ≤ r₁ := min_le_left _ _
    rw [hr₂]; linarith
  -- the values of `h` are positive away from `0`
  have hpos : ∀ d ∈ Ioo (-r) r, d ≠ 0 → 0 < h d := by
    intro d hd hd0
    rcases lt_or_gt_of_ne hd0 with hneg | hpos
    · have := hanti ⟨hd.1, hneg.le⟩ ⟨h0mem.1, le_rfl⟩ hneg
      rw [hh0] at this
      exact this
    · have := hmono ⟨le_rfl, h0mem.2⟩ ⟨hpos.le, hd.2⟩ hpos
      rw [hh0] at this
      exact this
  have hm₁ : 0 < h r₂ := hpos r₂ ⟨by linarith, hr₂r⟩ hr₂0.ne'
  have hm₂ : 0 < h (-r₂) := hpos (-r₂) ⟨by linarith, by linarith⟩ (by linarith)
  set m := min (h r₂) (h (-r₂)) with hm
  have hm0 : 0 < m := lt_min hm₁ hm₂
  have hκabs : 0 < |κ| := abs_pos.2 hκ
  -- every common point near the tangency is on the curve
  have key : ∀ s t t', |s - s₀| < δ → |t - t₁| < δ → |t' - t₂| < δ → γ₁ s t = γ₂ s t' →
      ∃ d ∈ Ioo (-r) r, ψ d = (s, t, t') ∧ h d = κ * (s - s₀) := by
    intro s t t' hs ht ht' hc
    obtain ⟨d, hd, hy⟩ := hδsurj (s, t, t') (by
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, Real.dist_eq,
        Real.dist_eq]
      exact ⟨hs, ht, ht'⟩) hc
    refine ⟨d, hd, hy.symm, ?_⟩
    simp only [hh, ← hy]
  refine ⟨δ, hδ, hδ₀', min δ (m / |κ|), lt_min hδ (div_pos hm0 hκabs), ?_, ?_, ?_⟩
  · intro t t' ht ht' hc
    obtain ⟨d, hd, hy, hhd⟩ := key s₀ t t' (by simpa using hδ) ht ht' hc
    have hd0 : d = 0 := by
      by_contra hne
      have := hpos d hd hne
      rw [hhd, sub_self, mul_zero] at this
      exact lt_irrefl _ this
    rw [hd0, hψ0] at hy
    simp only [Prod.mk.injEq] at hy
    exact ⟨hy.2.1.symm, hy.2.2.symm⟩
  · intro s hs hneg t t' ht ht' hc
    obtain ⟨d, hd, hy, hhd⟩ := key s t t' (lt_of_lt_of_le hs (min_le_left _ _)) ht ht' hc
    by_cases hd0 : d = 0
    · rw [hd0, hh0] at hhd
      rw [← hhd] at hneg
      exact lt_irrefl _ hneg
    · have := hpos d hd hd0
      rw [hhd] at this
      exact lt_asymm this hneg
  · intro s hs hσ
    have hsδ : |s - s₀| < δ := lt_of_lt_of_le hs (min_le_left _ _)
    have hσm : κ * (s - s₀) < m := by
      have h1 : κ * (s - s₀) ≤ |κ| * |s - s₀| := by
        rw [← abs_mul]
        exact le_abs_self _
      have h2 : |κ| * |s - s₀| < |κ| * (m / |κ|) :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le hs (min_le_right _ _)) hκabs
      have h3 : |κ| * (m / |κ|) = m := by field_simp
      linarith
    -- the two solutions
    have hI₁ : κ * (s - s₀) ∈ Ioo (h 0) (h r₂) := by
      rw [hh0]
      exact ⟨hσ, lt_of_lt_of_le hσm (min_le_left _ _)⟩
    have hI₂ : κ * (s - s₀) ∈ Ioo (h 0) (h (-r₂)) := by
      rw [hh0]
      exact ⟨hσ, lt_of_lt_of_le hσm (min_le_right _ _)⟩
    obtain ⟨d₁, hd₁, hhd₁⟩ := intermediate_value_Ioo hr₂0.le
      (hhcont.mono fun d hd => ⟨by linarith [hd.1], by linarith [hd.2]⟩) hI₁
    obtain ⟨d₂, hd₂, hhd₂⟩ := intermediate_value_Ioo' (neg_nonpos.2 hr₂0.le)
      (hhcont.mono fun d hd => ⟨by linarith [hd.1], by linarith [hd.2]⟩) hI₂
    have hd₁r : d₁ ∈ Ioo (-r) r := ⟨by linarith [hd₁.1], by linarith [hd₁.2]⟩
    have hd₂r : d₂ ∈ Ioo (-r) r := ⟨by linarith [hd₂.1], by linarith [hd₂.2]⟩
    have htime : ∀ d, h d = κ * (s - s₀) → (ψ d).1 = s := by
      intro d hd
      have := mul_left_cancel₀ hκ hd
      linarith
    have hs₁ := htime d₁ hhd₁
    have hs₂ := htime d₂ hhd₂
    have hdist : ∀ d, |d| < r₁ → |(ψ d).2.1 - t₁| < δ ∧ |(ψ d).2.2 - t₂| < δ := by
      intro d hd
      have := hball (by rwa [Real.dist_eq, sub_zero])
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, Real.dist_eq,
        Real.dist_eq] at this
      exact this.2
    have hdist₁ := hdist d₁ (by rw [abs_lt]; constructor <;> linarith [hd₁.1, hd₁.2])
    have hdist₂ := hdist d₂ (by rw [abs_lt]; constructor <;> linarith [hd₂.1, hd₂.2])
    have hc₁ := hcommon d₁ hd₁r
    have hc₂ := hcommon d₂ hd₂r
    rw [hs₁] at hc₁
    rw [hs₂] at hc₂
    refine ⟨(ψ d₁).2.1, (ψ d₁).2.2, (ψ d₂).2.1, (ψ d₂).2.2, hdist₁.1, hdist₁.2, hdist₂.1,
      hdist₂.2, hc₁.1, hc₂.1, ?_, ?_, fun t t' ht ht' hc => ?_⟩
    · rw [hc₁.2]
      exact hd₁.1
    · rw [hc₂.2]
      exact hd₂.2
    · obtain ⟨d, hd, hy, hhd⟩ := key s t t' hsδ ht ht' hc
      rcases lt_trichotomy d 0 with hneg | hzero | hpos'
      · right
        have : d = d₂ := hanti.injOn ⟨hd.1, hneg.le⟩ ⟨hd₂r.1, hd₂.2.le⟩ (hhd.trans hhd₂.symm)
        rw [this] at hy
        rw [hy]
        exact ⟨rfl, rfl⟩
      · rw [hzero, hh0] at hhd
        rw [← hhd] at hσ
        exact absurd hσ (lt_irrefl _)
      · left
        have : d = d₁ := hmono.injOn ⟨hpos'.le, hd.2⟩ ⟨hd₁.1.le, hd₁r.2⟩ (hhd.trans hhd₁.symm)
        rw [this] at hy
        rw [hy]
        exact ⟨rfl, rfl⟩

end Reidemeister.Smooth
