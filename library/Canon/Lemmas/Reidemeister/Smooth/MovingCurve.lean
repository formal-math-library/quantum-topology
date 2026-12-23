/-
Moving plane curves: velocity, the system maps of the three events, and the implicit function
theorem in the form used for their local analysis.
-/
import Canon.Lemmas.Reidemeister.Smooth.AreaForm
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Moving curves

A moving curve is a map `γ : ℝ → ℝ → E`, `γ s t` being the point of parameter `t` at time `s`,
that is jointly smooth.  This file introduces the three maps whose zeros are the events of a
moving plane curve (or of several) and collects the calculus needed for their local analysis.

## Main definitions

* `Reidemeister.Smooth.cuspMap γ`: the velocity as a function of time and parameter; its zeros
  are the cusps.
* `Reidemeister.Smooth.tangencyMap A γ₁ γ₂`: the difference of two points and the area spanned
  by the velocities; its zeros are the tangencies of the two curves.
* `Reidemeister.Smooth.tripleMap γ₁ γ₂ γ₃`: the differences of three points; its zeros are the
  triple points.

An event is nondegenerate when the derivative of the corresponding map is injective there.

## Main results

* `Reidemeister.Smooth.hasDerivAt_moving`, `Reidemeister.Smooth.hasFDerivAt_moving`: the
  derivatives of a moving curve in the parameter and jointly.
* `Reidemeister.Smooth.contDiff_deriv_moving`: the velocity of a moving curve is a moving curve.
* `Reidemeister.Smooth.exists_implicit`: the implicit function theorem with explicit
  neighbourhoods.
-/

open Set Filter Topology Module
open scoped ContDiff

namespace Reidemeister.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The velocity of the moving curve `γ` as a function of time and parameter.  Its zeros are the
cusps of the moving curve. -/
noncomputable def cuspMap (γ : ℝ → ℝ → E) (x : ℝ × ℝ) : E :=
  deriv (γ x.1) x.2

/-- The map whose zeros are the tangencies of two moving plane curves: at time `s` and parameters
`t`, `t'` it records the difference of the two points and the area spanned by the two
velocities. -/
noncomputable def tangencyMap (A : E →L[ℝ] E →L[ℝ] ℝ) (γ₁ γ₂ : ℝ → ℝ → E) (x : ℝ × ℝ × ℝ) :
    E × ℝ :=
  (γ₁ x.1 x.2.1 - γ₂ x.1 x.2.2, A (deriv (γ₁ x.1) x.2.1) (deriv (γ₂ x.1) x.2.2))

/-- The map whose zeros are the triple points of three moving curves: at time `s` and parameters
`t`, `t'`, `t''` it records the differences of the first point and the two others. -/
def tripleMap (γ₁ γ₂ γ₃ : ℝ → ℝ → E) (x : ℝ × ℝ × ℝ × ℝ) : E × E :=
  (γ₁ x.1 x.2.1 - γ₂ x.1 x.2.2.1, γ₁ x.1 x.2.1 - γ₃ x.1 x.2.2.2)

/-- The derivative of the moving curve `γ` with respect to the time, at time `s` and
parameter `t`. -/
noncomputable def timeDeriv (γ : ℝ → ℝ → E) (s t : ℝ) : E :=
  deriv (fun σ => γ σ t) s

/-- The difference of the points of two moving curves, as a function of the time and the two
parameters.  Its zeros are the common points of the two curves. -/
def diffMap (γ₁ γ₂ : ℝ → ℝ → E) (x : ℝ × ℝ × ℝ) : E :=
  γ₁ x.1 x.2.1 - γ₂ x.1 x.2.2

section Calculus

variable {γ : ℝ → ℝ → E}

/-- A moving curve is differentiable in both variables jointly. -/
theorem hasFDerivAt_moving (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) (x : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => γ p.1 p.2) (fderiv ℝ (fun p : ℝ × ℝ => γ p.1 p.2) x) x :=
  ((hγ.differentiable (by simp)) x).hasFDerivAt

/-- The velocity of a moving curve is the derivative of the joint map in the direction of the
parameter. -/
theorem hasDerivAt_moving (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) (s t : ℝ) :
    HasDerivAt (γ s) (fderiv ℝ (fun p : ℝ × ℝ => γ p.1 p.2) (s, t) (0, 1)) t := by
  have h1 : HasDerivAt (fun τ : ℝ => (s, τ)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  exact (hasFDerivAt_moving hγ (s, t)).comp_hasDerivAt t h1

/-- The velocity of a moving curve is the derivative of the joint map in the direction of the
parameter. -/
theorem deriv_moving (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) (s t : ℝ) :
    deriv (γ s) t = fderiv ℝ (fun p : ℝ × ℝ => γ p.1 p.2) (s, t) (0, 1) :=
  (hasDerivAt_moving hγ s t).deriv

/-- The derivative of a moving curve with respect to the time. -/
theorem hasDerivAt_moving_time (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) (s t : ℝ) :
    HasDerivAt (fun σ => γ σ t) (fderiv ℝ (fun p : ℝ × ℝ => γ p.1 p.2) (s, t) (1, 0)) s := by
  have h1 : HasDerivAt (fun σ : ℝ => (σ, t)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  exact (hasFDerivAt_moving hγ (s, t)).comp_hasDerivAt s h1

/-- The joint derivative of a moving curve in terms of its derivative with respect to the time and
its velocity. -/
theorem fderiv_moving_apply (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) (s t a b : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => γ p.1 p.2) (s, t) (a, b) =
      a • fderiv ℝ (fun p : ℝ × ℝ => γ p.1 p.2) (s, t) (1, 0) + b • deriv (γ s) t := by
  rw [deriv_moving hγ, ← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- The velocity of a moving curve is a moving curve. -/
theorem contDiff_deriv_moving (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (γ p.1) p.2 := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ fun p : ℝ × ℝ => γ p.1 p.2) := hγ.fderiv_right (by simp)
  have h2 : (fun p : ℝ × ℝ => deriv (γ p.1) p.2) =
      fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => γ p.1 p.2) p (0, 1) := by
    funext p
    exact deriv_moving hγ p.1 p.2
  rw [h2]
  exact h1.clm_apply contDiff_const

/-- The map `cuspMap` of a moving curve is smooth. -/
theorem contDiff_cuspMap (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) :
    ContDiff ℝ ∞ (cuspMap γ) :=
  contDiff_deriv_moving hγ

/-- Each curve of a moving curve is smooth. -/
theorem contDiff_moving_right (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) (s : ℝ) :
    ContDiff ℝ ∞ (γ s) :=
  hγ.comp (contDiff_const.prodMk contDiff_id)

/-- The derivative with respect to the time is the derivative of the joint map in the direction
of the time. -/
theorem timeDeriv_eq (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) (s t : ℝ) :
    timeDeriv γ s t = fderiv ℝ (fun p : ℝ × ℝ => γ p.1 p.2) (s, t) (1, 0) :=
  (hasDerivAt_moving_time hγ s t).deriv

/-- The joint derivative of a moving curve in terms of its derivative with respect to the time and
its velocity. -/
theorem fderiv_moving_apply' (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) (s t a b : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => γ p.1 p.2) (s, t) (a, b) =
      a • timeDeriv γ s t + b • deriv (γ s) t := by
  rw [timeDeriv_eq hγ, fderiv_moving_apply hγ]

/-- The derivative of a moving curve with respect to the time is a moving curve. -/
theorem contDiff_timeDeriv (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => timeDeriv γ p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ fun p : ℝ × ℝ => γ p.1 p.2) := hγ.fderiv_right (by simp)
  have h2 : (fun p : ℝ × ℝ => timeDeriv γ p.1 p.2) =
      fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => γ p.1 p.2) p (1, 0) := by
    funext p
    exact timeDeriv_eq hγ p.1 p.2
  rw [h2]
  exact h1.clm_apply contDiff_const

variable {γ₁ γ₂ : ℝ → ℝ → E}

/-- The difference map of two moving curves is smooth. -/
theorem contDiff_diffMap (hγ₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (hγ₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2) : ContDiff ℝ ∞ (diffMap γ₁ γ₂) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => γ₁ x.1 x.2.1 :=
    hγ₁.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => γ₂ x.1 x.2.2 :=
    hγ₂.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  exact h1.sub h2

/-- The derivative of the difference map of two moving curves. -/
theorem fderiv_diffMap_apply (hγ₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (hγ₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2) (s t t' σ τ τ' : ℝ) :
    fderiv ℝ (diffMap γ₁ γ₂) (s, t, t') (σ, τ, τ') =
      σ • (timeDeriv γ₁ s t - timeDeriv γ₂ s t') + τ • deriv (γ₁ s) t - τ' • deriv (γ₂ s) t' := by
  let P₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let P₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => γ₁ x.1 x.2.1)
      ((fderiv ℝ (fun p : ℝ × ℝ => γ₁ p.1 p.2) (s, t)).comp P₁) (s, t, t') :=
    (hasFDerivAt_moving hγ₁ (P₁ (s, t, t'))).comp (s, t, t') P₁.hasFDerivAt
  have h2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => γ₂ x.1 x.2.2)
      ((fderiv ℝ (fun p : ℝ × ℝ => γ₂ p.1 p.2) (s, t')).comp P₂) (s, t, t') :=
    (hasFDerivAt_moving hγ₂ (P₂ (s, t, t'))).comp (s, t, t') P₂.hasFDerivAt
  have h3 : HasFDerivAt (diffMap γ₁ γ₂)
      ((fderiv ℝ (fun p : ℝ × ℝ => γ₁ p.1 p.2) (s, t)).comp P₁ -
        (fderiv ℝ (fun p : ℝ × ℝ => γ₂ p.1 p.2) (s, t')).comp P₂) (s, t, t') := h1.sub h2
  rw [h3.fderiv]
  have e1 : P₁ (σ, τ, τ') = (σ, τ) := rfl
  have e2 : P₂ (σ, τ, τ') = (σ, τ') := rfl
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e1, e2,
    fderiv_moving_apply' hγ₁, fderiv_moving_apply' hγ₂]
  module

end Calculus

section Implicit

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- An injective continuous linear map between finite-dimensional spaces of the same dimension is
invertible. -/
theorem isInvertible_of_injective {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (L : X →L[ℝ] Y) (hL : Function.Injective L) (hdim : finrank ℝ X = finrank ℝ Y) :
    L.IsInvertible := by
  have hsurj : Function.Surjective L.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hL
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hL, hsurj⟩).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun x => rfl⟩

/-- The implicit function theorem with explicit neighbourhoods.  Let `f : X × Y → Z` be `C^n`,
`n ≠ 0`, at `u`, with invertible partial derivative in the direction of `Y`.  Then there is a map
`ψ : X → Y`, `C^n` at `u.1` with `ψ u.1 = u.2`, whose derivative `ψ'` at `u.1` satisfies the
linearised equation, and such that for arbitrarily small `δ` and all `x` close enough to `u.1`,
the point `ψ x` is the only `y` within `δ` of `u.2` with `f (x, y) = f u`. -/
theorem exists_implicit {f : X × Y → Z} {u : X × Y} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f u)
    (hn : n ≠ 0)
    (hinv : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ X Y).IsInvertible) :
    ∃ ψ : X → Y, ψ u.1 = u.2 ∧ ContDiffAt ℝ n ψ u.1 ∧
      (∃ ψ' : X →L[ℝ] Y, HasStrictFDerivAt ψ ψ' u.1 ∧ ∀ x, fderiv ℝ f u (x, ψ' x) = 0) ∧
      ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ ε > 0, ∀ x, dist x u.1 < ε →
        dist (ψ x) u.2 < δ ∧ f (x, ψ x) = f u ∧
          ∀ y, dist y u.2 < δ → f (x, y) = f u → y = ψ x := by
  refine ⟨hf.implicitFunction hn hinv, hf.implicitFunction_apply_self hn hinv,
    hf.contDiffAt_implicitFunction hn hinv,
    ⟨_, hf.hasStrictFDerivAt_implicitFunction hn hinv, fun x => ?_⟩, ?_⟩
  · have h1 : fderiv ℝ f u (x, (-(fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ X Y).inverse ∘L
        (fderiv ℝ f u ∘L ContinuousLinearMap.inl ℝ X Y)) x) =
        (fderiv ℝ f u ∘L ContinuousLinearMap.inl ℝ X Y) x +
          (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ X Y)
            ((-(fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ X Y).inverse ∘L
              (fderiv ℝ f u ∘L ContinuousLinearMap.inl ℝ X Y)) x) := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply]
      rw [← map_add]
      simp
    rw [h1]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg]
    have h2 := hinv.self_apply_inverse (fderiv ℝ f u (ContinuousLinearMap.inl ℝ X Y x))
    simp only [ContinuousLinearMap.comp_apply] at h2
    rw [h2, add_neg_cancel]
  set ψ := hf.implicitFunction hn hinv with hψ
  intro δ₀ hδ₀
  have hev := hf.eventually_apply_eq_iff_implicitFunction hn hinv
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  have hcont : ContinuousAt ψ u.1 :=
    (hf.hasStrictFDerivAt_implicitFunction hn hinv).continuousAt
  have hself : ψ u.1 = u.2 := hf.implicitFunction_apply_self hn hinv
  refine ⟨min δ₀ r, lt_min hδ₀ hr, min_le_left _ _, ?_⟩
  have hδ : 0 < min δ₀ r := lt_min hδ₀ hr
  obtain ⟨ε₁, hε₁, hψε⟩ := Metric.continuousAt_iff.1 hcont (min δ₀ r) hδ
  refine ⟨min ε₁ r, lt_min hε₁ hr, fun x hx => ?_⟩
  have hx1 : dist x u.1 < ε₁ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : dist x u.1 < r := lt_of_lt_of_le hx (min_le_right _ _)
  have hψx : dist (ψ x) u.2 < min δ₀ r := by
    have := hψε hx1
    rwa [hself] at this
  have hmem : ∀ y, dist y u.2 < min δ₀ r → dist (x, y) u < r := by
    intro y hy
    rw [Prod.dist_eq]
    exact max_lt hx2 (lt_of_lt_of_le hy (min_le_right _ _))
  refine ⟨hψx, ?_, fun y hy hfy => ?_⟩
  · exact (hball (hmem _ hψx)).2 rfl
  · exact ((hball (hmem y hy)).1 hfy).symm

end Implicit

end Reidemeister.Smooth
