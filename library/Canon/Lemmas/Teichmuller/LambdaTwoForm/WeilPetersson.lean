/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.LambdaTwoForm.Change
import Canon.Lemmas.Teichmuller.LambdaTwoForm.Flip
import Canon.Lemmas.Teichmuller.Penner.PtolemyRelation
import Canon.Teichmuller.TwistCoordinate
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# The Weil–Petersson form and the exchange two-form

Penner's formula, stated for `√2 exp (δ / 2)`, is restated for `exp (δ / 2)` through the exchange
two-form.  Two triangulations with Penner's formula for the same twists have one two-form, and a
flip keeps it through Ptolemy's relation.

## Main results

* `Teichmuller.exists_pullback_eq_lambdaTwoForm`: Penner's formula in the exchange two-form.
* `Teichmuller.exists_change_lambdaTwoForm`: the two-forms of two triangulations agree.
* `Teichmuller.exists_flip_lambdaTwoForm`: a flip keeps the two-form.
-/

open Topology Filter

noncomputable section

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {F E F' E' κ : Type*} [Fintype F] [Fintype E] [Fintype F'] [Fintype E'] [Fintype κ]
  [DecidableEq E] [DecidableEq E']

omit [Fintype F'] [Fintype E'] [DecidableEq E'] [Fintype κ] in
/-- A common nonzero factor of the point and of the two vectors does not enter the form. -/
theorem lambdaTwoForm_const_mul (T : Surface.IdealTriangulation S F E) (y v w : E → ℝ) {c : ℝ}
    (hc : c ≠ 0) : lambdaTwoForm T (c • y) (c • v) (c • w) = lambdaTwoForm T y v w := by
  simp [lambdaTwoForm, mul_div_mul_left, hc]

/-- Penner's formula in the coordinates `exp (δ / 2)` and through the exchange two-form. -/
theorem exists_pullback_eq_lambdaTwoForm (T : Surface.IdealTriangulation S F E)
    (c : κ → C(Circle, S)) (τ : κ → FiniteAreaSpace S → ℝ) {X : (E → ℝ) → FiniteAreaSpace S}
    (hX : ∀ x : DecoratedSpace ι,
      X (fun e => Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x (T.edgeSet e)))) =
        x.forget)
    (hform : ∀ x : DecoratedSpace ι,
      let y := fun e => Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x (T.edgeSet e)))
      (∀ i, DifferentiableAt ℝ (fun u => FiniteAreaSpace.lengthFunction (c i) (X u)) y ∧
          DifferentiableAt ℝ (fun u => τ i (X u)) y) ∧
        ∀ v w : E → ℝ, weilPeterssonPullback c τ X y v w =
          -2 * ∑ f, ∑ k : Fin 3,
            (v (T.side f k) / y (T.side f k) * (w (T.side f (k + 1)) / y (T.side f (k + 1))) -
              w (T.side f k) / y (T.side f k) * (v (T.side f (k + 1)) / y (T.side f (k + 1))))) :
    ∃ X' : (E → ℝ) → FiniteAreaSpace S,
      (∀ x : DecoratedSpace ι,
        X' (fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) = x.forget) ∧
      ∀ x : DecoratedSpace ι,
        let y := fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)
        (∀ i, DifferentiableAt ℝ (fun u => FiniteAreaSpace.lengthFunction (c i) (X' u)) y ∧
            DifferentiableAt ℝ (fun u => τ i (X' u)) y) ∧
          ∀ v w : E → ℝ, weilPeterssonPullback c τ X' y v w =
            -2 * lambdaTwoForm T y v w := by
  set R : (E → ℝ) →L[ℝ] E → ℝ := Real.sqrt 2 • ContinuousLinearMap.id ℝ (E → ℝ) with hR
  have hscale : ∀ x : DecoratedSpace ι,
      (fun e => Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x (T.edgeSet e)))) =
        R fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2) := fun x => by
    funext e
    simp [hR, Real.exp_half, Real.sqrt_mul]
  refine ⟨fun u => X (R u), fun x => by
    dsimp only
    rw [← hscale]
    exact hX x, fun x => ?_⟩
  intro y
  obtain ⟨hd, hv⟩ := hform x
  rw [hscale] at hd
  refine ⟨fun i => ⟨(hd i).1.comp y R.differentiableAt, (hd i).2.comp y R.differentiableAt⟩,
    fun v w => ?_⟩
  have key : ∀ {f : FiniteAreaSpace S → ℝ}, DifferentiableAt ℝ (fun u => f (X u)) (R y) →
      ∀ u, fderiv ℝ (fun z => f (X (R z))) y u = fderiv ℝ (fun z => f (X z)) (R y) (R u) := by
    intro f hf u
    rw [show (fun z => f (X (R z))) = (fun z => f (X z)) ∘ R from rfl,
      fderiv_comp y hf R.differentiableAt, R.fderiv]
    rfl
  have h := hv (R v) (R w)
  have hRy : R y = Real.sqrt 2 • y := by simp [hR]
  rw [← lambdaTwoForm_eq_sum_side_wedges T (fun e => Real.sqrt (2 * Real.exp
    (DecoratedSpace.signedLength x (T.edgeSet e)))) (R v) (R w), hscale] at h
  rw [show R v = Real.sqrt 2 • v by simp [hR], show R w = Real.sqrt 2 • w by simp [hR], hRy,
    lambdaTwoForm_const_mul T y v w (by positivity)] at h
  rw [← h]
  simp only [weilPeterssonPullback, key (hd _).1, key (hd _).2]
  simp [hR]

/-- **Two triangulations have one two-form**, when in both the pullback of one system of length
and twist functions is the same nonzero multiple of the two-form. -/
theorem exists_change_lambdaTwoForm (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) (T' : Surface.IdealTriangulation S F' E') {k : ℝ}
    (hk : k ≠ 0) (c : κ → C(Circle, S)) (τ : κ → FiniteAreaSpace S → ℝ)
    {X : (E → ℝ) → FiniteAreaSpace S} {X' : (E' → ℝ) → FiniteAreaSpace S}
    (hX : ∀ x : DecoratedSpace ι,
      X (fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) = x.forget)
    (hX' : ∀ x : DecoratedSpace ι,
      X' (fun e => Real.exp (DecoratedSpace.signedLength x (T'.edgeSet e) / 2)) = x.forget)
    (hform : ∀ x : DecoratedSpace ι, ∀ v w,
      weilPeterssonPullback c τ X
          (fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) v w =
        k * lambdaTwoForm T
          (fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) v w)
    (hform' : ∀ x : DecoratedSpace ι,
      let y := fun e => Real.exp (DecoratedSpace.signedLength x (T'.edgeSet e) / 2)
      (∀ i, DifferentiableAt ℝ (fun u => FiniteAreaSpace.lengthFunction (c i) (X' u)) y ∧
          DifferentiableAt ℝ (fun u => τ i (X' u)) y) ∧
        ∀ v w, weilPeterssonPullback c τ X' y v w = k * lambdaTwoForm T' y v w) :
    ∃ Φ : (E → ℝ) → E' → ℝ,
      (∀ x : DecoratedSpace ι,
        Φ (fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) =
          fun e => Real.exp (DecoratedSpace.signedLength x (T'.edgeSet e) / 2)) ∧
      ∀ x : DecoratedSpace ι,
        let y := fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)
        DifferentiableAt ℝ Φ y ∧ ∀ v w,
          lambdaTwoForm T' (fun e => Real.exp (DecoratedSpace.signedLength x (T'.edgeSet e) / 2))
              (fderiv ℝ Φ y v) (fderiv ℝ Φ y w) =
            lambdaTwoForm T y v w := by
  obtain ⟨Φ, hΦ, hdiff⟩ := exists_differentiableAt_changeTriangulation (j := ι) hS T T'
  obtain ⟨-, -, -, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength (j := ι) hS T
  refine ⟨Φ, hΦ, fun x => ⟨hdiff x, fun v w => ?_⟩⟩
  obtain ⟨hd, hv⟩ := hform' x
  rw [← hΦ x] at hv hd ⊢
  set y := fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2) with hy
  have hev : ∀ᶠ z in 𝓝 y, X z = X' (Φ z) := by
    have h : ∀ᶠ z in 𝓝 y, ∀ e, 0 < z e := eventually_all.2 fun e =>
      ((continuous_apply e).tendsto y).eventually_const_lt (Real.exp_pos _)
    filter_upwards [h] with z hz
    obtain ⟨x', hx'⟩ : ∃ x' : DecoratedSpace ι,
        (fun e => Real.exp (DecoratedSpace.signedLength x' (T.edgeSet e) / 2)) = z :=
      ⟨Ψ.symm fun e => ⟨z e, hz e⟩, funext fun e => by rw [← hΨ, Ψ.apply_symm_apply]⟩
    rw [← hx', hX, hΦ, hX']
  have key : ∀ {f : FiniteAreaSpace S → ℝ}, DifferentiableAt ℝ (fun u => f (X' u)) (Φ y) →
      ∀ u, fderiv ℝ (fun z => f (X z)) y u =
        fderiv ℝ (fun z => f (X' z)) (Φ y) (fderiv ℝ Φ y u) := by
    intro f hf u
    rw [Filter.EventuallyEq.fderiv_eq (f := (fun z => f (X' z)) ∘ Φ)
      (hev.mono fun z hz => by simp [hz]), fderiv_comp y hf (hdiff x)]
    rfl
  have h1 : weilPeterssonPullback c τ X y v w = k * lambdaTwoForm T y v w := hform x v w
  have h2 := hv (fderiv ℝ Φ y v) (fderiv ℝ Φ y w)
  refine mul_left_cancel₀ hk ?_
  rw [← h1, ← h2]
  simp only [weilPeterssonPullback, key (hd _).1, key (hd _).2]

/-- **A flip keeps the two-form**, through Ptolemy's relation, and without self-folded triangles
it is the mutation of the matrix and of the lambda lengths. -/
theorem exists_flip_lambdaTwoForm [DecidableEq F] (hS : Surface.IsPuncturedSurface ι g n)
    (T T' : Surface.IdealTriangulation S F E) {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hne : f₁ ≠ f₂)
    (hex : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) :
    let lam : DecoratedSpace ι → E → ℝ := fun x e =>
      Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)
    let lam' : DecoratedSpace ι → E → ℝ := fun x e =>
      Real.exp (DecoratedSpace.signedLength x (T'.edgeSet e) / 2)
    (∃ Φ : (E → ℝ) → E → ℝ, (∀ x, Φ (lam x) = lam' x) ∧ ∀ x,
      DifferentiableAt ℝ Φ (lam x) ∧ ∀ v w,
        lambdaTwoForm T' (lam' x) (fderiv ℝ Φ (lam x) v) (fderiv ℝ Φ (lam x) w) =
          lambdaTwoForm T (lam x) v w) ∧
    ((∀ f i, T.side f i ≠ T.side f (i + 1)) → (∀ f i, T'.side f i ≠ T'.side f (i + 1)) →
      let e₀ := T.side f₁ k₁
      T'.skewAdjacency = Cluster.matrixMutation id T.skewAdjacency e₀ ∧
      ∀ x, lam' x = Function.update (lam x) e₀
        ((∏ e, lam x e ^ (T.skewAdjacency e e₀).toNat +
          ∏ e, lam x e ^ (-T.skewAdjacency e e₀).toNat) / lam x e₀)) := by
  intro lam lam'
  have hpt : ∀ x, lam' x = Function.update (lam x) (T.side f₁ k₁)
      ((lam x (T.side f₁ (k₁ + 1)) * lam x (T.side f₂ (k₂ + 1)) +
        lam x (T.side f₁ (k₁ + 2)) * lam x (T.side f₂ (k₂ + 2))) / lam x (T.side f₁ k₁)) := by
    intro x
    obtain ⟨h1, h2⟩ := DecoratedSpace.ptolemy_of_isDiagonalExchange hS T T' hne hex x
    funext e
    rcases eq_or_ne e (T.side f₁ k₁) with rfl | he
    · rw [Function.update_self, eq_div_iff (Real.exp_pos _).ne']
      have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      simp only [lam, lam'] at h1 ⊢
      linear_combination (1 / 2) * h1 - (1 / 2) *
        (Real.exp (DecoratedSpace.signedLength x (T'.edgeSet (T.side f₁ k₁)) / 2) *
            Real.exp (DecoratedSpace.signedLength x (T.edgeSet (T.side f₁ k₁)) / 2) -
          (Real.exp (DecoratedSpace.signedLength x (T.edgeSet (T.side f₁ (k₁ + 1))) / 2) *
              Real.exp (DecoratedSpace.signedLength x (T.edgeSet (T.side f₂ (k₂ + 1))) / 2) +
            Real.exp (DecoratedSpace.signedLength x (T.edgeSet (T.side f₁ (k₁ + 2))) / 2) *
              Real.exp (DecoratedSpace.signedLength x (T.edgeSet (T.side f₂ (k₂ + 2))) / 2))) * h
    · rw [Function.update_of_ne he]
      exact mul_left_cancel₀ (Real.sqrt_ne_zero'.2 two_pos) (h2 e he)
  refine ⟨⟨fun z => Function.update z (T.side f₁ k₁)
    ((z (T.side f₁ (k₁ + 1)) * z (T.side f₂ (k₂ + 1)) +
      z (T.side f₁ (k₁ + 2)) * z (T.side f₂ (k₂ + 2))) / z (T.side f₁ k₁)),
    fun x => (hpt x).symm, fun x => ?_⟩, fun hT hT' => ?_⟩
  · obtain ⟨hd, hform⟩ := lambdaTwoForm_flipMap (T := T) (T' := T') hne hex.2.1 hex.2.2.1
      (y := lam x) fun e => Real.exp_pos _
    exact ⟨hd, fun v w => by rw [hpt x]; exact hform v w⟩
  · refine ⟨skewAdjacency_eq_matrixMutation hne hex.2.1 hex.2.2.1 hT hT', fun x => ?_⟩
    obtain ⟨hP, hN⟩ := prod_pow_toNat_skewAdjacency hne hex.2.1 hex.2.2.1 hT hT' (lam x)
    rw [hP, hN, add_comm]
    exact hpt x

end Teichmuller
