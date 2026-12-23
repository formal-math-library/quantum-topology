import Canon.Other.Proofs.Lemmas.Analysis.PartialDeriv
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Continuation of a transversal meeting

Where two moving plane curves meet transversally they go on to meet, at parameters that depend
smoothly on the time, and at no other nearby parameters.
-/

noncomputable section

open Filter Topology
open scoped ContDiff

namespace Canon

/-- A transversal meeting of two moving plane curves persists, and is unique nearby. -/
theorem exists_meeting_continuation {f g : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {τ₀ s₀ t₀ : ℝ} (h₀ : f (τ₀, s₀) = g (τ₀, t₀))
    (hne : (partialParam f (τ₀, s₀)).1 * (partialParam g (τ₀, t₀)).2 -
      (partialParam f (τ₀, s₀)).2 * (partialParam g (τ₀, t₀)).1 ≠ 0) :
    ∃ S T : ℝ → ℝ, S τ₀ = s₀ ∧ T τ₀ = t₀ ∧ DifferentiableAt ℝ S τ₀ ∧ DifferentiableAt ℝ T τ₀ ∧
      (∀ᶠ τ in 𝓝 τ₀, f (τ, S τ) = g (τ, T τ)) ∧
      ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, s₀, t₀),
        f (z.1, z.2.1) = g (z.1, z.2.2) → z.2.1 = S z.1 ∧ z.2.2 = T z.1 := by
  let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun z => f (z.1, z.2.1) - g (z.1, z.2.2)
  have hG : ContDiff ℝ ∞ G :=
    (hf.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).sub
      (hg.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  have hG₀ : G (τ₀, s₀, t₀) = 0 := by simp [G, h₀]
  set u := partialParam f (τ₀, s₀)
  set w := partialParam g (τ₀, t₀)
  set L := fderiv ℝ G (τ₀, s₀, t₀) ∘L .inr ℝ ℝ (ℝ × ℝ)
  have hL : ∀ a b : ℝ, L (a, b) = a • u - b • w := by
    intro a b
    have hline : HasDerivAt (fun r : ℝ => (τ₀, s₀ + r * a, t₀ + r * b)) ((0 : ℝ), a, b) 0 :=
      (hasDerivAt_const (0 : ℝ) τ₀).prodMk ((((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add s₀
        |>.congr_deriv (one_mul a)).prodMk
          ((((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add t₀).congr_deriv (one_mul b)))
    have h₁ : HasDerivAt (fun r : ℝ => G (τ₀, s₀ + r * a, t₀ + r * b)) (L (a, b)) 0 := by
      have hd := (hG.differentiable (by simp) (τ₀, s₀ + (0 : ℝ) * a, t₀ + (0 : ℝ) * b)).hasFDerivAt
      simpa [L, Function.comp_def] using hd.comp_hasDerivAt (0 : ℝ) hline
    have h₂ : HasDerivAt (fun r : ℝ => G (τ₀, s₀ + r * a, t₀ + r * b)) (a • u - b • w) 0 := by
      have hs : HasDerivAt (fun r : ℝ => f (τ₀, s₀ + r * a)) (a • u) 0 := by
        simpa [Function.comp_def, u] using
          (hasDerivAt_param (hf.differentiable (by simp) (τ₀, s₀ + (0 : ℝ) * a))).scomp (0 : ℝ)
            (((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add s₀)
      have ht : HasDerivAt (fun r : ℝ => g (τ₀, t₀ + r * b)) (b • w) 0 := by
        simpa [Function.comp_def, w] using
          (hasDerivAt_param (hg.differentiable (by simp) (τ₀, t₀ + (0 : ℝ) * b))).scomp (0 : ℝ)
            (((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add t₀)
      exact hs.sub ht
    exact h₁.unique h₂
  have hinj : Function.Injective L.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨a, b⟩ := x
    change L (a, b) = 0 at hx
    rw [hL] at hx
    have e₁ : a * u.1 - b * w.1 = 0 := congrArg Prod.fst hx
    have e₂ : a * u.2 - b * w.2 = 0 := congrArg Prod.snd hx
    exact Prod.ext ((mul_eq_zero.1 (show (u.1 * w.2 - u.2 * w.1) * a = 0 by
        linear_combination w.2 * e₁ - w.1 * e₂)).resolve_left hne)
      ((mul_eq_zero.1 (show (u.1 * w.2 - u.2 * w.1) * b = 0 by
        linear_combination u.2 * e₁ - u.1 * e₂)).resolve_left hne)
  have hinv : L.IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv, by ext <;> simp⟩
  have hat : ContDiffAt ℝ ∞ G (τ₀, s₀, t₀) := hG.contDiffAt
  have hd := (hat.contDiffAt_implicitFunction (by simp) hinv).differentiableAt (by simp)
  have h0 := hat.implicitFunction_apply_self (by simp) hinv
  refine ⟨fun τ => (hat.implicitFunction (by simp) hinv τ).1,
    fun τ => (hat.implicitFunction (by simp) hinv τ).2, congrArg Prod.fst h0,
    congrArg Prod.snd h0, hd.fst, hd.snd, ?_, ?_⟩
  · filter_upwards [hat.eventually_apply_implicitFunction (by simp) hinv] with τ hτ
    exact sub_eq_zero.1 (hτ.trans hG₀)
  · filter_upwards [hat.eventually_apply_eq_iff_implicitFunction (by simp) hinv] with z hz h
    have := hz.1 (by simp [G, h, h₀])
    exact ⟨congrArg Prod.fst this.symm, congrArg Prod.snd this.symm⟩

end Canon
