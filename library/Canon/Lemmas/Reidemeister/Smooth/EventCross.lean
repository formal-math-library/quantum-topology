/-
Persistence of a transversal double point of two moving plane curves.
-/
import Canon.Lemmas.Reidemeister.Smooth.MovingCurve
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Transversal double points of moving plane curves

A transversal common point of two moving plane curves persists: for all times close to the given
one there is exactly one common point with parameters close to the given ones, and its parameters
are differentiable functions of the time.

## Main results

* `Reidemeister.Smooth.exists_crossing`: the persistence statement, with the linearised equation
  satisfied by the derivatives of the two parameters.
* `Reidemeister.Smooth.eventually_sign_of_hasDerivAt`: a function with nonzero derivative at a
  zero changes sign there.
-/

open Set Filter Topology Module
open scoped ContDiff

namespace Reidemeister.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →L[ℝ] E →L[ℝ] ℝ}

/-- A transversal common point of two moving plane curves persists.  Let the curves `γ₁ s₀` and
`γ₂ s₀` pass through one point at the parameters `t₁`, `t₂`, with independent velocities.  Then
there are functions `a`, `b` of the time, differentiable at `s₀` with values `t₁`, `t₂` there,
such that for arbitrarily small `δ` and all times `s` close enough to `s₀` the pair `(a s, b s)`
is the only pair of parameters within `δ` of `(t₁, t₂)` at which `γ₁ s` and `γ₂ s` meet.  The
derivatives of `a` and `b` at `s₀` satisfy the linearised equation. -/
theorem exists_crossing (hA : IsAreaForm A) {γ₁ γ₂ : ℝ → ℝ → E}
    (hγ₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (hγ₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2) {s₀ t₁ t₂ : ℝ}
    (h0 : γ₁ s₀ t₁ = γ₂ s₀ t₂) (htr : A (deriv (γ₁ s₀) t₁) (deriv (γ₂ s₀) t₂) ≠ 0) :
    ∃ a b : ℝ → ℝ, a s₀ = t₁ ∧ b s₀ = t₂ ∧
      (∃ a' b' : ℝ, HasDerivAt a a' s₀ ∧ HasDerivAt b b' s₀ ∧
        timeDeriv γ₁ s₀ t₁ - timeDeriv γ₂ s₀ t₂ + a' • deriv (γ₁ s₀) t₁ -
          b' • deriv (γ₂ s₀) t₂ = 0) ∧
      ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ ε > 0, ∀ s, |s - s₀| < ε →
        |a s - t₁| < δ ∧ |b s - t₂| < δ ∧ γ₁ s (a s) = γ₂ s (b s) ∧
          ∀ t t', |t - t₁| < δ → |t' - t₂| < δ → γ₁ s t = γ₂ s t' → t = a s ∧ t' = b s := by
  have := hA.finiteDimensional
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hf : ContDiffAt ℝ ∞ (diffMap γ₁ γ₂) (s₀, t₁, t₂) :=
    (contDiff_diffMap hγ₁ hγ₂).contDiffAt
  have hfu : diffMap γ₁ γ₂ (s₀, t₁, t₂) = 0 := sub_eq_zero.2 h0
  have hinr : ∀ y : ℝ × ℝ, (fderiv ℝ (diffMap γ₁ γ₂) (s₀, t₁, t₂) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) y =
        y.1 • deriv (γ₁ s₀) t₁ - y.2 • deriv (γ₂ s₀) t₂ := by
    rintro ⟨τ, τ'⟩
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      fderiv_diffMap_apply hγ₁ hγ₂]
    simp
  have hinj : Function.Injective (fderiv ℝ (diffMap γ₁ γ₂) (s₀, t₁, t₂) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨τ, τ'⟩ h
    rw [hinr] at h
    have hli := hA.linearIndependent htr
    rw [LinearIndependent.pair_iff] at hli
    have h2 := hli τ (-τ') (by rw [neg_smul, ← sub_eq_add_neg]; exact h)
    rw [Prod.mk_eq_zero]
    exact ⟨h2.1, neg_eq_zero.1 h2.2⟩
  have hinv := isInvertible_of_injective _ hinj
    (by rw [Module.finrank_prod, Module.finrank_self, hA.finrank_eq])
  obtain ⟨ψ, hψ0, -, ⟨ψ', hψ', hlin⟩, hloc⟩ := exists_implicit hf (by simp) hinv
  have hψ0' : ψ s₀ = (t₁, t₂) := hψ0
  refine ⟨fun s => (ψ s).1, fun s => (ψ s).2, by simp [hψ0'], by simp [hψ0'],
    ⟨(ψ' 1).1, (ψ' 1).2, ?_, ?_, ?_⟩, ?_⟩
  · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp s₀ hψ'.hasFDerivAt).hasDerivAt
  · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp s₀ hψ'.hasFDerivAt).hasDerivAt
  · have h1 := hlin 1
    have h2 : ((1 : ℝ), ψ' 1) = ((1 : ℝ), (ψ' 1).1, (ψ' 1).2) := rfl
    rw [h2, fderiv_diffMap_apply hγ₁ hγ₂] at h1
    rw [← h1]
    module
  · intro δ₀ hδ₀
    obtain ⟨δ, hδ, hδ₀', ε, hε, hall⟩ := hloc δ₀ hδ₀
    refine ⟨δ, hδ, hδ₀', ε, hε, fun s hs => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hall s (by rwa [Real.dist_eq])
    have h1' : dist (ψ s) (t₁, t₂) < δ := h1
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h1'
    refine ⟨h1'.1, h1'.2, ?_, fun t t' ht ht' htt => ?_⟩
    · rw [hfu] at h2
      exact sub_eq_zero.1 h2
    · have h4 := h3 (t, t') (by
        change dist (t, t') (t₁, t₂) < δ
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨ht, ht'⟩) (by rw [hfu]; exact sub_eq_zero.2 htt)
      change t = (ψ s).1 ∧ t' = (ψ s).2
      rw [← h4]
      exact ⟨rfl, rfl⟩

/-- A real function with a zero at `s₀` and a nonzero derivative there changes sign at `s₀`:
near `s₀` its sign is that of `f' * (s - s₀)`. -/
theorem eventually_sign_of_hasDerivAt {f : ℝ → ℝ} {f' s₀ : ℝ} (hf : HasDerivAt f f' s₀)
    (h0 : f s₀ = 0) (hf' : f' ≠ 0) :
    ∃ ε > 0, ∀ s, |s - s₀| < ε → s ≠ s₀ → 0 < f s * (f' * (s - s₀)) := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 hf
  have h2 : ∀ᶠ s in 𝓝[≠] s₀, 0 < slope f s₀ s * f' := by
    have h3 : Tendsto (fun s => slope f s₀ s * f') (𝓝[≠] s₀) (𝓝 (f' * f')) :=
      h1.mul_const f'
    exact h3.eventually (lt_mem_nhds (mul_self_pos.2 hf'))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h2
  obtain ⟨ε, hε, h4⟩ := h2
  refine ⟨ε, hε, fun s hs hne => ?_⟩
  have h5 := h4 (by rwa [Real.dist_eq]) hne
  rw [slope_def_field, h0, sub_zero] at h5
  have h6 : s - s₀ ≠ 0 := sub_ne_zero.2 hne
  have h7 : f s * (f' * (s - s₀)) = f s / (s - s₀) * f' * (s - s₀) ^ 2 := by
    field_simp
  rw [h7]
  exact mul_pos h5 (by positivity)

end Reidemeister.Smooth
