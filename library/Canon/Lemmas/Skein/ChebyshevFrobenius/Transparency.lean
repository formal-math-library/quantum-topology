/-
Transparency of the threading of a Chebyshev polynomial at a crossing change.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossLambda
import Canon.Lemmas.Skein.Punctured.ChebyshevCommute
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Transparency of `T_N` at a crossing change

At a crossing of two different bands of a family, the threadings along the family and along the
family with the crossing changed are the images under one linear map of the products
`P(x₁₀) Q(x₀₁)` and `Q(x₀₁) P(x₁₀)` of the skein algebra of the once-punctured torus
(`Skein.KCF.exists_crossLambda`).  When `ξ ^ (2N) = 1` the element `T_N(x₁₀)` commutes with `x₀₁`
(`Skein.Punctured.commute_chebyshev_slopeClass`), so a band threaded by the Chebyshev polynomial
`T_N` passes through the other bands.

## Main results

* `Skein.KCF.thread_update_chebyshev_eq_of_isCrossingChange`: `T_N` threaded along the upper band
  of the crossing.
-/

open Set Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Transparency of `T_N` along the upper band.**  Let `ξ⁴` be a primitive `N`-th root of
unity with `ξ ^ (2N) = 1`.  Threading the Chebyshev polynomial `T_N` along the band `i₁` and
arbitrary polynomials along the other bands gives the same element of the skein module before
and after the change of a crossing of the band `i₁` over another band `i₂`. -/
theorem thread_update_chebyshev_eq_of_isCrossingChange [T2Space M] (o : Manifold.Orientation I M)
    (ξ : ℂˣ) {N : ℕ} (hN : 0 < N) (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N)
    (hξ2 : (ξ : ℂ) ^ (2 * N) = 1)
    {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b b' : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (h : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (hne : i₁ ≠ i₂)
    (h' : IsCrossingChange (I := I) φ b b' i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (P : Fin n → ℂ[X]) :
    threadFamily o ξ (Function.update P i₁ (Chebyshev.C ℂ N)) b =
      threadFamily o ξ (Function.update P i₁ (Chebyshev.C ℂ N)) b' := by
  obtain ⟨Λ, hΛ, hΛ', -, -⟩ := exists_crossLambda o ℂ ξ h hne P
  have hp := Manifold.Orientation.restrictOpens_preserves Surface.torusOrientation
    Surface.puncturedTorus
  have hcomm : Commute (aeval (Punctured.slopeClass torusOr ℂ ξ (1, 0)) (Chebyshev.C ℂ N))
      (aeval (Punctured.slopeClass torusOr ℂ ξ (0, 1)) (P i₂)) := by
    have hc := (Punctured.commute_chebyshev_slopeClass (o' := torusOr) hp ξ hN hξ hξ2
      (u := (1, 0)) (v := (0, 1)) (by norm_num)).1
    induction P i₂ using Polynomial.induction_on' with
    | add p q hp hq => simpa using hp.add_right hq
    | monomial k r =>
      rw [aeval_monomial]
      exact (Algebra.commute_algebraMap_right r _).mul_right (hc.pow_right k)
  have hupd : Function.update (Function.update P i₁ (Chebyshev.C ℂ N)) i₂ (P i₂) =
      Function.update P i₁ (Chebyshev.C ℂ N) :=
    Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hne)])
  have h1 := hΛ (Chebyshev.C ℂ N) (P i₂)
  have h2 := hΛ' b' h' (Chebyshev.C ℂ N) (P i₂)
  rw [hupd] at h1 h2
  rw [← h1, ← h2, hcomm.eq]

end Skein.KCF
