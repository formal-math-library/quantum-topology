/-
Box sums of Laurent polynomials in `q` against a diagonal quadratic character.
-/
import Canon.Lemmas.WRT.OhtsukiCongruence.PolynomialExpansion

/-!
# Box sums of Laurent polynomials

A family of Laurent polynomials in `q`, one at each point of `ℤ ^ σ`, whose expansions at
`q = exp ħ` times `q ^ (-∑ (f j a j ^ 2 + e j a j))` are the values of one series of polynomials
gives box sums congruent at all large primes to the formal moments of that series.

## Main results

* `CyclotomicAdic.exists_isCongr_boxSum_laurent`
-/

noncomputable section

open Finset OhtsukiGauss OhtsukiLaplace FormalGauss

namespace CyclotomicAdic

/-- The character at an integer is that power of the root. -/
theorem character_intCast {p : ℕ} [Fact p.Prime] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (u : ℂˣ)
    (hu : (u : ℂ) = ζ) (z : ℤ) : character hζ (z : ZMod p) = ((u ^ z : ℂˣ) : ℂ) := by
  rw [← zsmul_one z, AddChar.map_zsmul_eq_zpow, character_apply, ZMod.val_one, pow_one,
    Units.val_zpow_eq_zpow_val, hu]

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **The box congruence of a family of Laurent polynomials.** -/
theorem exists_isCongr_boxSum_laurent (f e : σ → ℤ) (hf : ∀ j, f j ≠ 0)
    {φ : LaurentPolynomial ℤ →+* PowerSeries ℚ}
    (hφ : ∀ k : ℤ, φ (LaurentPolynomial.T k) = PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ))
    (P : (σ → ℤ) → LaurentPolynomial ℤ) (R : PowerSeries (MvPolynomial σ ℚ)) (K : ℕ)
    (hR : IsSummable (PowerSeries.map MvPolynomial.C ((PowerSeries.exp ℚ - 1) ^ K) * R))
    (hval : ∀ a : σ → ℤ, PowerSeries.map (MvPolynomial.eval fun j => (a j : ℚ)) R =
      φ (LaurentPolynomial.T (-∑ j, (f j * a j ^ 2 + e j * a j)) * P a)) :
    ∃ F : PowerSeries ℚ,
      toHbar F = moments (fun j => -1 / (2 * (f j : ℚ))) (expLinear (fun j => (e j : ℚ)) *
        (PowerSeries.map MvPolynomial.C ((PowerSeries.exp ℚ - 1) ^ K) * R)) ∧
      ∀ N, ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ < p → ∀ (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p)
        (u : ℂˣ), (u : ℂ) = ζ → IsCongr p ζ N F ((ζ - 1) ^ K * boxSum hζ f e fun a =>
          character hζ ((-∑ j, (f j * a j ^ 2 + e j * a j) : ℤ) : ZMod p) *
            LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u (P a)) := by
  set Q := PowerSeries.map MvPolynomial.C ((PowerSeries.exp ℚ - 1) ^ K) * R
  obtain ⟨F, hF, hbox⟩ :=
    exists_isCongr_boxSum f e hf (fromHbarPolynomial Q) (isSummable_fromHbarPolynomial hR)
  rw [toHbarPolynomial_fromHbarPolynomial] at hF
  refine ⟨F, hF, fun N => ?_⟩
  obtain ⟨P₀, hP₀⟩ := hbox N
  refine ⟨P₀, fun p _ hp ζ hζ u hu => ?_⟩
  let ψ : LaurentPolynomial ℤ →+* ℂ := LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u
  have hψ : ∀ k : ℤ, ψ (LaurentPolynomial.T k) = ζ ^ k := fun k => by
    rw [← hu, ← Units.val_zpow_eq_zpow_val]
    exact LaurentPolynomial.eval₂_T _ _ k
  have h := hP₀ p hp ζ hζ
    (fun a => (ζ - 1) ^ K *
      ψ (LaurentPolynomial.T (-∑ j, (f j * a j ^ 2 + e j * a j)) * P a)) fun a _ n => by
    have h := hval fun j => (a j : ℤ)
    simp only [Int.cast_natCast] at h
    exact isCongr_eval_of_laurent hζ hφ hψ h K n
  convert h using 1
  rw [boxSum, boxSum, ← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simp only [map_mul, hψ, character_intCast hζ u hu, Units.val_zpow_eq_zpow_val, hu, ψ]
  ring

end CyclotomicAdic

end
