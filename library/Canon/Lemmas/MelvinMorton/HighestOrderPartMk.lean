/-
The highest order part of a family of power series whose coefficients are polynomials in the
colour: it is the series of the top coefficients.
-/
import Canon.MelvinMorton.HighestOrderPart
import Canon.Lemmas.MelvinMorton.HighestOrderPart

/-!
# The highest order part as the series of top coefficients

If the coefficient of `hⁿ` in `J k`, divided by `k`, is `∑_{j ≤ n} b n j k^j` for every `k ≥ 1` and
every `n`, then `MelvinMorton.familyHighestOrderPart J` is the series `∑ b n n hⁿ`. The numbers
`b n n` are determined by the family, so the choice made in the definition of the highest order
part does not matter. For the coloured Jones polynomials of a braid word this computes
`MelvinMorton.highestOrderPart`.
-/

namespace MelvinMorton

open Finset PowerSeries

/-- The coefficient of `hⁿ` of the highest order part is the top coefficient of any polynomial
expression in the colour for the coefficients of `hⁿ` divided by the colour. -/
theorem coeff_familyHighestOrderPart {J : ℕ → PowerSeries ℚ} {n : ℕ} {b : ℕ → ℚ}
    (hb : ∀ k : ℕ, 1 ≤ k →
      coeff n (J k) / k = ∑ j ∈ range (n + 1), b j * (k : ℚ) ^ j) :
    coeff n (familyHighestOrderPart J) = b n := by
  classical
  have h : ∃ b : ℕ → ℚ, ∀ k : ℕ, 1 ≤ k →
      coeff n (J k) / k = ∑ j ∈ range (n + 1), b j * (k : ℚ) ^ j := ⟨b, hb⟩
  rw [familyHighestOrderPart, coeff_mk, dif_pos h]
  exact eq_of_sum_range_mul_pow_eq n _ b
    (fun k hk => (h.choose_spec k hk).symm.trans (hb k hk)) n le_rfl

/-- The highest order part of a family whose coefficients are given by numbers `b n j` is the
series `∑ b n n hⁿ`. -/
theorem familyHighestOrderPart_eq_mk {J : ℕ → PowerSeries ℚ} {b : ℕ → ℕ → ℚ}
    (hb : ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
      coeff n (J k) / k = ∑ j ∈ range (n + 1), b n j * (k : ℚ) ^ j) :
    familyHighestOrderPart J = PowerSeries.mk fun n => b n n := by
  ext n
  rw [coeff_mk]
  exact coeff_familyHighestOrderPart fun k hk => hb k hk n

/-- The highest order part of the coloured Jones polynomial of a braid word is the series
`∑ b n n hⁿ`, whenever the coefficient of `hⁿ` in the polynomial of the colour `k`, expanded at
`T = e^{-h/4}` and divided by `k`, is `∑_{j ≤ n} b n j k^j` for all `k ≥ 1` and all `n`. -/
theorem highestOrderPart_eq_mk {m : ℕ} {w : List (Fin (m - 1) × Bool)} {b : ℕ → ℕ → ℚ}
    (hb : ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
      coeff n (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m w)) / k =
        ∑ j ∈ range (n + 1), b n j * (k : ℚ) ^ j) :
    highestOrderPart m w = PowerSeries.mk fun n => b n n :=
  familyHighestOrderPart_eq_mk hb

end MelvinMorton
