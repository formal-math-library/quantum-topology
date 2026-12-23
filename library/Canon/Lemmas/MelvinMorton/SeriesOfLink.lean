/-
The Melvin–Morton series of a knot from its coloured Jones polynomials.
-/
import Canon.Lemmas.ColoredJones.OfLink
import Canon.Lemmas.MelvinMorton.KnotSeries

/-!
# The Melvin–Morton series without braid words

The coefficients of the coloured Jones polynomials of a knot at `q = e^h` are polynomials in the
colour.  Their top coefficients form the Melvin–Morton series of the knot.

## Main results

* `MelvinMorton.coeff_ofLink_div_eq_sum_expansionCoeff`: the polynomials in the colour.
* `MelvinMorton.series_eq_iff`: the series is that of the top coefficients.
-/

open scoped Manifold
open Finset PowerSeries LaurentPolynomial QuantumGroup

namespace MelvinMorton

variable (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)

/-- Let `[k] J_k(K; q)` be the coloured Jones polynomial of a knot with the value `[k]` on the
unknot.  The coefficient of `hⁿ` at `q = e^h`, divided by the colour `k`, is a polynomial in `k` of
degree at most `n` with the coefficients `MelvinMorton.expansionCoeff K n j`. -/
theorem coeff_ofLink_div_eq_sum_expansionCoeff (n k : ℕ) (hk : 1 ≤ k) :
    coeff n (expExpansion (1 / 4) (qInt ColoredJones.v k * ColoredJones.ofLink K.toSphere k)) / k =
      ∑ j ∈ range (n + 1), expansionCoeff K n j * (k : ℚ) ^ j := by
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K
  have hm := Nat.one_le_iff_ne_zero.1 (ColoredJones.one_le_of_isClosure hw)
  rw [← coeff_unnormalized_div_eq_sum_expansionCoeff hw n k hk,
    ColoredJones.unnormalized_of_ne_zero k hm, neg_div, ← expExpansion_invert_eq, map_mul invert,
    ColoredJones.invert_qInt, ColoredJones.ofLink_eq_invert_normalized hw (.refl _)]

variable {K}

/-- **The Melvin–Morton series is the highest order part of the coloured Jones polynomial.**  It is
the series `∑ b_{n,n} hⁿ` if the coefficient of `hⁿ` in `[k] J_k(K; e^h)`, divided by `k`, is
`∑ b_{n,j} k^j`, the sum over `j ≤ n`, for all colours `k`. -/
theorem series_eq_iff {f : PowerSeries ℚ} :
    series K = f ↔ ∃ b : ℕ → ℕ → ℚ, (∀ n k : ℕ, 1 ≤ k →
      coeff n (expExpansion (1 / 4)
          (qInt ColoredJones.v k * ColoredJones.ofLink K.toSphere k)) / k =
        ∑ j ∈ range (n + 1), b n j * (k : ℚ) ^ j) ∧ ∀ n, coeff n f = b n n := by
  constructor
  · rintro rfl
    exact ⟨expansionCoeff K, coeff_ofLink_div_eq_sum_expansionCoeff K, fun n => coeff_mk n _⟩
  · rintro ⟨b, hb, hf⟩
    ext n
    rw [hf, series, coeff_mk]
    exact eq_of_sum_range_mul_pow_eq n _ _ (fun k hk =>
      (coeff_ofLink_div_eq_sum_expansionCoeff K n k hk).symm.trans (hb n k hk)) n le_rfl

end MelvinMorton
