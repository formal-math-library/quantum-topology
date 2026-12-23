import Canon.MelvinMorton.Knot
import Canon.Lemmas.MelvinMorton.KnotCoefficients
import Canon.Lemmas.MelvinMorton.HighestOrderPartMk
import Canon.Lemmas.MelvinMorton.AlexanderConway
import Canon.Lemmas.MelvinMorton.ClosureValue
import Canon.Lemmas.MelvinMorton.SymbolCore

/-!
# The Melvin–Morton series of a knot and its symbol

Properties of the series `MelvinMorton.series K` of a knot `K` in `ℝ³` that are used to find the
symbols of its coefficients.

## Main statements

* `MelvinMorton.series_eq_highestOrderPart`: the series of a knot is the highest order part of
  the coloured Jones polynomial of every braid word of the knot.
* `MelvinMorton.coeff_zero_series`, `MelvinMorton.rescale_neg_one_series`: the series begins
  with `1` and is even.
* `MelvinMorton.isSymbolAt_coeff_series`: the value of the symbol of its coefficient of `hⁿ` at
  a chord diagram with `n` chords.
-/

open scoped Manifold

namespace MelvinMorton

open Finset PowerSeries

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- For a braid word whose braid has the knot `K` as a closure and every colour `k ≥ 1`, the
coefficient of `hⁿ` in the coloured Jones polynomial at `T = e^{-h/4}`, divided by `k`, is the
polynomial in `k` with the coefficients `MelvinMorton.expansionCoeff K n j`. -/
theorem coeff_unnormalized_div_eq_sum_expansionCoeff {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) (n k : ℕ) (hk : 1 ≤ k) :
    coeff n (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m w)) / k =
      ∑ j ∈ range (n + 1), expansionCoeff K n j * (k : ℚ) ^ j := by
  have hex := existsUnique_coeff_of_knot (-1 / 4) K n
  have he : expansionCoeff K n = hex.choose := by
    funext j
    rw [expansionCoeff, dif_pos hex]
  rw [he]
  exact hex.choose_spec.1.2 m w h k hk

/-- The Melvin–Morton series of a knot is the highest order part of the coloured Jones polynomial
of every braid word whose braid has the knot as a closure. -/
theorem series_eq_highestOrderPart {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    series K = highestOrderPart m w :=
  (highestOrderPart_eq_mk fun k hk n =>
    coeff_unnormalized_div_eq_sum_expansionCoeff h n k hk).symm

/-- The Melvin–Morton series of every knot begins with `1`: for the colour `1` the coloured
Jones polynomial is `1`. -/
theorem coeff_zero_series
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    coeff 0 (series K) = 1 := by
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K
  have hm : m ≠ 0 := Nat.one_le_iff_ne_zero.1 (ColoredJones.one_le_of_isClosure hw)
  have h1 := coeff_unnormalized_div_eq_sum_expansionCoeff hw 0 1 le_rfl
  rw [unnormalized_colour_one hm, map_one, coeff_one] at h1
  rw [series, coeff_mk]
  simpa using h1.symm

/-- The Melvin–Morton series of a knot is even: it is inverse to the Alexander–Conway power
series of a braid of the knot, which is even. -/
theorem rescale_neg_one_series
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    rescale (-1 : ℚ) (series K) = series K := by
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K
  have : NeZero m := ⟨Nat.one_le_iff_ne_zero.1 (ColoredJones.one_le_of_isClosure hw)⟩
  have hprod : series K * alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w)) = 1 := by
    rw [series_eq_highestOrderPart hw, highestOrderPart_mul_alexanderConwaySeries hw]
  have h1 := congrArg (rescale (-1 : ℚ)) hprod
  rw [map_mul, map_one, rescale_neg_one_alexanderConwaySeries_of_isClosure w K hw] at h1
  calc rescale (-1 : ℚ) (series K)
      = rescale (-1 : ℚ) (series K) *
          (series K * alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) := by
        rw [hprod, mul_one]
    _ = rescale (-1 : ℚ) (series K) *
          alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w)) * series K := by ring
    _ = series K := by rw [h1, one_mul]

/-- The Melvin–Morton series of a knot has no odd terms. -/
theorem coeff_series_of_odd
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {n : ℕ}
    (hn : Odd n) : coeff n (series K) = 0 := by
  have h := congrArg (coeff n) (rescale_neg_one_series K)
  rw [coeff_rescale, hn.neg_one_pow] at h
  linarith

/-- The symbol of the coefficient of `hⁿ` of the Melvin–Morton series at a chord diagram `D`
with `n` chords: the value on the closed diagram of `D` of the inverse, for the convolution
product, of the state sum `Jacobi.conwayWeight` of the Alexander–Conway weight system. -/
theorem isSymbolAt_coeff_series (D : ChordDiagram.OnCircles 1) :
    Vassiliev.IsSymbolAt (fun K => coeff D.order (series K)) D
      (Jacobi.convInverse (Jacobi.conwayWeight ℚ)
        (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram D))) :=
  isSymbolAt_convInverse_conwayWeight
    (A := Braid.closureValue alexanderConwaySeriesOfWord)
    (fun _ _ _ _ h => closureValue_alexanderConwaySeries h)
    (fun _ _ _ h => series_eq_highestOrderPart h) D

end MelvinMorton
