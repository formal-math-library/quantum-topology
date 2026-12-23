import Canon.MelvinMorton.AlexanderConway
import Canon.Lemmas.Burau.Conway
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion

/-!
# The Alexander–Conway power series of a closed braid

For a braid whose closure is a knot, the Alexander–Conway power series is
`h / (e^{h/2} - e^{-h/2})` times the expansion of the Alexander polynomial of the braid at
`t = e^h`.

## Main definitions

* `MelvinMorton.expHalfSubDivX`: the series `(e^{h/2} - e^{-h/2}) / h`.

## Main statements

* `MelvinMorton.expHalfSubDivX_mul_hDivExpHalfSub`: `(e^{h/2} - e^{-h/2}) / h` and
  `h / (e^{h/2} - e^{-h/2})` are inverse to each other.
* `MelvinMorton.alexanderConwaySeries_eq_of_even`: the Alexander–Conway power series in terms
  of `Δ(e^h)`, for a braid whose number of strands minus one has the parity of its exponent
  sum.
* `MelvinMorton.alexanderConwaySeries_eq_of_isClosure`: the same for a braid word whose closure
  is a knot.
* `MelvinMorton.rescale_neg_one_alexanderConwaySeries_of_isClosure`: the Alexander–Conway power
  series of a braid word whose closure is a knot is even.
-/

open scoped Manifold

namespace MelvinMorton

open PowerSeries

/-- The power series `(e^{h/2} - e^{-h/2}) / h = 1 + h²/24 + …` of `ℚ⟦h⟧`: the series of the
shifted coefficients of `e^{h/2} - e^{-h/2}`. -/
noncomputable def expHalfSubDivX : PowerSeries ℚ :=
  PowerSeries.mk fun n => coeff (n + 1) expHalfSub

/-- `e^{h/2} - e^{-h/2}` as a difference of the unit `e^{h/2}` and its inverse. -/
theorem expHalfSub_eq_expUnit_sub :
    expHalfSub = ((expUnitB (1 / 2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) -
      (((expUnitB (1 / 2))⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  rw [coe_expUnit, coe_inv_expUnit, expHalfSub, neg_div]

/-- The constant coefficient of `e^{h/2} - e^{-h/2}` vanishes. -/
theorem constantCoeff_expHalfSub : constantCoeff expHalfSub = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, expHalfSub, map_sub, coeff_rescale, coeff_rescale]
  simp

/-- `e^{h/2} - e^{-h/2}` is `h` times `(e^{h/2} - e^{-h/2}) / h`. -/
theorem X_mul_expHalfSubDivX : X * expHalfSubDivX = expHalfSub := by
  conv_rhs => rw [eq_X_mul_shift_add_const expHalfSub]
  rw [constantCoeff_expHalfSub, map_zero, add_zero, expHalfSubDivX]

/-- The constant coefficient of `(e^{h/2} - e^{-h/2}) / h` is `1`. -/
theorem constantCoeff_expHalfSubDivX : constantCoeff expHalfSubDivX = 1 := by
  rw [expHalfSubDivX, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, expHalfSub, map_sub,
    coeff_rescale, coeff_rescale, coeff_exp]
  norm_num

/-- `(e^{h/2} - e^{-h/2}) / h` and `h / (e^{h/2} - e^{-h/2})` are inverse to each other. -/
theorem expHalfSubDivX_mul_hDivExpHalfSub : expHalfSubDivX * hDivExpHalfSub = 1 := by
  have h : constantCoeff expHalfSubDivX ≠ 0 := by
    rw [constantCoeff_expHalfSubDivX]
    exact one_ne_zero
  exact PowerSeries.mul_inv_cancel expHalfSubDivX h

/-- The constant coefficient of `h / (e^{h/2} - e^{-h/2})` is `1`. -/
theorem constantCoeff_hDivExpHalfSub : constantCoeff hDivExpHalfSub = 1 := by
  have h := congrArg constantCoeff expHalfSubDivX_mul_hDivExpHalfSub
  rwa [map_mul, constantCoeff_expHalfSubDivX, one_mul, map_one] at h

/-- `(e^{h/2} - e^{-h/2}) / h` is an even series. -/
theorem rescale_neg_one_expHalfSubDivX : rescale (-1 : ℚ) expHalfSubDivX = expHalfSubDivX := by
  ext n
  rw [coeff_rescale, expHalfSubDivX, coeff_mk, expHalfSub, map_sub, coeff_rescale,
    coeff_rescale, coeff_exp]
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow, one_mul]
  · have h1 : Even (n + 1) := hn.add_one
    rw [hn.neg_one_pow, show (-1 / 2 : ℚ) = -(1 / 2) by norm_num, h1.neg_pow]
    ring

/-- `h / (e^{h/2} - e^{-h/2})` is an even series. -/
theorem rescale_neg_one_hDivExpHalfSub : rescale (-1 : ℚ) hDivExpHalfSub = hDivExpHalfSub := by
  have h1 := congrArg (rescale (-1 : ℚ)) expHalfSubDivX_mul_hDivExpHalfSub
  rw [map_mul, map_one, rescale_neg_one_expHalfSubDivX] at h1
  calc rescale (-1 : ℚ) hDivExpHalfSub
      = (expHalfSubDivX * hDivExpHalfSub) * rescale (-1 : ℚ) hDivExpHalfSub := by
        rw [expHalfSubDivX_mul_hDivExpHalfSub, one_mul]
    _ = hDivExpHalfSub * (expHalfSubDivX * rescale (-1 : ℚ) hDivExpHalfSub) := by ring
    _ = hDivExpHalfSub := by rw [h1, mul_one]

/-- Rescaling `h` to `c h` in `e^{h/2} - e^{-h/2}` gives `e^{c h/2} - e^{-c h/2}`. -/
theorem rescale_expHalfSub (c : ℚ) :
    rescale c expHalfSub = ((expUnitB (c / 2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) -
      (((expUnitB (c / 2))⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  rw [coe_expUnit, coe_inv_expUnit, expHalfSub, map_sub, rescale_rescale, rescale_rescale]
  congr 3 <;> ring

/-- The expansion at `T = e^{h/2}` of `T - T⁻¹` is `e^{h/2} - e^{-h/2}`. -/
theorem expExpansion_T_sub_T_neg :
    LaurentPolynomial.expExpansion (1 / 2)
        (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) =
      expHalfSub := by
  rw [map_sub, LaurentPolynomial.expExpansion_T_eq_expUnit,
    LaurentPolynomial.expExpansion_T_eq_expUnit, expHalfSub_eq_expUnit_sub, ← expUnit_neg]
  congr 3 <;> norm_num

/-- The Alexander–Conway power series of the closure of a braid whose number of strands minus
one has the parity of its exponent sum is `h / (e^{h/2} - e^{-h/2})` times `Δ(e^h)`, where `Δ`
is the Alexander polynomial of the braid. -/
theorem alexanderConwaySeries_eq_of_even {m : ℕ} [NeZero m] (β : Braid.BraidGroup m)
    (he : Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β))) :
    alexanderConwaySeries β =
      hDivExpHalfSub * LaurentPolynomial.expExpansion 1 (Burau.alexander β) := by
  have h1 := congrArg (LaurentPolynomial.expExpansion (1 / 2))
    (Burau.aeval_conwayPolynomial_of_even β he)
  rw [LaurentPolynomial.expExpansion_mapDomain_mul, Polynomial.aeval_def, Polynomial.hom_eval₂,
    expExpansion_T_sub_T_neg] at h1
  have h2 : (LaurentPolynomial.expExpansion (1 / 2)).comp
      (algebraMap ℤ (LaurentPolynomial ℤ)) = Int.castRingHom (PowerSeries ℚ) :=
    RingHom.ext_int _ _
  have h3 : ((2 : ℤ) : ℚ) * (1 / 2) = 1 := by norm_num
  rw [h2, h3] at h1
  rw [alexanderConwaySeries, h1]

/-- The Alexander–Conway power series of a braid word whose closure is a knot is
`h / (e^{h/2} - e^{-h/2})` times `Δ(e^h)`, where `Δ` is the Alexander polynomial of the
braid. -/
theorem alexanderConwaySeries_eq_of_isClosure {m : ℕ} [NeZero m] (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w)) =
      hDivExpHalfSub * LaurentPolynomial.expExpansion 1
        (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) := by
  obtain ⟨hm, hcyc⟩ := ColoredJones.isCycleOn_of_isClosure w K h
  apply alexanderConwaySeries_eq_of_even
  rw [Burau.toAdd_exponentSum_mk_eq_wordExponent, Nat.cast_pred hm]
  exact ColoredJones.even_of_isCycleOn hm w hcyc

/-- The Alexander–Conway power series of a braid word whose closure is a knot is even: it does
not change when `h` is replaced by `-h`. -/
theorem rescale_neg_one_alexanderConwaySeries_of_isClosure {m : ℕ} [NeZero m]
    (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    rescale (-1 : ℚ) (alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) =
      alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w)) := by
  rw [alexanderConwaySeries_eq_of_isClosure w K h, map_mul, rescale_neg_one_hDivExpHalfSub,
    LaurentPolynomial.rescale_expExpansion, mul_one,
    ← LaurentPolynomial.expExpansion_invert_eq, Burau.invert_alexander_of_isClosure w K h]

end MelvinMorton
