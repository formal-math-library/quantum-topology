import Canon.ColoredJones.OfLink
import Canon.Lemmas.ColoredJones.OfLink
import Canon.Lemmas.ColoredJones.BraidPresentation
import Canon.Lemmas.ColoredJones.TorusKnotLimit
import Canon.Lemmas.ColoredJones.FramedNormalizedTrefoil
import Canon.Lemmas.MelvinMorton.KnotExpansion
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion

/-!
# The expansion of the coloured Jones polynomial of a knot at `T = e^{c h}`

The coloured Jones polynomial `ColoredJones.ofLink` of a knot of `ℝ³`, read in the 3-sphere, is a
Laurent polynomial in `T`. This file expands it into a power series in `h` at `T = e^{c h}`: for a
knot presented by a braid word, for the unknot and for the right-handed trefoil with the colour
`2`, whose polynomial is the Jones polynomial `t + t³ - t⁴` at `t = T⁻⁴`.

## Main statements

* `ColoredJones.expExpansion_ofLink_toSphere`: the expansion of the polynomial of a knot is the
  expansion at `T = e^{-c h}` of the polynomial of a braid word that presents the knot.
* `ColoredJones.coeff_expExpansion_ofLink_unknot`,
  `ColoredJones.coeff_expExpansion_ofLink_rightTrefoil_two`: the coefficients for the unknot and
  for the right-handed trefoil with the colour `2`.
* `LaurentPolynomial.expExpansion_eval₂_T`: replacing `T` by `Tᵏ` before the expansion at
  `T = e^{c h}` gives the expansion at `T = e^{k c h}`.
-/

open scoped Manifold

namespace LaurentPolynomial

/-- Replacing the variable `T` of an integer Laurent polynomial by `Tᵏ` and expanding at
`T = e^{c h}` is expanding the polynomial at `T = e^{k c h}`. -/
theorem expExpansion_eval₂_T (c : ℚ) (k : ℤ) (p : LaurentPolynomial ℤ) :
    expExpansion c (eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) (isUnit_T (R := ℤ) k).unit p) =
      expExpansion (k * c) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T j a =>
    have h0 : ∀ n : ℕ, ((isUnit_T (R := ℤ) k).unit ^ n : (LaurentPolynomial ℤ)ˣ) =
        (isUnit_T (R := ℤ) (k * n)).unit := by
      intro n
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, IsUnit.unit_spec, T_pow, mul_comm]
    have h1 : ((isUnit_T (R := ℤ) k).unit ^ j : (LaurentPolynomial ℤ)ˣ) =
        (isUnit_T (R := ℤ) (k * j)).unit := by
      obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
      · rw [zpow_natCast, h0]
      · rw [zpow_neg, zpow_natCast, h0]
        apply inv_eq_of_mul_eq_one_right
        apply Units.ext
        rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, ← T_add, Units.val_one, mul_neg,
          add_neg_cancel, T_zero]
    rw [map_mul, eval₂_C, eval₂_T, h1, IsUnit.unit_spec, map_mul, expExpansion_T_eq_expUnit,
      expExpansion_C_mul_T_eq]
    have h2 : expExpansion c (Int.castRingHom (LaurentPolynomial ℤ) a) = (a : PowerSeries ℚ) := by
      rw [eq_intCast, map_intCast]
    rw [h2]
    congr 3
    push_cast
    ring

end LaurentPolynomial

namespace ColoredJones

open LaurentPolynomial PowerSeries

/-- The expansion at `T = e^{c h}` of the coloured Jones polynomial of a knot of `ℝ³`, read in
the 3-sphere, is the expansion at `T = e^{-c h}` of the normalised polynomial of every braid word
whose braid has the knot as a closure. -/
theorem expExpansion_ofLink_toSphere
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {m : ℕ}
    {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) (N : ℕ) (c : ℚ) :
    expExpansion c (ofLink K.toSphere N) = expExpansion (-c) (normalized N m w) := by
  rw [ofLink_eq_invert_normalized (k := 0) h (Knot.Link.IsotopicB.refl _) N,
    expExpansion_invert_eq]

/-- The coloured Jones polynomial of the unknot is `1`: its expansion has the constant term `1`
and no other term. -/
theorem coeff_expExpansion_ofLink_unknot (c : ℚ) (N : ℕ) (hN : 1 ≤ N) (n : ℕ) :
    coeff n (expExpansion c (ofLink Knot.unknot.toSphere N)) = if n = 0 then 1 else 0 := by
  rw [expExpansion_ofLink_toSphere isClosure_mk_nil_unknot, normalized_one_nil N hN, map_one,
    coeff_one]

/-- For the colour `1` the expansion of the polynomial of every knot is `1`. -/
theorem coeff_expExpansion_ofLink_colour_one (c : ℚ)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) :
    coeff n (expExpansion c (ofLink K.toSphere 1)) = if n = 0 then 1 else 0 := by
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk K
  rw [expExpansion_ofLink_toSphere hw, normalized_colour_one, map_one, coeff_one]

/-- The polynomial of the word `σ₀³` for the colour `2` is `T⁴ + T¹² - T¹⁶`. -/
theorem normalized_two_rightTrefoil :
    normalized 2 2 [((0 : Fin (2 - 1)), true), (0, true), (0, true)] = T 4 + T 12 - T 16 := by
  rw [normalized_rightTrefoil_eq_sum_one_sub]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, zero_add]
  norm_num
  have h1 : (T 8 : LaurentPolynomial ℤ) * T 4 = T 12 := by
    rw [← T_add]
    norm_num
  have h2 : (T 4 : LaurentPolynomial ℤ) * T 12 = T 16 := by
    rw [← T_add]
    norm_num
  linear_combination (1 - T 4 : LaurentPolynomial ℤ) * h1 - h2

/-- The coefficients of the expansion at `T = e^{c h}` of the coloured Jones polynomial of the
right-handed trefoil for the colour `2`, the polynomial `T⁻⁴ + T⁻¹² - T⁻¹⁶`. -/
theorem coeff_expExpansion_ofLink_rightTrefoil_two (c : ℚ) (n : ℕ) :
    coeff n (expExpansion c (ofLink Knot.rightTrefoil.toSphere 2)) =
      ((-4 * c) ^ n + (-12 * c) ^ n - (-16 * c) ^ n) / (n.factorial : ℚ) := by
  rw [expExpansion_ofLink_toSphere isClosure_mk_cube_rightTrefoil, normalized_two_rightTrefoil]
  simp only [map_add, map_sub, expExpansion_T_eq_expUnit, coeff_coe_expUnit]
  push_cast
  ring

end ColoredJones
