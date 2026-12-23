/-
The triply graded homology of the two trefoils.
-/
import Canon.Lemmas.Soergel.EulerHomfly

/-!
# Triply graded homology tells the two trefoils apart

If the triply graded homologies of two complexes of bimodules agree up to a shift of the three
gradings, then their Euler characteristics agree up to a sign and powers of `a` and `q`.  This is
not so for the braid words `σ₁³` and `σ₁⁻³`, whose closures are the right-handed and the left-handed
trefoil.

## Main results

* `Soergel.eulerCharacteristic_eq_mul_of_finrank_eq`: the Euler characteristic under a shift.
* `Soergel.not_exists_shift_HHH_trefoil`: the homologies of the two trefoils.
-/

namespace Soergel

open Braid LaurentPolynomial Module

/-- If the ranks of the triply graded homology of two complexes agree up to a shift of the three
degrees, then the coefficients of their Euler characteristics agree up to a shift, a sign and a
power of `a`. -/
private theorem eulerCoeff_eq_mul_of_finrank_eq {k : Type} [CommRing k] {n : ℕ}
    (M N : BimoduleComplex k n) (w w' di dp db : ℤ)
    (h : ∀ i p b : ℤ, finrank k (tripleHomology M i p b) =
      finrank k (tripleHomology N (i + di) (p + dp) (b + db))) (m : ℤ) :
    eulerCoeff M w m = (((di + db).negOnePow : ℤ) • (T (w' - w - 2 * di) : LaurentPolynomial ℤ)) *
      eulerCoeff N w' (m + dp) := by
  unfold eulerCoeff
  rw [← smul_eq_mul, smul_finsum]
  refine Eq.trans (finsum_congr fun x => ?_)
    (finsum_comp_equiv ((Equiv.addRight di).prodCongr (Equiv.addRight db)))
  change _ = _ • (((x.1 + di + (x.2 + db)).negOnePow : ℤ) *
    (finrank k (tripleHomology N (x.1 + di) (m + dp - n) (x.2 + db)) : ℤ)) •
      (T (2 * (x.1 + di) - n - w') : LaurentPolynomial ℤ)
  rw [h, show m - (n : ℤ) + dp = m + dp - n by ring, smul_eq_mul, smul_mul_smul_comm, ← T_add,
    ← mul_assoc, ← Units.val_mul, ← Int.negOnePow_add,
    show di + db + (x.1 + di + (x.2 + db)) = x.1 + x.2 + (di + db + (di + db)) by ring,
    Int.negOnePow_add _ (di + db + (di + db)), Int.negOnePow_even (di + db + (di + db)) ⟨_, rfl⟩,
    mul_one, show w' - w - 2 * di + (2 * (x.1 + di) - n - w') = 2 * x.1 - n - w by ring]

/-- If the ranks of the triply graded homology of two complexes agree up to a shift of the three
degrees, then their Euler characteristics agree up to a sign and powers of `a` and `q`. -/
theorem eulerCharacteristic_eq_mul_of_finrank_eq {k : Type} [CommRing k] {n : ℕ}
    (M N : BimoduleComplex k n) (w w' di dp db : ℤ)
    (h : ∀ i p b : ℤ, finrank k (tripleHomology M i p b) =
      finrank k (tripleHomology N (i + di) (p + dp) (b + db))) :
    eulerCharacteristic M w = HahnSeries.single (-dp)
      (((di + db).negOnePow : ℤ) • (T (w' - w - 2 * di) : LaurentPolynomial ℤ)) *
        eulerCharacteristic N w' := by
  have hc := eulerCoeff_eq_mul_of_finrank_eq M N w w' di dp db h
  have hs : BddBelow (Function.support (eulerCoeff N w')) ↔
      BddBelow (Function.support (eulerCoeff M w)) := by
    rw [← (OrderIso.addRight dp).bddBelow_preimage]
    congr! 1
    ext m
    simp [hc, (isUnit_T _).ne_zero]
  unfold eulerCharacteristic
  by_cases hb : BddBelow (Function.support (eulerCoeff M w))
  · rw [dif_pos hb, dif_pos (hs.2 hb)]
    ext m : 2
    rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_ofSuppBddBelow,
      HahnSeries.coeff_ofSuppBddBelow, hc, sub_neg_eq_add]
  · rw [dif_neg hb, dif_neg (hb ∘ hs.1), mul_zero]

/-- The normalised Euler characteristics `χ` of the triply graded homology of the braids `σ₁³` and
`σ₁⁻³`: the products `(q - q⁻¹) χ` are `a⁻² (a - a⁻¹) (q² + q⁻² - a⁻²)` and
`a² (a - a⁻¹) (q² + q⁻² - a²)`. -/
private theorem braidEuler_cube :
    (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) *
        braidEuler ⟨2, BraidGroup.σ 0 * BraidGroup.σ 0 * BraidGroup.σ 0⟩ =
      HahnSeries.C (T (-2) * (T 1 - T (-1))) *
        (HahnSeries.single 2 1 + HahnSeries.single (-2) 1 - HahnSeries.C (T (-2))) ∧
    (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) *
        braidEuler ⟨2, (BraidGroup.σ 0)⁻¹ * (BraidGroup.σ 0)⁻¹ * (BraidGroup.σ 0)⁻¹⟩ =
      HahnSeries.C (T 2 * (T 1 - T (-1))) *
        (HahnSeries.single 2 1 + HahnSeries.single (-2) 1 - HahnSeries.C (T 2)) := by
  let g : BraidGroup 2 := BraidGroup.σ 0
  have h0 := braidEuler_skein 2 1 1 0
  have h1 := braidEuler_skein 2 g 1 0
  have h2 := braidEuler_skein 2 (g * g) 1 0
  have h1' := braidEuler_skein 2 g⁻¹ 1 0
  have h2' := braidEuler_skein 2 (g⁻¹ * g⁻¹) 1 0
  simp only [mul_one, one_mul] at h0 h1 h2 h1' h2'
  rw [mul_inv_cancel] at h1
  rw [mul_inv_cancel_right] at h2
  rw [inv_mul_cancel] at h1'
  rw [inv_mul_cancel_right] at h2'
  have hu := braidEuler_one
  have hp : braidEuler ⟨2, g⟩ = braidEuler ⟨1, 1⟩ := by
    have := braidEuler_eq_of_markovEquiv (MarkovEquiv.stab (n := 0) 1)
    rw [map_one, one_mul] at this
    exact this.symm
  have hn : braidEuler ⟨2, g⁻¹⟩ = braidEuler ⟨1, 1⟩ := by
    have := braidEuler_eq_of_markovEquiv (MarkovEquiv.stab_inv (n := 0) 1)
    rw [map_one, one_mul] at this
    exact this.symm
  change _ * braidEuler ⟨2, g⟩ - _ * braidEuler ⟨2, g⁻¹⟩ = _ at h0
  change _ * braidEuler ⟨2, g * g⟩ - _ = _ at h1
  change _ * braidEuler ⟨2, g * g * g⟩ - _ * braidEuler ⟨2, g⟩ = _ at h2
  change _ - _ * braidEuler ⟨2, g⁻¹ * g⁻¹⟩ = _ at h1'
  change _ * braidEuler ⟨2, g⁻¹⟩ - _ * braidEuler ⟨2, g⁻¹ * g⁻¹ * g⁻¹⟩ = _ at h2'
  change _ * braidEuler ⟨2, g * g * g⟩ = _ ∧ _ * braidEuler ⟨2, g⁻¹ * g⁻¹ * g⁻¹⟩ = _
  rw [hp, hn] at h0
  rw [hp] at h1 h2
  rw [hn] at h1' h2'
  have hz2 : (HahnSeries.single 2 1 + HahnSeries.single (-2) 1 :
      LaurentSeries (LaurentPolynomial ℤ)) =
        (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) ^ 2 + 2 := by
    have e1 : (HahnSeries.single 1 1 : LaurentSeries (LaurentPolynomial ℤ)) *
        HahnSeries.single 1 1 = HahnSeries.single 2 1 := by
      rw [HahnSeries.single_mul_single, mul_one]; rfl
    have e2 : (HahnSeries.single (-1) 1 : LaurentSeries (LaurentPolynomial ℤ)) *
        HahnSeries.single (-1) 1 = HahnSeries.single (-2) 1 := by
      rw [HahnSeries.single_mul_single, mul_one]; rfl
    have e3 : (HahnSeries.single 1 1 : LaurentSeries (LaurentPolynomial ℤ)) *
        HahnSeries.single (-1) 1 = 1 := by
      rw [HahnSeries.single_mul_single, mul_one]; rfl
    linear_combination -e1 - e2 + 2 * e3
  have hAB : (HahnSeries.C (T 1 : LaurentPolynomial ℤ) : LaurentSeries (LaurentPolynomial ℤ)) *
      HahnSeries.C (T (-1)) = 1 := by
    rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
  have hA : (HahnSeries.C (T 2 : LaurentPolynomial ℤ) : LaurentSeries (LaurentPolynomial ℤ)) =
      HahnSeries.C (T 1) ^ 2 := by
    rw [← map_pow, T_pow]; rfl
  have hB : (HahnSeries.C (T (-2) : LaurentPolynomial ℤ) : LaurentSeries (LaurentPolynomial ℤ)) =
      HahnSeries.C (T (-1)) ^ 2 := by
    rw [← map_pow, T_pow]; rfl
  rw [map_sub] at hu
  rw [hz2, map_mul, map_mul, map_sub, hA, hB]
  generalize (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1 :
    LaurentSeries (LaurentPolynomial ℤ)) = z at *
  generalize (HahnSeries.C (T 1 : LaurentPolynomial ℤ) : LaurentSeries (LaurentPolynomial ℤ)) = a
    at *
  generalize (HahnSeries.C (T (-1) : LaurentPolynomial ℤ) : LaurentSeries (LaurentPolynomial ℤ)) = b
    at *
  generalize braidEuler ⟨1, 1⟩ = u at *
  generalize braidEuler ⟨2, 1⟩ = v at *
  generalize braidEuler ⟨2, g * g⟩ = p at *
  generalize braidEuler ⟨2, g * g * g⟩ = r at *
  generalize braidEuler ⟨2, g⁻¹ * g⁻¹⟩ = p' at *
  generalize braidEuler ⟨2, g⁻¹ * g⁻¹ * g⁻¹⟩ = r' at *
  constructor
  · linear_combination (-z * r - z ^ 2 * b * p + (a - b) * b ^ 2) * hAB + z * b * h2 +
      z ^ 2 * b ^ 2 * h1 - z * b ^ 3 * h0 + (b ^ 2 + b ^ 3 * (a - b) + z ^ 2 * b ^ 2) * hu
  · linear_combination (-z * r' + z ^ 2 * a * p' + (a - b) * a ^ 2) * hAB - z * a * h2' +
      z ^ 2 * a ^ 2 * h1' + z * a ^ 3 * h0 + (a ^ 2 + a ^ 3 * (b - a) + z ^ 2 * a ^ 2) * hu

/-- **Triply graded homology tells the two trefoils apart**: the homologies of the braid words
`σ₁⁻³` and `σ₁³` do not agree up to a shift of the three gradings. -/
theorem not_exists_shift_HHH_trefoil : ¬ ∃ a b c : ℤ, ∀ i j l : ℤ,
    Nonempty (HHH (rouquierEH ℚ 2 [((0 : Fin (2 - 1)), false), (0, false), (0, false)]) i j l ≃ₗ[ℚ]
      HHH (rouquierEH ℚ 2 [((0 : Fin (2 - 1)), true), (0, true), (0, true)])
        (i + a) (j + b) (l + c)) := by
  rintro ⟨a, b, c, h⟩
  obtain ⟨r, e, hr⟩ : ∃ (r : ℤ) (e : LaurentPolynomial ℤ), eulerCharacteristic
      (rouquierEH ℚ 2 [((0 : Fin (2 - 1)), false), (0, false), (0, false)]) (-3) =
        HahnSeries.single r e * eulerCharacteristic
          (rouquierEH ℚ 2 [((0 : Fin (2 - 1)), true), (0, true), (0, true)]) 3 := by
    refine ⟨_, _, eulerCharacteristic_eq_mul_of_finrank_eq _ _ _ _ (-b) (a + 2 * b) c
      fun i p l => ?_⟩
    obtain ⟨f⟩ := h (p - 2 * (2 - i)) (2 - i) l
    have f₁ := HHH.equivTripleHomology
      (rouquierEH ℚ 2 [((0 : Fin (2 - 1)), false), (0, false), (0, false)])
      (p - 2 * (2 - i)) (2 - i) l
    have f₂ := HHH.equivTripleHomology
      (rouquierEH ℚ 2 [((0 : Fin (2 - 1)), true), (0, true), (0, true)])
      (p - 2 * (2 - i) + a) (2 - i + b) (l + c)
    rw [show ((2 : ℕ) : ℤ) - (2 - i) = i by push_cast; ring,
      show p - 2 * (2 - i) + 2 * (2 - i) = p by ring] at f₁
    rw [show ((2 : ℕ) : ℤ) - (2 - i + b) = i + -b by push_cast; ring,
      show p - 2 * (2 - i) + a + 2 * (2 - i + b) = p + (a + 2 * b) by ring] at f₂
    exact ((f₁.symm.trans f).trans f₂).finrank_eq
  have hM := braidEuler_mk [((0 : Fin (2 - 1)), false), (0, false), (0, false)]
  have hN := braidEuler_mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)]
  rw [BraidGroup.toAdd_exponentSum_mk,
    show FreeGroup.mk [((0 : Fin (2 - 1)), false), (0, false), (0, false)] =
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 0)⁻¹ from rfl, map_mul, map_mul,
    map_inv, BraidGroup.mk_of] at hM
  rw [BraidGroup.toAdd_exponentSum_mk,
    show FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] =
      FreeGroup.of 0 * FreeGroup.of 0 * FreeGroup.of 0 from rfl, map_mul, map_mul,
    BraidGroup.mk_of] at hN
  have key := congrArg ((HahnSeries.single 1 (1 : LaurentPolynomial ℤ) -
    HahnSeries.single (-1) 1) * ·) (hM.trans (hr.trans (congrArg _ hN.symm)))
  simp only [mul_left_comm _ (HahnSeries.single r e), braidEuler_cube.1, braidEuler_cube.2] at key
  have hcoeff : ∀ (x y : LaurentPolynomial ℤ) (m : ℤ),
      (HahnSeries.C x * (HahnSeries.single 2 1 + HahnSeries.single (-2) 1 - HahnSeries.C y) :
        LaurentSeries (LaurentPolynomial ℤ)).coeff m =
      x * ((if m = 2 then 1 else 0) + (if m = -2 then 1 else 0) - if m = 0 then y else 0) := by
    intro x y m
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_sub,
      HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single, HahnSeries.coeff_single,
      HahnSeries.coeff_single, smul_eq_mul]
    congr!
  let E : LaurentPolynomial ℤ →+* ℚ := eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)
  have hE : ∀ n, E (T n) = 2 ^ n := fun n => by simp [E]
  have h1 := fun m : ℤ => congrArg E (congrArg (fun f => HahnSeries.coeff f m) key)
  simp only [HahnSeries.coeff_single_mul, hcoeff] at h1
  simp only [map_mul, map_sub, map_add, hE, apply_ite E, map_one, map_zero] at h1
  have a1 := h1 2
  have a2 := h1 (-2)
  have a3 := h1 0
  norm_num at a1 a2 a3
  split_ifs at a1 a2 a3 <;> first | omega | linarith

end Soergel
