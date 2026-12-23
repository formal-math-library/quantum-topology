/-
Coefficients of the small quantum group of `sl₂` and the official ones.
-/
import Canon.Bridge.Proofs.HenningsSmall.Factorizable
import Canon.Lemmas.QuantumSl2.ThetaConvolution
import Canon.Models.QuantumSl2.QBinomial
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Braided

/-!
# Coefficients of the small quantum group of `sl₂`

The proofs on the small quantum group have their own Gaussian binomial coefficients and their own
coefficients of the quasi-R-matrix, at a root of unity `ζ`.

## Main results

* `Published3.Links.gaussian_qBinom_eq_qBinomial`: the Gaussian binomial coefficients agree at
  every unit; `Published3.Links.gaussian_qBinom_zero`: their values at `0`.
* `Published3.Links.exists_eval₂_thetaCoeff`: the official coefficient of the quasi-R-matrix and
  that of the proofs are one fraction of Laurent polynomials, at `exp (h / 2)` and at `ζ⁻¹`.
-/

noncomputable section

open LaurentPolynomial PowerSeries

namespace Published3.Links

variable {k : Type*} [Field k]

/-- **The Gaussian binomial coefficients agree** at every unit of a field. -/
theorem gaussian_qBinom_eq_qBinomial (q : kˣ) (n i : ℕ) :
    UqSl2.Gaussian.qBinom (q : k) n i = qBinomial q n i := by
  change _ = qBinomialNat q n i
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => rw [UqSl2.Gaussian.qBinom_succ_succ, ih, ih, qBinomialNat, Units.val_pow_eq_pow_val]

/-- At `0`, where the official coefficient is not defined, that of the proofs is `1` for `i ≤ n` and
`0` for `i > n`. -/
theorem gaussian_qBinom_zero (n i : ℕ) :
    UqSl2.Gaussian.qBinom (0 : k) n i = if i ≤ n then 1 else 0 := by
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => simp [UqSl2.Gaussian.qBinom_succ_succ, ih]

section Laurent

variable {R : Type*} [CommRing R] (v : Rˣ) (m : ℕ)

/-- The variable of the Laurent polynomials as a unit. -/
private def variableUnit : ℤ[T;T⁻¹]ˣ :=
  ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩

private theorem eval₂_balancedFactorial :
    eval₂ (Int.castRingHom R) v (balancedFactorial variableUnit m) = balancedFactorial v m := by
  have h : Units.map (eval₂ (Int.castRingHom R) v : ℤ[T;T⁻¹] →* R) variableUnit = v :=
    Units.ext (by simp [variableUnit])
  exact (QuantumGroup.map_qFactorial _ _ m).trans (by rw [h]; rfl)

private theorem eval₂_numerator :
    eval₂ (Int.castRingHom R) v (T 1 ^ m.choose 2 * (T 1 - T (-1)) ^ m) =
      (v : R) ^ m.choose 2 * ((v : R) - ((v⁻¹ : Rˣ) : R)) ^ m := by
  simp [mul_comm]

end Laurent

/-- **The coefficients of the quasi-R-matrix agree.**  The official coefficient and that of the
small quantum group are the values of one fraction `N / D` of Laurent polynomials in `v`: the first
at `v = exp (h / 2)`, the second at `v = ζ⁻¹`. -/
theorem exists_eval₂_thetaCoeff (ζ : kˣ) {ℓ m : ℕ} (hℓ : Odd ℓ) (hζ : IsPrimitiveRoot (ζ : k) ℓ)
    (hm : m < ℓ) : ∃ N D : ℤ[T;T⁻¹],
      (IsUnit (eval₂ (Int.castRingHom ℚ⟦X⟧) QuantumSl2.vUnit D) ∧
        QuantumSl2.thetaCoeff m * eval₂ (Int.castRingHom ℚ⟦X⟧) QuantumSl2.vUnit D =
          eval₂ (Int.castRingHom ℚ⟦X⟧) QuantumSl2.vUnit N) ∧
      IsUnit (eval₂ (Int.castRingHom k) ζ⁻¹ D) ∧
        QuantumGroup.SmallSlTwo.thetaCoeff ζ m * eval₂ (Int.castRingHom k) ζ⁻¹ D =
          eval₂ (Int.castRingHom k) ζ⁻¹ N := by
  have := Fact.mk hℓ
  have := Fact.mk hζ
  have hfac : balancedFactorial ζ⁻¹ m = QuantumGroup.qFactorial ζ m :=
    QuantumGroup.qFactorial_inv ζ m
  have h0 : QuantumGroup.qFactorial ζ m ≠ 0 := fun h =>
    QuantumGroup.SmallSlTwo.thetaCoeff_ne_zero ζ ℓ hm (by
      rw [QuantumGroup.SmallSlTwo.thetaCoeff, h, mul_zero, div_zero])
  refine ⟨T 1 ^ m.choose 2 * (T 1 - T (-1)) ^ m, balancedFactorial variableUnit m, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [eval₂_balancedFactorial]
    exact IsUnit.of_mul_eq_one _ (QuantumSl2.balancedFactorial_mul_inv m)
  · rw [eval₂_balancedFactorial, eval₂_numerator, QuantumSl2.thetaCoeff, mul_assoc,
      mul_comm _ (balancedFactorial _ _), QuantumSl2.balancedFactorial_mul_inv, mul_one,
      QuantumSl2.vDiff_eq_sub, Units.val_pow_eq_pow_val]
  · rw [eval₂_balancedFactorial, hfac]
    exact h0.isUnit
  · rw [eval₂_balancedFactorial, eval₂_numerator, hfac, QuantumGroup.SmallSlTwo.thetaCoeff,
      ← Nat.choose_two_right, inv_inv, Units.val_inv_eq_inv_val, inv_pow, ← div_div,
      div_mul_cancel₀ _ h0, div_eq_inv_mul]

end Published3.Links
