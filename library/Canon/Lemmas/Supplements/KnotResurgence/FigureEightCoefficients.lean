/-
The coefficients of the series through which the state integral of the figure-eight knot factorises.
-/
import Canon.Lemmas.Supplements.KnotResurgence.FigureEightBilinear
import Canon.Lemmas.Supplements.KnotResurgence.FigureEightFactorization
import Canon.Lemmas.Supplements.KnotResurgence.ModularMatrix

/-!
# Factorisations of the state integral in terms of `G⁰` and `G¹`

If the state integral of the figure-eight knot factorises through two solutions of its equation at
`q` and two at `q⁻¹`, then the coefficients of these solutions in terms of `G⁰` and `G¹` are
functions on the upper half-plane whose values at `τ` and `-1/τ` have a simple product.

## Main results

* `Supplements.FigureEight.Factorizes.isModularPair`
-/

noncomputable section

open Complex

open scoped Matrix Real

namespace Supplements.FigureEight

open FurtherTheorems.StateIntegral (im_neg_inv_pos norm_wave_lt_one wave wave_ne_zero)

/-- The coefficients of a combination of `G⁰` and `G¹` that converges converge. -/
theorem exists_hasLaurentValue {P : Fin 2 → LaurentSeries ℚ} {y : ℤ → LaurentSeries ℚ}
    (hy : ∀ k, y k = P 0 * descendant 0 k + P 1 * descendant 1 k)
    (hs : ∀ k (q : ℂ), q ≠ 0 → ‖q‖ < 1 → Summable fun n : ℤ => (extend (y k)).coeff n * q ^ n) :
    ∃ p : Fin 2 → ℂ → ℂ, (∀ s, HasLaurentValue (extend (P s)) (p s)) ∧
      ∀ k, HasLaurentValue (extend (y k)) fun q => p 0 q * value 0 q k + p 1 q * value 1 q k := by
  have hv (k : ℤ) : HasLaurentValue (extend (y k))
      fun q => ∑' n : ℤ, (extend (y k)).coeff n * q ^ n := fun q hq hq' => (hs k q hq hq').hasSum
  have hc : (HahnSeries.C (1 / 2) : LaurentSeries ℂ) * 2 = 1 := by
    rw [← map_ofNat (HahnSeries.C : ℂ →+* LaurentSeries ℂ), ← map_mul]
    norm_num
  have hd := congrArg extend (descendant_casoratian 0)
  simp only [map_sub, map_mul, map_ofNat] at hd
  have h₀ : extend (P 0) = HahnSeries.C (1 / 2) * (extend (y 0) * extend (descendant 1 (0 + 1)) -
      extend (y (0 + 1)) * extend (descendant 1 0)) := by
    simp only [hy, map_add, map_mul]
    linear_combination -extend (P 0) * hc - HahnSeries.C (1 / 2) * extend (P 0) * hd
  have h₁ : extend (P 1) = HahnSeries.C (1 / 2) * (extend (y (0 + 1)) * extend (descendant 0 0) -
      extend (y 0) * extend (descendant 0 (0 + 1))) := by
    simp only [hy, map_add, map_mul]
    linear_combination -extend (P 1) * hc - HahnSeries.C (1 / 2) * extend (P 1) * hd
  have k₀ := (HasLaurentValue.const (1 / 2)).mul
    (((hv 0).mul (hasLaurentValue_descendant 1 (0 + 1))).sub
      ((hv (0 + 1)).mul (hasLaurentValue_descendant 1 0)))
  have k₁ := (HasLaurentValue.const (1 / 2)).mul
    (((hv (0 + 1)).mul (hasLaurentValue_descendant 0 0)).sub
      ((hv 0).mul (hasLaurentValue_descendant 0 (0 + 1))))
  rw [← h₀] at k₀
  rw [← h₁] at k₁
  refine ⟨![_, _], Fin.forall_fin_two.2 ⟨k₀, k₁⟩, fun k => ?_⟩
  rw [hy, map_add, map_mul, map_mul]
  exact (k₀.mul (hasLaurentValue_descendant 0 k)).add (k₁.mul (hasLaurentValue_descendant 1 k))

variable {V V' : Fin 2 → ℤ → LaurentSeries ℚ} {a : Matrix (Fin 2) (Fin 2) ℂ}
  {n n' : Fin 2 → ℤ} {x y : Fin 2 → ℚ} {p p' : Fin 2 → Fin 2 → ℂ → ℂ}

/-- The matrix of the coefficients, times the powers of `q` with the exponents `e`. -/
def coefficients (e : Fin 2 → ℂ) (p : Fin 2 → Fin 2 → ℂ → ℂ) (τ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  .of fun i s => exp (2 * π * I * τ * e i) * p i s (wave τ)

/-- The translation of the coefficients. -/
theorem coefficients_add_one (e : Fin 2 → ℂ) (p : Fin 2 → Fin 2 → ℂ → ℂ) (τ : ℂ) :
    coefficients e p (τ + 1) = .diagonal (fun i => exp (2 * π * I * e i)) * coefficients e p τ := by
  ext i s
  simp only [coefficients, Matrix.diagonal_mul, Matrix.of_apply, wave_periodic τ]
  rw [← mul_assoc, ← exp_add]
  ring_nf

/-- **The coefficients of solutions** through which the state integral factorises. -/
theorem Factorizes.isModularPair (h : Factorizes V V' a n n' x y)
    (hV : ∀ i k, HasLaurentValue (extend (V i k))
      fun q => p i 0 q * value 0 q k + p i 1 q * value 1 q k)
    (hV' : ∀ j k, HasLaurentValue (extend (V' j (-k)))
      fun q => p' j 0 q * value 0 q k + p' j 1 q * value 1 q k) :
    IsModularPair (coefficients (fun i => x i + 1 / 8) p) (coefficients (fun j => -y j - 1 / 8) p')
      a n n' (fun i => exp (2 * π * I * (x i + 1 / 8))) (fun j => exp (2 * π * I * (-y j - 1 / 8)))
      (-(exp (-(π * I / 4)) / 2)) where
  add_one := coefficients_add_one _ p
  add_one' := coefficients_add_one _ p'
  transpose_mul b hb hb' := by
    set q := exp (2 * π * I * b ^ 2) with hq
    set q' := exp (-(2 * π * I) / b ^ 2) with hq'
    have hw : wave (b ^ 2) = q := rfl
    have hw' : wave (-(b ^ 2)⁻¹) = q' := congrArg exp (by ring)
    set C := exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹ + 1) / 4)) / 2 with hC
    have hb₀ : b ≠ 0 := fun h0 => by simp [h0] at hb
    let X (s t : Fin 2) : ℂ := ∑ i, ∑ j, a i j * b ^ (n i + n' j) *
      (exp (2 * π * I * b ^ 2 * x i) * p i s q) * (exp (-(2 * π * I) / b ^ 2 * -y j) * p' j t q')
    have hX : (X 0 0 = 0 ∧ X 0 1 - C * b⁻¹ = 0) ∧ X 1 0 + C * b = 0 ∧ X 1 1 = 0 := by
      refine eq_zero_of_forall (hw ▸ wave_ne_zero _) (hw ▸ norm_wave_lt_one hb')
        (hw' ▸ wave_ne_zero _) (hw' ▸ norm_wave_lt_one (im_neg_inv_pos hb')) fun k k' => ?_
      obtain ⟨w, w', h₁, h₂, h₃⟩ := h b hb hb' k k'
      have e₁ (i : Fin 2) := (h₁ i).unique (hasSum_mul_exp (hV i k) (re_neg hb').1 (x i))
      have e₂ (j : Fin 2) := (h₂ j).unique (by
        simpa only [sub_eq_add_neg] using hasSum_mul_exp (hV' j k') (re_neg hb').2 (-y j))
      simp only [pairValue, e₁, e₂, ← hq, ← hq', ← hC, Fin.sum_univ_two, value,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h₃
      simp only [X, Fin.sum_univ_two]
      linear_combination -h₃
    obtain ⟨⟨h₀₀, h₀₁⟩, h₁₀, h₁₁⟩ := hX
    set E := exp (2 * π * I * b ^ 2 / 8 + 2 * π * I * (b ^ 2)⁻¹ / 8) with hE
    have hEC : E * C = exp (-(π * I / 4)) / 2 := by
      rw [hE, hC, mul_div, ← exp_add]
      ring_nf
    have key (s t : Fin 2) : ((coefficients (fun i => x i + 1 / 8) p (b ^ 2))ᵀ *
        (Matrix.diagonal (fun i => b ^ n i) * a * Matrix.diagonal (fun j => b ^ n' j) *
          coefficients (fun j => -y j - 1 / 8) p' (-(b ^ 2)⁻¹))) s t = E * X s t := by
      have e (i j : Fin 2) : exp (2 * π * I * b ^ 2 * (x i + 1 / 8)) *
          exp (2 * π * I * -(b ^ 2)⁻¹ * (-y j - 1 / 8)) = E * exp (2 * π * I * b ^ 2 * x i) *
            exp (-(2 * π * I) / b ^ 2 * -y j) := by
        rw [hE, ← exp_add, ← exp_add, ← exp_add]
        ring_nf
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, coefficients,
        Matrix.of_apply, hw, hw', zpow_add₀ hb₀]
      linear_combination b ^ n i * a i j * b ^ n' j * p i s q * p' j t q' * e i j
    ext s t
    rw [key, ← hEC]
    fin_cases s <;> fin_cases t
    · change E * X 0 0 = -(E * C) * 0
      linear_combination E * h₀₀
    · change E * X 0 1 = -(E * C) * -b⁻¹
      linear_combination E * h₀₁
    · change E * X 1 0 = -(E * C) * b
      linear_combination E * h₁₀
    · change E * X 1 1 = -(E * C) * 0
      linear_combination E * h₁₁

end Supplements.FigureEight

end
