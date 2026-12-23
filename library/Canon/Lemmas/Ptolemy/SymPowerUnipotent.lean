/-
The irreducible representations of `SL(2, ℂ)` preserve boundary-unipotence.
-/
import Canon.Lemmas.Ptolemy.SymPowerDerivative
import Canon.Ptolemy.BoundaryUnipotent

/-!
# The representations `σₙ` on unipotent matrices

An upper unitriangular substitution fixes `X₀` and sends `X₁` to `X₁` plus a multiple of `X₀`.
So the image of the `j`th basis polynomial is itself plus earlier ones.

## Main results

* `Ptolemy.isUnipotentOn_symPowerRep`: `σₙ ∘ ρ` is unipotent where `ρ` is.
-/

open MvPolynomial Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Ptolemy

/-- The matrix of the substitution `X₁ ↦ x X₀ + X₁` is upper unitriangular. -/
theorem symPowerExtension_shear_apply (n : ℕ) (x : ℂ) {i j : Fin n} (h : j ≤ i) :
    symPowerExtension n !![1, x; 0, 1] i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  have h1 : substitution !![1, x; 0, 1] (monomial (symExponent n j) 1) =
      ∑ k ∈ Finset.range ((j : ℕ) + 1),
        monomial (Finsupp.single 0 (n - 1 - j + k) + Finsupp.single 1 ((j : ℕ) - k))
          (x ^ k * ((j : ℕ).choose k : ℂ)) := by
    rw [substitution, aeval_monomial, map_one, one_mul, symExponent,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [linearForm, Fin.sum_univ_two, Finsupp.add_apply]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, map_one, map_zero, one_mul, zero_mul, add_zero,
      Finsupp.single_eq_same, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Finsupp.single_eq_of_ne, zero_add]
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← map_pow, ← map_natCast (C : ℂ →+* MvPolynomial (Fin 2) ℂ), X_pow_eq_monomial,
      X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_comm (monomial _ _),
      mul_assoc, C_mul_monomial, monomial_mul]
    congr 1
    · rw [Finsupp.single_add]
      abel_nf
    · ring
  rw [symPowerExtension_apply, h1, coeff_sum, Matrix.one_apply]
  simp only [coeff_monomial, symExponent]
  have hi := i.isLt
  have hj : (j : ℕ) ≤ i := h
  rw [Finset.sum_eq_single 0]
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [if_neg hij, if_neg]
      intro e
      exact hij (Fin.ext (by simpa using (DFunLike.congr_fun e 1).symm))
  · intro k hk hk0
    rw [if_neg]
    intro e
    have e1 := DFunLike.congr_fun e 1
    simp at e1
    have := Finset.mem_range.1 hk
    omega
  · simp

/-- `σₙ` preserves unipotence on a subset. -/
theorem isUnipotentOn_symPowerRep {X : Type*} [TopologicalSpace X] {A : Set X} {x : X}
    {ρ : FundamentalGroup X x →* SpecialLinearGroup (Fin 2) ℂ}
    (hρ : FundamentalGroup.IsUnipotentOn A ρ) (n : ℕ) :
    FundamentalGroup.IsUnipotentOn A ((symPowerRep n).comp ρ) := by
  intro a γ
  obtain ⟨P, hP⟩ := hρ a γ
  refine ⟨symPowerRep n P, fun z hz => ?_⟩
  rw [MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul]
  obtain ⟨b, hb, hbe⟩ := hP z hz
  have h0 : (P⁻¹ * ρ z * P : SpecialLinearGroup (Fin 2) ℂ).1 =
      !![1, (P⁻¹ * ρ z * P).1 0 1; 0, 1] := by
    rw [← hbe]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact congrFun hb 0
    · rfl
    · exact b.2 (show (0 : Fin 2) < 1 from Fin.zero_lt_one)
    · exact congrFun hb 1
  have he : ∀ i j : Fin n, j ≤ i → (symPowerRep n (P⁻¹ * ρ z * P)).1 i j =
      (1 : Matrix (Fin n) (Fin n) ℂ) i j := fun i j h => by
    rw [coe_symPowerRep, h0]
    exact symPowerExtension_shear_apply n _ h
  refine ⟨⟨symPowerRep n (P⁻¹ * ρ z * P), fun i j hij => ?_⟩, funext fun i => ?_, rfl⟩
  · rw [he i j (le_of_lt hij), Matrix.one_apply_ne (show i ≠ j from ne_of_gt hij)]
  · exact (he i i le_rfl).trans (Matrix.one_apply_eq i)

end Ptolemy

end
