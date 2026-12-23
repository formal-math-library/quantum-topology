/-
Newton's recursion between the power sums and the complete functions.
-/
import Canon.Lemmas.TopologicalVertex.Expansion

/-!
# The complete functions as polynomials in the power sums

Over a ring that contains the rational numbers Newton's recursion can be solved for the complete
functions.

## Main results

* `Published3.powerSum_one_and_two`: `p₁ = h₁` and `p₂ = 2 h₂ - h₁²`.
* `Published3.completeOfPowerSum_powerSum`: it gives the complete functions back.
* `Published3.toPowerSums R`: a symmetric function as a polynomial in the power sums.
* `Published3.ofPowerSums_comp_toPowerSums` and `Published3.toPowerSums_comp_ofPowerSums`: it is
  inverse to the substitution of the power sums.
-/

noncomputable section

namespace Published3

open SymmetricFunction MvPolynomial

/-- The first two power sums in the complete functions. -/
theorem powerSum_one_and_two (R : Type*) [CommRing R] :
    powerSum R 1 = X 0 ∧ powerSum R 2 = 2 * X 1 - X 0 * X 0 := by
  have h : powerSum R 1 = X 0 := by
    rw [powerSum]
    simp [complete]
  refine ⟨h, ?_⟩
  rw [powerSum, Fin.sum_univ_one, Fin.val_zero, zero_add, h]
  simp [complete]

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Newton's recursion gives the complete functions back from the power sums. -/
theorem completeOfPowerSum_powerSum (k : ℕ) :
    completeOfPowerSum (powerSum R) k = complete R k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [completeOfPowerSum, complete]
    | succ k =>
      have hsum : ∀ i : Fin k, powerSum R ((i : ℕ) + 1) * completeOfPowerSum (powerSum R) (k - i) =
          powerSum R ((i : ℕ) + 1) * complete R ((k : ℤ) - (i : ℕ)) := fun i => by
        rw [ih (k - i) (by omega), Nat.cast_sub i.2.le]
      have h0 : completeOfPowerSum (powerSum R) 0 = 1 := by rw [completeOfPowerSum]
      rw [completeOfPowerSum, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, h0, mul_one]
      rw [Finset.sum_congr rfl fun i _ => hsum i, powerSum, add_sub_cancel,
        ← map_natCast (algebraMap ℚ (MvPolynomial ℕ R)), ← Algebra.smul_def, smul_smul,
        Nat.cast_succ, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero k), one_smul, Nat.cast_succ]

/-- The substitution of the power sums `p₁, p₂, …` for the variables. -/
def ofPowerSums : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R :=
  aeval fun m => powerSum R (m + 1)

/-- A symmetric function as a polynomial in the power sums. -/
def toPowerSums : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R :=
  aeval fun m => completeOfPowerSum (fun k => X (k - 1)) (m + 1)

/-- A complete function as a polynomial in the power sums. -/
theorem toPowerSums_complete (k : ℕ) :
    toPowerSums R (complete R k) = completeOfPowerSum (fun k => X (k - 1)) k := by
  cases k with
  | zero => simp [complete, completeOfPowerSum]
  | succ k =>
    rw [complete, if_neg (by omega), if_neg (by omega), toPowerSums, aeval_X]
    congr 1

/-- A power sum is a variable. -/
theorem toPowerSums_powerSum (k : ℕ) : toPowerSums R (powerSum R (k + 1)) = X k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hsum : ∀ i : Fin k,
        toPowerSums R (powerSum R ((i : ℕ) + 1) * complete R ((k : ℤ) - (i : ℕ))) =
          X ((i : ℕ) + 1 - 1) * completeOfPowerSum (fun k => X (k - 1)) (k - i) := fun i => by
      rw [map_mul, ih i i.2, ← Nat.cast_sub i.2.le, toPowerSums_complete, Nat.add_sub_cancel]
    have h0 : completeOfPowerSum (fun k => (X (k - 1) : MvPolynomial ℕ R)) 0 = 1 := by
      rw [completeOfPowerSum]
    rw [powerSum, map_sub, map_sum, Finset.sum_congr rfl fun i _ => hsum i, map_mul, map_natCast,
      ← Nat.cast_succ, toPowerSums_complete, completeOfPowerSum, Fin.sum_univ_castSucc,
      ← map_natCast (algebraMap ℚ (MvPolynomial ℕ R)), ← Algebra.smul_def, smul_smul,
      Nat.cast_succ, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero k), one_smul]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, h0, mul_one, add_sub_cancel_left,
      Nat.add_sub_cancel]

/-- A polynomial in the power sums, after their substitution, is the polynomial. -/
theorem toPowerSums_comp_ofPowerSums : (toPowerSums R).comp (ofPowerSums R) = AlgHom.id R _ :=
  algHom_ext fun m => by
    rw [AlgHom.comp_apply, ofPowerSums, aeval_X, toPowerSums_powerSum, AlgHom.id_apply]

/-- A symmetric function, written as a polynomial in the power sums, is given back when the power
sums are substituted. -/
theorem ofPowerSums_comp_toPowerSums : (ofPowerSums R).comp (toPowerSums R) = AlgHom.id R _ :=
  algHom_ext fun m => by
    have h := map_completeOfPowerSum ((ofPowerSums R).restrictScalars ℚ) (fun k => X (k - 1)) (m + 1)
    rw [AlgHom.comp_apply, toPowerSums, aeval_X]
    refine h.trans ?_
    rw [completeOfPowerSum_congr (p' := powerSum R) fun j hj => by
        rw [AlgHom.restrictScalars_apply, ofPowerSums, aeval_X, Nat.sub_add_cancel hj],
      completeOfPowerSum_powerSum, complete, if_neg (by omega), if_neg (by omega),
      AlgHom.id_apply, Int.toNat_natCast, Nat.add_sub_cancel]

end Published3

end
