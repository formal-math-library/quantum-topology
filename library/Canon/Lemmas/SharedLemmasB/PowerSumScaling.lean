/-
Scalings and specialisations of the power sums.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.Plethysm

/-!
# Scalings and specialisations of the power sums

A scaling of the power sums is their specialisation at multiples of themselves.  A specialisation
after a scaling is the specialisation at the scaled values.

## Main results

* `SharedLemmasB.PowerSumScaling.powerSumScaling_map`: a scaling is a specialisation.
* `SharedLemmasB.PowerSumScaling.specializePowerSum_powerSumScaling`: the composite of the two.
-/

open MvPolynomial SymmetricFunction

namespace SharedLemmasB.PowerSumScaling

/-- On symmetric functions with rational coefficients a scaling is the specialisation of the power
sums at their multiples. -/
theorem powerSumScaling_map {K : Type*} [Field K] [CharZero K] (c : ℕ → K) (f : MvPolynomial ℕ ℚ) :
    powerSumScaling c (map (algebraMap ℚ K) f) =
      specializePowerSum (fun k => c k • SymmetricFunction.powerSum K k) f := by
  rw [powerSumScaling, aeval_map_algebraMap, specializePowerSum]

/-- A specialisation after a scaling is the specialisation at the scaled values. -/
theorem specializePowerSum_powerSumScaling {K : Type*} [CommRing K] [Algebra ℚ K] (c : ℕ → ℚ)
    (p : ℕ → K) (f : MvPolynomial ℕ ℚ) :
    specializePowerSum p (powerSumScaling c f) = specializePowerSum (fun k => c k • p k) f := by
  have h : (specializePowerSum p).comp (powerSumScaling c) =
      specializePowerSum fun k => c k • p k :=
    SkeinStructure.algHom_ext_powerSum fun k hk => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [AlgHom.comp_apply, FurtherTheory.powerSumScaling_powerSum, map_smul,
        specializePowerSum_apply_powerSum, specializePowerSum_apply_powerSum]
  exact AlgHom.congr_fun h f

end SharedLemmasB.PowerSumScaling
