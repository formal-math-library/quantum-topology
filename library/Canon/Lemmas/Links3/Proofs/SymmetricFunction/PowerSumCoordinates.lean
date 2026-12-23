/-
Plethysm with a power sum and characters of symmetric groups, in power-sum coordinates.
-/
import Canon.Lemmas.LMOV.Cable.TorusInsertion
import Canon.Lemmas.SymmetricFunction.PowerSumPlethysm

/-!
# Symmetric functions in power-sum coordinates

The official ring of symmetric functions is the polynomial ring on the complete functions.  Over the
rational numbers it is also the polynomial ring on the power sums, by the isomorphism
`SymmetricFunction.powerSumEquiv`, and the proofs on coloured HOMFLY polynomials work there.

## Main results

In the namespace `Published3.Links.PowerSumCoordinates`:

* `isPowerSumPlethysm_iff`: for `m ≥ 1` an endomorphism is the plethysm with `p_m` exactly when it
  becomes, in power-sum coordinates, the substitution that multiplies the index of every power sum
  by `m`.
* `expansionCoeff_eq`: the coefficients of the Schur functions in a product of power sums are the
  values of the characters of the symmetric group.
-/

noncomputable section

open MvPolynomial SymmetricFunction

namespace Published3.Links.PowerSumCoordinates

/-- A change of coefficients takes complete functions to complete functions. -/
theorem map_complete {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℤ) :
    MvPolynomial.map f (complete R k) = complete S k := by
  simp only [complete]
  split_ifs <;> simp

/-- A change of coefficients takes power sums to power sums. -/
theorem map_powerSum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    MvPolynomial.map f (powerSum R k) = powerSum S k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [powerSum]
    | succ k =>
      rw [powerSum, powerSum, map_sub, map_mul, map_natCast, map_complete, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ih _ (by omega), map_complete]

/-- In power-sum coordinates `p_(k + 1)` is the variable with index `k`. -/
theorem powerSumEquiv_map_powerSum (k : ℕ) :
    powerSumEquiv (MvPolynomial.map (Int.castRingHom ℚ) (powerSum ℤ (k + 1))) = X k := by
  rw [map_powerSum]
  exact (specializePowerSum_apply_powerSum _ k).trans (by rw [Nat.add_sub_cancel])

/-- A homomorphism from the symmetric functions with integer coefficients to a domain of
characteristic zero is determined by its values on the power sums. -/
theorem ringHom_ext {S : Type*} [CommRing S] [IsDomain S] [CharZero S]
    {f g : MvPolynomial ℕ ℤ →+* S} (h : ∀ k, f (powerSum ℤ (k + 1)) = g (powerSum ℤ (k + 1))) :
    f = g := by
  have key : ∀ j : ℕ, f (complete ℤ (j : ℤ)) = g (complete ℤ (j : ℤ)) := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero => rw [complete_zero, map_one, map_one]
      | succ j =>
        refine mul_left_cancel₀ (Nat.cast_ne_zero.2 j.succ_ne_zero) ?_
        rw [← map_natCast f, ← map_mul, map_natCast f, ← map_natCast g, ← map_mul,
          succ_mul_complete, map_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul, h, ih (j - i) (by omega)]
  refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun j => ?_
  rw [← complete_succ]
  exact key (j + 1)

/-- **Plethysm with a power sum.**  For `m ≥ 1` an endomorphism `ψ` of the symmetric functions with
integer coefficients is the plethysm with `p_m` exactly when, in power-sum coordinates, it is the
substitution `LMOV.Cable.cycleDilation m` that multiplies the index of every power sum by `m`. -/
theorem isPowerSumPlethysm_iff {m : ℕ} (hm : 0 < m)
    (ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ) :
    IsPowerSumPlethysm m ψ ↔ ∀ f : MvPolynomial ℕ ℤ,
      powerSumEquiv (MvPolynomial.map (Int.castRingHom ℚ) (ψ f)) =
        LMOV.Cable.cycleDilation m (powerSumEquiv (MvPolynomial.map (Int.castRingHom ℚ) f)) := by
  have hval : ∀ k : ℕ, LMOV.Cable.cycleDilation m (powerSumEquiv
      (MvPolynomial.map (Int.castRingHom ℚ) (powerSum ℤ (k + 1)))) =
        powerSumEquiv (MvPolynomial.map (Int.castRingHom ℚ) (powerSum ℤ (m * (k + 1)))) := fun k => by
    have h : m * (k + 1) = m * (k + 1) - 1 + 1 :=
      (Nat.sub_add_cancel (Nat.mul_pos hm k.succ_pos)).symm
    rw [powerSumEquiv_map_powerSum, h, powerSumEquiv_map_powerSum, LMOV.Cable.cycleDilation, aeval_X]
  refine ⟨fun h f => ?_, fun h k hk => ?_⟩
  · let φ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℚ :=
      (powerSumEquiv : MvPolynomial ℕ ℚ →+* MvPolynomial ℕ ℚ).comp
        (MvPolynomial.map (Int.castRingHom ℚ))
    have e : φ.comp ψ = (LMOV.Cable.cycleDilation m).toRingHom.comp φ :=
      ringHom_ext fun k => (congrArg φ (h (k + 1) k.succ_pos)).trans (hval k).symm
    exact congrArg (fun F : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℚ => F f) e
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact MvPolynomial.map_injective _ Int.cast_injective
      (powerSumEquiv.injective ((h _).trans (hval k)))

/-- **Characters of symmetric groups.**  The coefficient of the Schur function of `A` in the product
of power sums `p_μ` is the value of the official character of `A` at the cycle type `μ`. -/
theorem expansionCoeff_eq (μ : ℕ →₀ ℕ) (A : YoungDiagram) :
    LMOV.expansionCoeff μ A = symmetricCharacter A μ :=
  LMOV.expansionCoeff_eq_symmetricCharacter μ A

end Published3.Links.PowerSumCoordinates
