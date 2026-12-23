/-
The highest weight vector of the standard representations of the h-adic quantum group of `sl₂`.
-/
import Canon.Lemmas.QuantumGroup.UhStandardRep

/-!
# The highest weight vector of `V_n`

In the representation `V_n` of `U_h(sl₂)` by matrices of size `n + 1`
(`QuantumGroup.UhB.stdEnd`), at `v = e^{h/2}`, the first basis vector `e_0` is a highest weight
vector: `E e_0 = 0`, `H e_0 = n e_0`, and `e_0` generates the module; moreover
`F^(n+1) e_0 = 0` (`QuantumGroup.UhB.stdVec_zero_highestWeight`).
-/

namespace QuantumGroup

namespace UhB

open PowerSeries

variable (k : Type*) [Field k] [CharZero k] (n : ℕ)

/-- **A highest weight vector of `V_n`.**  In the representation of rank `n + 1` by matrices
the first basis vector satisfies `E e_0 = 0`, `H e_0 = n e_0` and `F^(n+1) e_0 = 0`, and it
generates the module. -/
theorem stdVec_zero_highestWeight (ht : constantCoeff (halfParameter k) ≠ 0) :
    stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht
          (E k (CartanDatum.typeA 1) (halfParameter k) 0) (stdVec k n 0) = 0 ∧
      stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht
          (H k (CartanDatum.typeA 1) (halfParameter k) 0) (stdVec k n 0) =
        (n : k⟦X⟧) • stdVec k n 0 ∧
      stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht
          (F k (CartanDatum.typeA 1) (halfParameter k) 0 ^ (n + 1)) (stdVec k n 0) = 0 ∧
      ∀ w : Fin (n + 1) → k⟦X⟧, ∃ x : UhB k (CartanDatum.typeA 1) (halfParameter k),
        stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht x (stdVec k n 0) = w := by
  refine ⟨stdEnd_E_stdVec_zero _ ht 0, ?_, ?_, fun w => ?_⟩
  · rw [stdEnd_H_stdVec]
    simp
  · rw [stdEnd_F_pow_stdVec_zero, stdVec_of_gt (Nat.lt_succ_self n), smul_zero]
  · refine ⟨∑ a : Fin (n + 1),
      w a • dividedPowerB (q k (halfParameter k) ^ (CartanDatum.typeA 1).d 0)
        (F k (CartanDatum.typeA 1) (halfParameter k) 0) (a : ℕ), ?_⟩
    rw [map_sum, LinearMap.sum_apply]
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · rw [map_smul, LinearMap.smul_apply, stdEnd_dividedPower_F_stdVec_zero, Pi.smul_apply,
        stdVec, if_pos rfl, smul_eq_mul, mul_one]
    · intro a _ hab
      rw [map_smul, LinearMap.smul_apply, stdEnd_dividedPower_F_stdVec_zero, Pi.smul_apply,
        stdVec, if_neg fun h => hab (Fin.ext h.symm), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ b) h

end UhB

end QuantumGroup
