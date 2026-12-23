/-
The signs of the Poincaré sphere in the proofs and in the library.
-/
import Canon.Lemmas.EichlerIntegral.BrieskornGauss.PoincareSum
import Canon.QuantumModular.PeriodicSign

/-!
# The signs of the Poincaré sphere

The proofs use signs of period `60` for the Poincaré sphere (`EichlerIntegral.poincareSign`).  The
library has the signs of all Brieskorn spheres (`QuantumModular.brieskornSign`).  For the weights
`2, 3, 5` and the triple `1, 1, 1` the latter are the negatives of the former.

## Main results

* `Published3.Links.PoincareSign.poincareSign_eq`
-/

namespace Published3.Links.PoincareSign

/-- The signs of the proofs are the negatives of the signs of the Brieskorn sphere with weights
`2, 3, 5`. -/
theorem poincareSign_eq (R : Type*) [Ring R] (n : ℕ) :
    EichlerIntegral.poincareSign R n =
      -((QuantumModular.brieskornSign ![2, 3, 5] ![1, 1, 1] n : ℤ) : R) := by
  have key : ∀ m : Fin 60, QuantumModular.brieskornSign ![2, 3, 5] ![1, 1, 1] (m : ℕ) =
      -EichlerIntegral.poincareSign ℤ (m : ℕ) := by
    decide +kernel
  have hn : QuantumModular.brieskornSign ![2, 3, 5] ![1, 1, 1] n =
      QuantumModular.brieskornSign ![2, 3, 5] ![1, 1, 1] (n % 60 : ℕ) := by
    refine Finset.sum_congr rfl fun e _ => if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · exact Int.ModEq.trans (by push_cast; exact Int.mod_modEq _ _) h
    · exact Int.ModEq.trans (by push_cast; exact (Int.mod_modEq _ _).symm) h
  rw [hn, key ⟨n % 60, Nat.mod_lt n (by norm_num)⟩]
  simp only [EichlerIntegral.poincareSign, Nat.mod_mod]
  split_ifs <;> simp

end Published3.Links.PoincareSign
