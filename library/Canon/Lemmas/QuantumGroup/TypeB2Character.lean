/-
A character of the quantum group of type `B₂` at `q = -1`.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# A character of `U_q` of type `B₂` at `q = -1`

At `q = -1` the quantum group of type `B₂` over the rational numbers, with torus part the root
lattice, has a character that is `1` on the generators `E_1`, `F_1` of the long simple root and
on the `K_i`, and `0` on `E_0`, `F_0`.  For the long root the parameter `q_1 = q ^ 2 = 1` differs
from `q`, and the powers of `E_1` and `F_1` are sent to `1`; so this character separates divided
powers taken at `q_1` from divided powers taken at `q`.

## Main statement

* `QuantumGroup.Uq.exists_algHom_typeB2_neg_one`: the character.
-/

namespace QuantumGroup

namespace Uq

/-- At `q = -1` the quantum group of type `B₂` over `ℚ` has a character with value `1` on the
generators `E_1` and `F_1` of the long simple root. -/
theorem exists_algHom_typeB2_neg_one :
    ∃ χ : Uq ℚ (-1 : ℚˣ) (RootDatum.rootLattice CartanDatum.typeB2) →ₐ[ℚ] ℚ,
      χ (E ℚ (-1 : ℚˣ) (RootDatum.rootLattice CartanDatum.typeB2) 1) = 1 ∧
      χ (F ℚ (-1 : ℚˣ) (RootDatum.rootLattice CartanDatum.typeB2) 1) = 1 := by
  have hc : ∀ i j : Fin 2, (((((-1 : ℚˣ) ^ CartanDatum.typeB2.d i) ^
      CartanDatum.typeB2.cartan i j : ℚˣ) : ℚ)) • (![0, 1] j : ℚ) = ![0, 1] j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [CartanDatum.typeB2, CartanMatrix.B]
  have hc' : ∀ i j : Fin 2, (((((-1 : ℚˣ) ^ CartanDatum.typeB2.d i) ^
      (-CartanDatum.typeB2.cartan i j) : ℚˣ) : ℚ)) • (![0, 1] j : ℚ) = ![0, 1] j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [CartanDatum.typeB2, CartanMatrix.B]
  have hs : ∀ i j : Fin 2, i ≠ j →
      qSerre ℚ ((-1 : ℚˣ) ^ CartanDatum.typeB2.d i) (CartanDatum.typeB2.serreExp i j)
        ((![0, 1] : Fin 2 → ℚ) i) (![0, 1] j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | simp [qSerre, CartanDatum.serreExp, CartanDatum.typeB2, CartanMatrix.B,
            Finset.sum_range_succ]
  refine ⟨liftRootLattice (q := (-1 : ℚˣ)) (C := CartanDatum.typeB2) ![0, 1] ![0, 1]
    (fun _ => 1) (fun _ _ => rfl) (fun i j => ?_) (fun i j => ?_) (fun i => ?_)
    (fun i j _ => mul_comm _ _) hs hs, ?_, ?_⟩
  · rw [hc i j]
    simp
  · rw [hc' i j]
    simp
  · simp [mul_comm]
  · rw [liftRootLattice_E]
    rfl
  · rw [liftRootLattice_F]
    rfl

end Uq

end QuantumGroup
