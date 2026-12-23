/-
The NOT gate and the Pauli operator σˣ.
-/
import Canon.Lemmas.JonesApproximation.InputGates
import Canon.Quantum.Pauli

/-!
# The NOT gate

The NOT gate placed on one qubit of a register is the Pauli operator `σˣ` on this qubit.

* `Published3.Links.NotGate.pauliX_eq_placeGate`: for the matrix of the gate.
* `Published3.Links.NotGate.pauliX_eq_stepMatrix`: for the gate as a step of a circuit.
-/

open Quantum JonesApproximation

namespace Published3.Links.NotGate

/-- A truth value as a residue modulo two. -/
def bit : Bool ≃ ZMod 2 :=
  finTwoEquiv.symm

/-- The bit strings written with truth values are those written with residues modulo two. -/
def bits (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.piCongrRight fun _ => bit

/-- Changing a bit is adding one. -/
theorem bit_not (b : Bool) : bit (!b) = bit b + 1 := by
  cases b <;> rfl

/-- Changing the bit at a position is adding one at it. -/
theorem bits_flipBit {n : ℕ} (i : Fin n) (z : Fin n → Bool) :
    bits n (flipBit i z) = bits n z + Pi.single i 1 := by
  funext j
  change bit (flipBit i z j) = bit (z j) + (Pi.single i 1 : Fin n → ZMod 2) j
  by_cases hj : j = i
  · subst hj
    rw [flipBit, if_pos rfl, Pi.single_eq_same, bit_not]
  · rw [flipBit, if_neg fun h => hj (Fin.ext h), Pi.single_eq_of_ne hj, add_zero]

/-- **The NOT matrix.**  The matrix that exchanges the two basis states of a qubit, placed on the
qubit `p` of a register, is the Pauli operator `σˣ` on this qubit. -/
theorem pauliX_eq_placeGate {n p : ℕ} (h : p + 1 ≤ n) :
    pauliX (⟨p, h⟩ : Fin n) = Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((placeGate notMatrix n p h).reindex (bits n) (bits n)) := by
  rw [pauliX]
  refine congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (Matrix.ext fun x y => ?_)
  obtain ⟨x, rfl⟩ := (bits n).surjective x
  obtain ⟨y, rfl⟩ := (bits n).surjective y
  rw [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, ← bits_flipBit ⟨p, h⟩]
  refine Eq.trans ?_ (place_notMatrix_apply h x y).symm
  exact if_congr (bits n).apply_eq_iff_eq rfl rfl

/-- **The NOT gate.**  A step of a circuit that applies the NOT gate to the qubit `p` is the Pauli
operator `σˣ` on this qubit. -/
theorem pauliX_eq_stepMatrix {n : ℕ} (p : Fin n) :
    pauliX p = Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((stepMatrix (fun _ : Unit => notGate) n ((), p)).reindex (bits n) (bits n)) := by
  have h : stepMatrix (fun _ : Unit => notGate) n ((), (p : ℕ)) = placeGate notMatrix n p p.isLt :=
    dif_pos (show (p : ℕ) + 1 ≤ n from p.isLt)
  rw [h]
  exact pauliX_eq_placeGate p.isLt

end Published3.Links.NotGate
