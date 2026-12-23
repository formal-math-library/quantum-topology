import Canon.Lemmas.Quantum.PauliString
import Canon.Lemmas.Quantum.ProductOperator
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Products of an `x`-string and a `z`-string of Pauli operators

The operator `pauliString e z` is the product of the `x`-string of the bit pattern `e` and the
`z`-string of the bit pattern `z`. It sends the basis vector of a bit string `s` to that of
`s + e`, up to the sign `(-1)^(z · s)`, where `z · s` is the mod 2 dot product. The product of two
such operators is again of this form, up to a sign, and two of them commute up to a sign. The
Pauli operators `σˣ` and `σᶻ` on one qubit are of this form, and `σʸ` is, up to the factor `i`.
This turns computations with products of Pauli operators into computations with bit strings.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sign `(-1)^t` of a bit `t`. -/
def bitSign (t : ZMod 2) : ℂ := if t = 0 then 1 else -1

@[simp] theorem bitSign_zero : bitSign 0 = 1 := if_pos rfl

theorem bitSign_one : bitSign 1 = -1 := if_neg (by decide)

/-- The sign of a sum of bits is the product of the signs. -/
theorem bitSign_add (t t' : ZMod 2) : bitSign (t + t') = bitSign t * bitSign t' := by
  rcases bit_eq_zero_or_one t with rfl | rfl <;> rcases bit_eq_zero_or_one t' with rfl | rfl <;>
    simp [bitSign, (by decide : (1 : ZMod 2) + 1 = 0)]

theorem bitSign_mul_self (t : ZMod 2) : bitSign t * bitSign t = 1 := by
  rcases bit_eq_zero_or_one t with rfl | rfl <;> simp [bitSign]

/-- The Pauli string with flips `e` and signs `z`, the product of the `x`-string of `e` and the
`z`-string of `z`: it sends the basis vector of a bit string `s` to the basis vector of `s + e`,
times the sign `(-1)^(z · s)`. -/
noncomputable def pauliString (e z : ι → ZMod 2) :
    EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) :=
  pauliXString e * pauliZString z

omit [DecidableEq ι] in
/-- A complex multiple of a multiple of a basis vector. -/
theorem smul_single (a : ℂ) (s : ι → ZMod 2) (c : ℂ) :
    a • EuclideanSpace.single s c = EuclideanSpace.single s (a * c) := by
  classical
  ext y
  simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases h : y = s <;> simp [h]

/-- A Pauli string sends the basis vector of `s` to that of `s + e`, times `(-1)^(z · s)`. -/
theorem pauliString_single (e z s : ι → ZMod 2) (c : ℂ) :
    pauliString e z (EuclideanSpace.single s c) =
      EuclideanSpace.single (s + e) (bitSign (z ⬝ᵥ s) * c) := by
  rw [pauliString, mul_apply_eq_comp, pauliZString_apply_single, map_smul,
    pauliXString_apply_single, smul_single]
  rfl

/-- The product of two Pauli strings is the Pauli string of the sums of their flips and of their
signs, up to the sign `(-1)^(z · e')` from moving the `z`-string of the first past the `x`-string
of the second. -/
theorem pauliString_mul (e z e' z' : ι → ZMod 2) :
    pauliString e z * pauliString e' z' =
      bitSign (z ⬝ᵥ e') • pauliString (e + e') (z + z') := by
  refine ext_single fun s => ?_
  rw [mul_apply_eq_comp, smul_apply, pauliString_single, pauliString_single, pauliString_single,
    smul_single, dotProduct_add, add_dotProduct, bitSign_add, bitSign_add, add_assoc,
    add_comm e' e]
  congr 1
  ring

/-- The Pauli string without flips and signs is the identity. -/
theorem pauliString_zero : pauliString (0 : ι → ZMod 2) 0 = 1 := by
  refine ext_single fun s => ?_
  rw [pauliString_single, one_apply_eq_self]
  simp

/-- Two Pauli strings commute up to the sign of the dot products of the signs of each with the
flips of the other. -/
theorem pauliString_mul_comm (e z e' z' : ι → ZMod 2) :
    pauliString e z * pauliString e' z' =
      bitSign (z ⬝ᵥ e' + z' ⬝ᵥ e) • (pauliString e' z' * pauliString e z) := by
  rw [pauliString_mul, pauliString_mul, smul_smul, add_comm e' e, add_comm z' z, bitSign_add,
    mul_assoc, bitSign_mul_self, mul_one]

/-- The square of a Pauli string is the identity, up to the sign `(-1)^(z · e)`. -/
theorem pauliString_mul_self (e z : ι → ZMod 2) :
    pauliString e z * pauliString e z = bitSign (z ⬝ᵥ e) • 1 := by
  rw [pauliString_mul, ZModModule.add_self, ZModModule.add_self, pauliString_zero]

/-! ### Single-qubit Pauli operators -/

/-- The Pauli operator `σˣ` at the qubit `i` is the Pauli string with the single flip at `i`. -/
theorem pauliX_eq_pauliString (i : ι) : pauliX i = pauliString (Pi.single i 1) 0 := by
  refine ext_single fun s => ?_
  rw [pauliX_single, pauliString_single]
  simp

/-- The Pauli operator `σᶻ` at the qubit `i` is the Pauli string with the single sign at `i`. -/
theorem pauliZ_eq_pauliString (i : ι) : pauliZ i = pauliString 0 (Pi.single i 1) := by
  refine ext_single fun s => ?_
  rw [pauliZ_single, pauliString_single, single_one_dotProduct, add_zero]
  rfl

/-- The Pauli operator `σʸ` at the qubit `i` is `i` times the Pauli string with the flip and the
sign at `i`. -/
theorem pauliY_eq_pauliString (i : ι) :
    pauliY i = Complex.I • pauliString (Pi.single i 1) (Pi.single i 1) := by
  refine ext_single fun s => ?_
  rw [pauliY_single, smul_apply, pauliString_single, smul_single, single_one_dotProduct]
  congr 1
  rcases bit_eq_zero_or_one (s i) with h | h <;> simp [h, bitSign]

/-- A Pauli string and `σˣ` at the qubit `i` commute up to the sign `(-1)^(z i)`. -/
theorem pauliString_mul_pauliX (e z : ι → ZMod 2) (i : ι) :
    pauliString e z * pauliX i = bitSign (z i) • (pauliX i * pauliString e z) := by
  rw [pauliX_eq_pauliString, pauliString_mul_comm, dotProduct_single_one, zero_dotProduct,
    add_zero]

/-- A Pauli string and `σᶻ` at the qubit `i` commute up to the sign `(-1)^(e i)`. -/
theorem pauliString_mul_pauliZ (e z : ι → ZMod 2) (i : ι) :
    pauliString e z * pauliZ i = bitSign (e i) • (pauliZ i * pauliString e z) := by
  rw [pauliZ_eq_pauliString, pauliString_mul_comm, dotProduct_zero, single_one_dotProduct,
    zero_add]

/-- A Pauli string and `σʸ` at the qubit `i` commute up to the sign `(-1)^(e i + z i)`. -/
theorem pauliString_mul_pauliY (e z : ι → ZMod 2) (i : ι) :
    pauliString e z * pauliY i = bitSign (e i + z i) • (pauliY i * pauliString e z) := by
  rw [pauliY_eq_pauliString, mul_smul_comm, pauliString_mul_comm, dotProduct_single_one,
    single_one_dotProduct, smul_mul_assoc, smul_comm, add_comm]

/-- A Pauli string that commutes up to signs with two operators commutes with their product if
the two signs agree. -/
theorem pauliString_mul_mul_comm (e z : ι → ZMod 2)
    {A B : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)} {a b : ZMod 2}
    (hA : pauliString e z * A = bitSign a • (A * pauliString e z))
    (hB : pauliString e z * B = bitSign b • (B * pauliString e z)) (h : a + b = 0) :
    pauliString e z * (A * B) = A * B * pauliString e z := by
  rw [← mul_assoc, hA, smul_mul_assoc, mul_assoc, hB, mul_smul_comm, smul_smul, ← bitSign_add, h,
    bitSign_zero, one_smul, mul_assoc]

end Quantum
