/-
Sample data for numerical tests of braid substitutions and root vectors.
-/
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Sample matrices for tests of root vectors

Four families of rational `2 × 2` matrices, indexed by `Fin 2`, with no relation between them,
and the unit `2` of `ℚ`.  The braid substitution and the root vectors of a word are defined for
arbitrary families of elements of an algebra, so their values at these matrices are explicit
rational matrices; such values detect every change of a sign, a power of `v`, an order of
factors or an exponent in the defining formulas.
-/

namespace QuantumGroup

namespace RootVectorSample

/-- The unit `2` of the field of rational numbers. -/
def two : ℚˣ :=
  Units.mk0 2 (by norm_num)

/-- The unit `2` of `ℚ` is not a root of unity: no positive power of it is `1`. -/
theorem two_pow_ne_one (n : ℕ) (hn : n ≠ 0) : two ^ n ≠ 1 := by
  intro h
  have h1 : (2 : ℚ) ^ n = 1 := by
    have h2 := congrArg (fun u : ℚˣ => (u : ℚ)) h
    simpa [two] using h2
  exact (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hn).ne' h1

/-- Sample values for the symbols `E_0`, `E_1`. -/
def matE : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ :=
  ![!![1, 1; 0, 1], !![1, 0; 2, 1]]

/-- Sample values for the symbols `F_0`, `F_1`. -/
def matF : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ :=
  ![!![0, 1; 1, 0], !![1, 2; 0, 3]]

/-- Sample values for the symbols `K_0`, `K_1`. -/
def matK : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ :=
  ![!![2, 0; 1, 1], !![1, 3; 0, 1]]

/-- Sample values for the symbols `K_0⁻¹`, `K_1⁻¹`; they are not the inverses of the values
of `matK`, since no relation is needed for the tests. -/
def matKinv : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ :=
  ![!![1, 1; 1, 0], !![0, 1; 1, 2]]

/-- The generators `E_0`, `E_1` in the vector representation of `U_q(𝔰𝔩₃)`. -/
def vecE : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ :=
  ![!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0]]

/-- The generators `F_0`, `F_1` in the vector representation of `U_q(𝔰𝔩₃)`. -/
def vecF : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ :=
  ![!![0, 0, 0; 1, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 1, 0]]

/-- The elements `K_0`, `K_1` in the vector representation of `U_q(𝔰𝔩₃)` at `q = 2`. -/
def vecK : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ :=
  ![!![2, 0, 0; 0, 1 / 2, 0; 0, 0, 1], !![1, 0, 0; 0, 2, 0; 0, 0, 1 / 2]]

/-- The elements `K_0⁻¹`, `K_1⁻¹` in the vector representation of `U_q(𝔰𝔩₃)` at `q = 2`. -/
def vecKinv : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ :=
  ![!![1 / 2, 0, 0; 0, 2, 0; 0, 0, 1], !![1, 0, 0; 0, 1 / 2, 0; 0, 0, 2]]

/-- The generators `E_0`, `E_1` in the four-dimensional representation of the quantum group of
type `B₂`, for the Cartan matrix with rows `(2, -2)`, `(-1, 2)`: the basis vectors have weights
`(1, 0)`, `(-1, 1)`, `(1, -1)`, `(-1, 0)` on the two simple coroots. -/
def spinE : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ :=
  ![!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0],
    !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]]

/-- The generators `F_0`, `F_1` in the four-dimensional representation of type `B₂`. -/
def spinF : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ :=
  ![!![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0]]

/-- The elements `K_0`, `K_1` in the four-dimensional representation of type `B₂` at `q = 2`,
with `q_0 = 2` and `q_1 = 4`. -/
def spinK : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ :=
  ![!![2, 0, 0, 0; 0, 1 / 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 1 / 2],
    !![1, 0, 0, 0; 0, 4, 0, 0; 0, 0, 1 / 4, 0; 0, 0, 0, 1]]

/-- The elements `K_0⁻¹`, `K_1⁻¹` in the four-dimensional representation of type `B₂`. -/
def spinKinv : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ :=
  ![!![1 / 2, 0, 0, 0; 0, 2, 0, 0; 0, 0, 1 / 2, 0; 0, 0, 0, 2],
    !![1, 0, 0, 0; 0, 1 / 4, 0, 0; 0, 0, 4, 0; 0, 0, 0, 1]]

end RootVectorSample

end QuantumGroup
