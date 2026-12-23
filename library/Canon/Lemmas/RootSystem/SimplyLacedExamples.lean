/-
Examples of simply laced and affine Cartan data.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# Examples of simply laced and affine Cartan data

`D₄`, `E₈`, `A₁ × A₁`, the affine data `A₂⁽¹⁾` and `D₄⁽¹⁾`, and `A₂` with doubled square lengths.
-/

namespace QuantumGroup.CartanDatum.SimplyLacedExamples

/-- Type `D₄`, with the Cartan matrix of Mathlib. -/
def typeD4 : CartanDatum (Fin 4) :=
  ofSymm (CartanMatrix.D 4) (by decide)
    (fun i j h => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide)
    (by decide)

/-- Type `E₈`, with the Cartan matrix of Mathlib. -/
def typeE8 : CartanDatum (Fin 8) :=
  ofSymm CartanMatrix.E₈ CartanMatrix.E₈_diag CartanMatrix.E₈_off_diag_nonpos
    CartanMatrix.E₈_isSymm

/-- Two isolated nodes, type `A₁ × A₁`. -/
def twoNodes : CartanDatum (Fin 2) :=
  ofSymm !![2, 0; 0, 2] (by decide)
    (fun i j h => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide)
    (by decide)

/-- The affine triangle `A₂⁽¹⁾`. -/
def affineA2 : CartanDatum (Fin 3) :=
  ofSymm !![2, -1, -1; -1, 2, -1; -1, -1, 2] (by decide)
    (fun i j h => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide)
    (by decide)

/-- The affine star `D₄⁽¹⁾`, the node `0` joined to the four others. -/
def affineD4 : CartanDatum (Fin 5) :=
  ofSymm !![2, -1, -1, -1, -1; -1, 2, 0, 0, 0; -1, 0, 2, 0, 0; -1, 0, 0, 2, 0; -1, 0, 0, 0, 2]
    (by decide)
    (fun i j h => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide)
    (by decide)

/-- Type `A₂` with both symmetrizers `2`, so that the roots have square length `4`. -/
def doubledA2 : CartanDatum (Fin 2) where
  cartan := CartanMatrix.A 2
  d _ := 2
  cartan_diag := by decide
  cartan_nonpos := CartanMatrix.A_apply_le_zero_of_ne 2
  d_pos _ := Nat.two_pos
  symm := by decide

end QuantumGroup.CartanDatum.SimplyLacedExamples
