import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.StrandRealisation
import Canon.Published3.TemperleyLieb.TensorMatrix
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The forms of cups and caps on a space with two basis vectors

The proofs let Temperley–Lieb diagrams of loop value `-q - q⁻¹` act on words in two letters through
the form of a cap and that of a cup.  The first is the official form `quantumForm` at `-q`, the
second its dual tensor.
-/

open Published3.TemperleyLieb

namespace Published3.Links.StrandForm

variable {K : Type*} [Field K] (q : Kˣ) (x y : Bool)

/-- **Caps.**  The form of a cap is the official form at `-q`. -/
theorem strandCapForm_eq : Canon.RobertsDouble.strandCapForm q x y =
    quantumForm (-q) (finTwoEquiv.symm x) (finTwoEquiv.symm y) := by
  cases x <;> cases y <;> simp [Canon.RobertsDouble.strandCapForm, quantumForm, finTwoEquiv]

/-- **Cups.**  The form of a cup has the coefficients of the dual tensor of the official form at
`-q`. -/
theorem strandCupForm_eq : Canon.RobertsDouble.strandCupForm q x y =
    (quantumForm (-q))⁻¹ (finTwoEquiv.symm x) (finTwoEquiv.symm y) := by
  have h : ((quantumForm (-q))⁻¹ : GL (Fin 2) K).val = !![0, 1; (((-q)⁻¹ : Kˣ) : K), 0] := rfl
  rw [h]
  cases x <;> cases y <;> simp [Canon.RobertsDouble.strandCupForm, finTwoEquiv]

end Published3.Links.StrandForm
