import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.GridWeight
import Canon.Published3.QuantumSl2.BracketRMatrix

/-!
# The weights of a crossing are the entries of the R-matrix

The weight `Canon.QHolonomicity.crossingWeight` of a crossing of two upward strands names the
letters of the upper and of the lower strand. The matrix `Published3.bracketRMatrix` lists the
states at the lower and at the upper ends from left to right.

## Main results

* `Published3.Links.crossingWeight_eq_bracketRMatrix`: the weights are the entries of the matrix for
  a positive crossing, and those of its inverse for a negative one.
-/

namespace Published3.Links

/-- The state of a letter: `true` is the state `+` and `false` the state `-`. -/
def letterState (u : Bool) : Fin 2 := if u then 0 else 1

/-- **The weights of a crossing** are the entries of the R-matrix of the Kauffman bracket for a
positive crossing, whose upper strand starts on the left, and those of the inverse matrix for a
negative one, whose upper strand starts on the right. -/
theorem crossingWeight_eq_bracketRMatrix {R : Type*} [CommRing R] (A : Rˣ) (u l u' l' : Bool) :
    Canon.QHolonomicity.crossingWeight A true u l u' l' =
        (bracketRMatrix A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R)
          (letterState l', letterState u') (letterState u, letterState l) ∧
      Canon.QHolonomicity.crossingWeight A false u l u' l' =
        (↑(bracketRMatrix A)⁻¹ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R)
          (letterState u', letterState l') (letterState l, letterState u) := by
  change _ = (bracketRMatrix A).val _ _ ∧ _ = (bracketRMatrix A).inv _ _
  cases u <;> cases l <;> cases u' <;> cases l' <;>
    simp [Canon.QHolonomicity.crossingWeight, bracketRMatrix, letterState, finProdFinEquiv]

end Published3.Links
