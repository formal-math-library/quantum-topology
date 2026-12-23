import Canon.Other.Proofs.Lemmas.KnotPolynomial.SeifertMatrix.Polynomial
import Canon.Published3.Knot.SeifertPencil

/-!
# The Alexander matrix of a Seifert matrix

The matrix `t V - Vᵀ` over the Laurent polynomials of `Canon.seifertPencil` is that of
`Published3.alexanderMatrix`.
-/

namespace Published3.Links.SeifertPencil

/-- The two forms of the Alexander matrix `t V - Vᵀ` of a Seifert matrix `V` are equal. -/
theorem seifertPencil_eq {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) :
    Canon.seifertPencil V = alexanderMatrix V :=
  rfl

end Published3.Links.SeifertPencil
