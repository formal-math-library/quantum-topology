import Canon.Other.Proofs.KnotPolynomial.ColoredJones
import Canon.Other.Proofs.KnotPolynomial.HExpansion

/-!
# The coloured Jones polynomials as series in `h` and as polynomials in `q`

The coloured Jones polynomial is a Laurent polynomial in the bracket variable `A`. Here the
variable is `q = A⁴` of the quantum group: the expansions are at `q = exp h`, that is
`A = exp (h / 4)`, and the predicate says that Laurent polynomials in `q` are the reduced coloured
Jones polynomials of a diagram.
-/

noncomputable section

open PowerSeries

namespace Canon

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The coloured Jones polynomial of a knot diagram expanded at `q = exp h`, `q = A⁴` the
variable of `U_q(sl₂)`, that is at `A = exp (h / 4)`.



-/
def coloredJonesSeries (N : ℕ) : ℚ⟦X⟧ :=
  KnotPolynomial.expSubst (1 / 4) (D.coloredJones N)

/-- The reduced coloured Jones polynomial of a knot diagram expanded at `q = exp h`, `q = A⁴`:
the series of the coloured Jones polynomial divided by that of the unknot's.



-/
def reducedColoredJonesSeries (N : ℕ) : ℚ⟦X⟧ :=
  D.coloredJonesSeries N * (KnotPolynomial.expSubst (1 / 4) (bracketQInt N))⁻¹

/-- The change of variable `q ↦ A⁴` from Laurent polynomials in `q` to ones in `A`. -/
def qToBracketVariable : LaurentPolynomial ℤ →ₐ[ℤ] LaurentPolynomial ℤ :=
  AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulLeft (4 : ℤ))

/-- The Laurent polynomials `j N` in `q` are the reduced coloured Jones polynomials of the knot
diagram `D`: for every colour `N ≥ 1`, `j N` at `q = A⁴` times the unknot's value `[N]` is the
coloured Jones polynomial of `D`.



-/
def IsReducedColoredJonesFamily (j : ℕ → LaurentPolynomial ℤ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → D.coloredJones N = bracketQInt N * qToBracketVariable (j N)

end LinkDiagram

end Canon
