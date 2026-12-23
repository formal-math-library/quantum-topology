import Canon.NumberTheory.BinaryQuadraticForm.Basic
import Canon.RingTheory.DedekindDomain.FractionalIdeal
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm

open Matrix
open scoped MatrixGroups NumberField nonZeroDivisors

noncomputable section

namespace BinaryQuadraticForm

variable {R : Type*} [CommRing R]

/-- A binary quadratic form `Q` over `R` is *integral* if `Q(m, n)` is an integer for all integers
`m, n`; equivalently, its coefficients `a, b, c` are integers (no parity condition on the
middle coefficient `b`).
Original citation: Milne, Algebraic Number Theory, §4.
See more: Bartel, Binary quadratic forms, Definition 2.1.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Bartel, Binary quadratic forms, Definition 2.1.
Catalogue: nt-def-integral-binary-quadratic-form. -/
def IsIntegral (Q : BinaryQuadraticForm R) : Prop :=
  ∀ v : Fin 2 → ℤ, ∃ n : ℤ, Q (fun i => (v i : R)) = n

/-- A binary quadratic form is *nondegenerate* if its discriminant `b² − 4ac` is nonzero.
Original citation: Milne, Algebraic Number Theory, §4.
See more: Bartel, Binary quadratic forms, Definition 2.1.
Catalogue: nt-def-nondegenerate-binary-quadratic-form. -/
def IsNondegenerate (Q : BinaryQuadraticForm R) : Prop :=
  Q.discr ≠ 0

/-- Two binary quadratic forms `Q, Q'` are *(properly) equivalent* if there is a matrix
`(α β; γ δ) ∈ SL₂(ℤ)` with `Q'(X, Y) = Q(αX + βY, γX + δY)`. The matrix is integral for forms over
any `R` (it acts through `SL₂(ℤ) → SL₂(R)`), and its determinant is `+1`.
See more: Bartel, Binary quadratic forms, Definition 2.5.
Original citation: Milne, Algebraic Number Theory, §4.
See more: Bartel, Binary quadratic forms, Definition 2.1.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Bartel, Binary quadratic forms, Definition 2.1.
Catalogue: nt-def-proper-equivalence-of-binary-quadratic-forms. -/
def ProperlyEquivalent (Q Q' : BinaryQuadraticForm R) : Prop :=
  ∃ γ : SL(2, ℤ), MulOpposite.op (SpecialLinearGroup.map (Int.castRingHom R) γ) • Q = Q'

variable {K : Type*} [Field K] [NumberField K]

/-- The binary quadratic form `Q_{a₁,a₂}(X, Y) = N(𝔞)⁻¹ Nm_{K/ℚ}(a₁X + a₂Y)` attached to a
fractional ideal `𝔞` of a quadratic field `K` and an ordered `ℤ`-basis `b = (a₁, a₂)` of `𝔞`, with
`N(𝔞)` the absolute norm. It is the form `[a, b, c]` with `a = Nm(a₁)/N(𝔞)`, `c = Nm(a₂)/N(𝔞)` and
`b = (Nm(a₁ + a₂) − Nm(a₁) − Nm(a₂))/N(𝔞)`, a form over `ℚ`; that it is integral of discriminant
`d_K` is a theorem. Every ordered basis is accepted; the usual orientation condition is
not imposed here.
See more: Sharifi, Algebraic Number Theory.
Catalogue: nt-con-binary-quadratic-form-attached-to-a-fractional-ideal. -/
def ofFractionalIdeal (𝔞 : NonzeroFractionalIdeal (𝓞 K)⁰ K) (b : Module.Basis (Fin 2) ℤ 𝔞.1) :
    BinaryQuadraticForm ℚ :=
  mk (Algebra.norm ℚ (b 0 : K) / FractionalIdeal.absNorm 𝔞.1)
    ((Algebra.norm ℚ ((b 0 : K) + b 1) - Algebra.norm ℚ (b 0 : K) - Algebra.norm ℚ (b 1 : K)) /
      FractionalIdeal.absNorm 𝔞.1)
    (Algebra.norm ℚ (b 1 : K) / FractionalIdeal.absNorm 𝔞.1)

end BinaryQuadraticForm

end
