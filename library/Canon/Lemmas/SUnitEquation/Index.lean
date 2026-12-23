import Canon.Lemmas.SUnitEquation.Basic
import Canon.Lemmas.NumberTheory.Roth.Defs

/-!
# Polynomials in blocks of variables: index along hyperplanes, balanced exponents

The auxiliary polynomials of the Subspace Theorem are polynomials in `m` blocks of variables
`X (h, j)`, `h : Fin m`, `j : ι`, with integer coefficients.

* `SUnitEquation.IsMultiHomogeneous P d`: `P` is homogeneous of degree `d h` in the block `h`.
* `SUnitEquation.IndexGE P d b θ`: the index of `P` along the product of the hyperplanes
  `∑ j, b h j * y j = 0`, with the weights `d`, is at least `θ` (in terms of the Hasse
  derivatives `MvPolynomial.hasseDeriv` of the file `Roth/Defs`).
* `SUnitEquation.inForms L P`: `P` written in the coordinates given by the rows of `L`.
* `SUnitEquation.IsBalanced ε d γ`: the exponent `γ` is balanced up to `ε`.
-/

open NumberField

namespace SUnitEquation

variable {m : ℕ} {ι : Type*} [Fintype ι]

/-- A polynomial in the blocks of variables `X (h, j)` is multihomogeneous of multidegree `d`:
every monomial has degree `d h` in the variables of the block `h`. -/
def IsMultiHomogeneous {R : Type*} [CommSemiring R] (P : MvPolynomial (Fin m × ι) R)
    (d : Fin m → ℕ) : Prop :=
  ∀ γ ∈ P.support, ∀ h, ∑ j, γ (h, j) = d h

/-- The index of `P` along the product of the hyperplanes `∑ j, b h j * y j = 0`, for the
weights `d`, is at least `θ`: every Hasse derivative of `P` of order `I` with
`∑ h, (∑ j, I (h, j)) / d h < θ` vanishes on the product of the hyperplanes. -/
def IndexGE {K : Type*} [Field K] (P : MvPolynomial (Fin m × ι) ℤ) (d : Fin m → ℕ)
    (b : Fin m → ι → K) (θ : ℝ) : Prop :=
  ∀ I : Fin m × ι →₀ ℕ, (∑ h, ((∑ j, I (h, j) : ℕ) : ℝ) / d h) < θ →
    ∀ y : Fin m × ι → K, (∀ h, ∑ j, b h j * y (h, j) = 0) →
      MvPolynomial.aeval y (MvPolynomial.hasseDeriv I P) = 0

/-- The polynomial `P` written in the coordinates given by the rows of the integer matrix `L`:
the polynomial `P_L` with rational coefficients such that `P (X) = P_L (L X_1, …, L X_m)`. It
is obtained by substituting `∑ i, L⁻¹ j i * X (h, i)` for `X (h, j)`. -/
noncomputable def inForms [DecidableEq ι] (L : Matrix ι ι ℤ) (P : MvPolynomial (Fin m × ι) ℤ) :
    MvPolynomial (Fin m × ι) ℚ :=
  MvPolynomial.aeval
    (fun p : Fin m × ι =>
      ∑ i, MvPolynomial.C ((L.map (Int.cast : ℤ → ℚ))⁻¹ p.2 i) * MvPolynomial.X (p.1, i)) P

/-- The exponent `γ` of a monomial in the blocks of variables is balanced up to `ε` for the
weights `d`: for every `i` the sum over the blocks `h` of `γ (h, i) / d h` differs from
`m / n`, `n` the number of variables of a block, by at most `ε * m`. -/
def IsBalanced (ε : ℝ) (d : Fin m → ℕ) (γ : Fin m × ι →₀ ℕ) : Prop :=
  ∀ i : ι, |∑ h, (γ (h, i) : ℝ) / d h - (m : ℝ) / Fintype.card ι| ≤ ε * m

end SUnitEquation
