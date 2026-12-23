import Canon.MatrixFactorization.Koszul
import Canon.MatrixFactorization.Tensor
import Canon.MatrixFactorization.Operations

/-!
# Koszul factorizations of finite sequences

The Koszul factorization of a finite sequence of pairs of polynomials: the tensor product of the
rank one factorizations of its terms.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι : Type}

/-- The Koszul factorization of a finite sequence of pairs `(aᵢ, bᵢ)`, each given with the degree
`kᵢ` of `aᵢ`: the tensor product of the rank one factorizations `{aᵢ, bᵢ}`, a factorization of the
sum of the `aᵢ bᵢ`. For the empty sequence it is the polynomial ring in parity `0` and degree `0`,
with zero differential.

See more: khovanov-rozansky-matrix-factorizations-i p.14
See more: khovanov-rozansky-matrix-factorizations-i p.15 -/
noncomputable def koszulList (n : ℕ) :
    (l : List {p : MvPolynomial ι ℚ × MvPolynomial ι ℚ × ℤ //
      HasDegree p.1 p.2.2 ∧ HasDegree p.2.1 (2 * (n + 1) - p.2.2)}) →
    GradedFactorization ι n (l.map fun p => p.1.1 * p.1.2.1).sum
  | [] => GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) (fun _ => 0)
  | p :: l => (koszul n p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).tensor (koszulList n l)

end MatrixFactorization
