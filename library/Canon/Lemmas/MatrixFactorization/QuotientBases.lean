import Canon.Lemmas.MatrixFactorization.QuotientMatrix

/-!
# Two bases of the quotient by a monic polynomial adapted to the multiplication by the variable

Let `P` be a monic polynomial of degree `r` in `y` over `S = ℚ[x_i]`, and write
`P = y v + P(0)`.  On the quotient `S[y]/(P)`, with its basis `1, y, …, y^(r-1)`, the
multiplication by `y` takes the basis `1, y, …, y^(r-2), v` to the basis `y, y², …, y^(r-1), 1`
multiplied by `1, …, 1, -P(0)`.  This file defines the matrices of these two bases in
coordinates, for every `r` (for `r = 0` they are empty):

* `MatrixFactorization.srcMat P r`: the columns are `1, y, …, y^(r-2), v`;
* `MatrixFactorization.srcInv P r`: the inverse of `srcMat P r` when `P` is monic of degree `r`;
* `MatrixFactorization.tgtMat κ r`: the columns are `y, y², …, y^(r-1), 1`, a permutation matrix,
  with inverse its transpose;
* `MatrixFactorization.tgtDeg s r`: the degrees of the second basis when `yⁱ` has degree
  `s + 2 i`.
-/

open Polynomial

namespace MatrixFactorization

variable {κ : Type}

/-- The matrix whose columns are the basis `1, y, …, y^(r-2), v` of `S[y]/(P)`, where
`v = (P - P(0)) / y`, in coordinates for the basis `1, y, …, y^(r-1)`: the last column is the
vector of the coefficients of `v`, the others are unit vectors. -/
noncomputable def srcMat (P : (MvPolynomial κ ℚ)[X]) (r : ℕ) :
    Matrix (Fin r) (Fin r) (MvPolynomial κ ℚ) :=
  Matrix.of fun i j => if (j : ℕ) + 1 = r then P.coeff ((i : ℕ) + 1) else if i = j then 1 else 0

/-- The inverse of `srcMat P r` for a monic polynomial `P` of degree `r`: the coordinates in the
basis `1, y, …, y^(r-2), v`. -/
noncomputable def srcInv (P : (MvPolynomial κ ℚ)[X]) (r : ℕ) :
    Matrix (Fin r) (Fin r) (MvPolynomial κ ℚ) :=
  Matrix.of fun i j => if (j : ℕ) + 1 = r then (if (i : ℕ) + 1 = r then 1 else -P.coeff ((i : ℕ) + 1))
    else if i = j then 1 else 0

/-- The matrix whose columns are the basis `y, y², …, y^(r-1), 1` in coordinates for the basis
`1, y, …, y^(r-1)`: a permutation matrix. -/
noncomputable def tgtMat (κ : Type) (r : ℕ) : Matrix (Fin r) (Fin r) (MvPolynomial κ ℚ) :=
  Matrix.of fun i j => if (j : ℕ) + 1 = r then (if (i : ℕ) = 0 then 1 else 0)
    else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- The degrees of the basis `y, y², …, y^(r-1), 1`, when `yⁱ` has degree `s + 2 i`. -/
def tgtDeg (s : ℤ) (r : ℕ) (j : Fin r) : ℤ :=
  if (j : ℕ) + 1 = r then s else s + 2 * ((j : ℕ) : ℤ) + 2

theorem srcMat_apply (P : (MvPolynomial κ ℚ)[X]) (r : ℕ) (i j : Fin r) :
    srcMat P r i j = if (j : ℕ) + 1 = r then P.coeff ((i : ℕ) + 1) else if i = j then 1 else 0 :=
  rfl

theorem srcInv_apply (P : (MvPolynomial κ ℚ)[X]) (r : ℕ) (i j : Fin r) :
    srcInv P r i j = if (j : ℕ) + 1 = r then (if (i : ℕ) + 1 = r then 1 else -P.coeff ((i : ℕ) + 1))
      else if i = j then 1 else 0 :=
  rfl

theorem tgtMat_apply (r : ℕ) (i j : Fin r) :
    tgtMat κ r i j = if (j : ℕ) + 1 = r then (if (i : ℕ) = 0 then 1 else 0)
      else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 :=
  rfl

end MatrixFactorization
