import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Lawrence–Krammer matrices

The index set of pairs of positions and Bigelow's matrices for Artin's generators.
-/

namespace Canon

open Matrix

/-- The index set of the basis `v_{j,k}`: pairs of positions `j < k` among `n`.


-/
def StrandPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}
deriving DecidableEq, Fintype

namespace StrandPair

variable {n : ℕ} {R : Type*} [Zero R] [One R]

/-- The basis vector `v_{j,k}` in coordinates. -/
def basisVector (j k : ℕ) : StrandPair n → R :=
  fun p => if (p.1.1 : ℕ) = j ∧ (p.1.2 : ℕ) = k then 1 else 0

end StrandPair

namespace LawrenceKrammer

open StrandPair

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The image of the basis vector `v_{j,k}` under the generator with index `i`: Bigelow's six
cases. -/
def generatorImage (q t : R) (i j k : ℕ) : StrandPair n → R :=
  if i = j ∧ i + 1 = k then (-(t * q ^ 2)) • basisVector j k
  else if i + 1 = j then
    q • basisVector i k + (q ^ 2 - q) • basisVector i j + (1 - q) • basisVector j k
  else if i = j then basisVector (j + 1) k
  else if i + 1 = k then
    q • basisVector j i + (1 - q) • basisVector j k - ((q ^ 2 - q) * t) • basisVector i k
  else if i = k then basisVector j (k + 1)
  else basisVector j k

/-- The Lawrence–Krammer matrix of a generator of the braid group at parameters `q`, `t`: its
column at the pair `(j, k)` is the image of `v_{j,k}`.


-/
def generatorMatrix (q t : R) (i : Fin (n - 1)) :
    Matrix (StrandPair n) (StrandPair n) R :=
  Matrix.of fun r c => generatorImage q t (i : ℕ) (c.1.1 : ℕ) (c.1.2 : ℕ) r

end LawrenceKrammer

end Canon
