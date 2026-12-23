import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.Braid.LawrenceKrammer.Matrix
import Canon.Other.Proofs.Lemmas.Braid.LawrenceKrammer.Relations
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The Lawrence–Krammer representation by matrices

Bigelow's explicit matrices for the Lawrence–Krammer representation of the braid group, for any
values of the two parameters in a commutative ring, and the ring of Laurent polynomials in the two
parameters.
-/

namespace Canon

open Matrix

namespace LawrenceKrammer

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The matrix of a generator as an invertible matrix, for units `q`, `t`. -/
def generatorGL (q t : Rˣ) (i : Fin (n - 1)) : GL (StrandPair n) R where
  val := generatorMatrix (q : R) t i
  inv := (↑(t * q ^ 3)⁻¹ : R) • (generatorMatrix (q : R) t i * generatorMatrix (q : R) t i +
    ((q : R) + t * (q : R) ^ 2 - 1) • generatorMatrix (q : R) t i +
    ((t : R) * (q : R) ^ 3 - q - t * (q : R) ^ 2) • 1)
  val_inv := generatorMatrix_mul_inverse q t i
  inv_val := mul_eq_one_comm.mp (generatorMatrix_mul_inverse q t i)

end LawrenceKrammer

/-- The Lawrence–Krammer representation of the braid group with parameters `q`, `t`, units of a
commutative ring: the homomorphism to invertible matrices, indexed by pairs `j < k`, that sends
every generator to Bigelow's matrix.


-/
def lawrenceKrammer {n : ℕ} {R : Type*} [CommRing R] (q t : Rˣ) :
    BraidGroup n →* GL (StrandPair n) R :=
  BraidGroup.lift (LawrenceKrammer.generatorGL q t)
    (fun _ _ h => Units.ext (LawrenceKrammer.generatorMatrix_comm (q : R) t h))
    (fun _ _ h => Units.ext (LawrenceKrammer.generatorMatrix_braid (q : R) t h))

/-- The ring `Λ = ℤ[q^±1, t^±1]` of Laurent polynomials in two variables, as the group ring of
`ℤ × ℤ`.


-/
abbrev LawrenceKrammerRing : Type := AddMonoidAlgebra ℤ (ℤ × ℤ)

namespace LawrenceKrammerRing

/-- The monomial with the given pair of exponents, as a unit. -/
noncomputable def monomialUnit (a : ℤ × ℤ) : LawrenceKrammerRingˣ where
  val := AddMonoidAlgebra.single a 1
  inv := AddMonoidAlgebra.single (-a) 1
  val_inv := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  inv_val := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

/-- The variable `q` of the Laurent ring, a unit.

-/
noncomputable def qUnit : LawrenceKrammerRingˣ := monomialUnit (1, 0)

/-- The variable `t` of the Laurent ring, a unit.

-/
noncomputable def tUnit : LawrenceKrammerRingˣ := monomialUnit (0, 1)

end LawrenceKrammerRing

end Canon
