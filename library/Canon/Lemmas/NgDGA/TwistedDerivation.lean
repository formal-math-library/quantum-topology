import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

/-!
# Twisted derivations of free algebras

For two algebra maps `f g : FreeAlgebra R X →ₐ[R] S` and any values on the generators there is
one linear map `D` with these values and with `D (x * y) = f x * D y + D x * g y`. It is read off
the upper right entry of an algebra map into the two-by-two matrices over `S`. Signed derivations
(`f` the parity automorphism, `g` the identity) and homotopies between two algebra maps are
special cases.
-/

namespace NgDGA

variable {R X : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]

/-- The algebra map into upper triangular two-by-two matrices that carries a twisted derivation
in its upper right entry. -/
private noncomputable def triangular (f g : FreeAlgebra R X →ₐ[R] S) (h : X → S) :
    FreeAlgebra R X →ₐ[R] Matrix (Fin 2) (Fin 2) S :=
  FreeAlgebra.lift R fun x => !![f (FreeAlgebra.ι R x), h x; 0, g (FreeAlgebra.ι R x)]

private theorem triangular_entries (f g : FreeAlgebra R X →ₐ[R] S) (h : X → S)
    (x : FreeAlgebra R X) :
    triangular f g h x 0 0 = f x ∧ triangular f g h x 1 0 = 0 ∧ triangular f g h x 1 1 = g x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Matrix.algebraMap_matrix_apply]
  | grade1 x => simp [triangular]
  | mul a b ha hb =>
    obtain ⟨a0, a1, a2⟩ := ha
    obtain ⟨b0, b1, b2⟩ := hb
    simp [Matrix.mul_apply, Fin.sum_univ_two, a0, a1, a2, b0, b1, b2]
  | add a b ha hb =>
    obtain ⟨a0, a1, a2⟩ := ha
    obtain ⟨b0, b1, b2⟩ := hb
    simp [a0, a1, a2, b0, b1, b2]

/-- The twisted derivation with prescribed values `h` on the generators: it satisfies
`D (x * y) = f x * D y + D x * g y`. -/
noncomputable def twistedDer (f g : FreeAlgebra R X →ₐ[R] S) (h : X → S) :
    FreeAlgebra R X →ₗ[R] S where
  toFun x := triangular f g h x 0 1
  map_add' x y := by simp
  map_smul' r x := by simp

/-- A twisted derivation takes the prescribed value on a generator. -/
@[simp]
theorem twistedDer_ι (f g : FreeAlgebra R X →ₐ[R] S) (h : X → S) (x : X) :
    twistedDer f g h (FreeAlgebra.ι R x) = h x := by
  simp [twistedDer, triangular]

/-- A twisted derivation kills scalars. -/
@[simp]
theorem twistedDer_algebraMap (f g : FreeAlgebra R X →ₐ[R] S) (h : X → S) (r : R) :
    twistedDer f g h (algebraMap R (FreeAlgebra R X) r) = 0 := by
  simp [twistedDer, Matrix.algebraMap_matrix_apply]

/-- A twisted derivation kills one. -/
@[simp]
theorem twistedDer_one (f g : FreeAlgebra R X →ₐ[R] S) (h : X → S) :
    twistedDer f g h 1 = 0 := by
  rw [← map_one (algebraMap R (FreeAlgebra R X))]
  exact twistedDer_algebraMap f g h 1

/-- The twisted Leibniz rule. -/
theorem twistedDer_mul (f g : FreeAlgebra R X →ₐ[R] S) (h : X → S) (x y : FreeAlgebra R X) :
    twistedDer f g h (x * y) = f x * twistedDer f g h y + twistedDer f g h x * g y := by
  simp [twistedDer, Matrix.mul_apply, Fin.sum_univ_two, (triangular_entries f g h x).1,
    (triangular_entries f g h y).2.2]

/-- The twisted Leibniz rule for products of matrices with entries in the free algebra. -/
theorem twistedDer_mapMatrix_mul {l m n : Type*} [Fintype m] (f g : FreeAlgebra R X →ₐ[R] S)
    (h : X → S) (M : Matrix l m (FreeAlgebra R X)) (N : Matrix m n (FreeAlgebra R X)) :
    (M * N).map (twistedDer f g h) =
      M.map f * N.map (twistedDer f g h) + M.map (twistedDer f g h) * N.map g := by
  ext i j
  simp [Matrix.mul_apply, map_sum, twistedDer_mul, Finset.sum_add_distrib]

end NgDGA
