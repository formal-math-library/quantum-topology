import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.RepresentationTheory.Character

open Matrix

namespace SymplecticGroup

section Form

variable (l R : Type*) [DecidableEq l] [Fintype l] [CommRing R]

/-- The standard symplectic form `ω` on `l ⊕ l → R`, `ω(x, y) = (Jx, y)`, where `( , )` is the
dot product and `J = fromBlocks 0 (-1) 1 0` is `Matrix.J`. In coordinates it is
`Σ xᵢ yᵢ₊ₙ − yᵢ xᵢ₊ₙ` (`symplecticForm_eq_sum`). Its matrix in the standard basis is
`Jᵀ = -J`.
See more: A. Kirillov Jr., An Introduction to Lie Groups and Lie Algebras, §2.5, pdf p. 15.
Catalogue: qt-def-vector-representation-of-sp-2n. -/
def symplecticForm : LinearMap.BilinForm R (l ⊕ l → R) :=
  Matrix.toBilin' (J l R)ᵀ

variable {l R}

/-- `ω(x, y) = (Jx, y)`: Kirillov's description of the form through the matrix `J`.
See more: A. Kirillov Jr., An Introduction to Lie Groups and Lie Algebras, §2.5, pdf p. 15.
Catalogue: qt-def-vector-representation-of-sp-2n. -/
theorem symplecticForm_apply (x y : l ⊕ l → R) :
    symplecticForm l R x y = (J l R *ᵥ x) ⬝ᵥ y := by
  rw [symplecticForm, Matrix.toBilin'_apply', dotProduct_mulVec, vecMul_transpose]

/-- `ω(x, y) = Σᵢ xᵢ yᵢ₊ₙ − yᵢ xᵢ₊ₙ`, the printed formula of the form.
See more: A. Kirillov Jr., An Introduction to Lie Groups and Lie Algebras, §2.5, pdf p. 15.
Catalogue: qt-def-vector-representation-of-sp-2n. -/
theorem symplecticForm_eq_sum (x y : l ⊕ l → R) :
    symplecticForm l R x y =
      ∑ i, (x (Sum.inl i) * y (Sum.inr i) - y (Sum.inl i) * x (Sum.inr i)) := by
  rw [symplecticForm_apply, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [J, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr, zero_mulVec, neg_mulVec,
    one_mulVec, zero_add, add_zero, Pi.neg_apply, Function.comp_apply]
  ring

/-- `ω(Ax, Ay)` is the form of the matrix `Aᵀ Jᵀ A`.

See more: A. Kirillov Jr., An Introduction to Lie Groups and Lie Algebras, §2.5, pdf p. 15.
Catalogue: qt-def-vector-representation-of-sp-2n. -/
theorem symplecticForm_mulVec (A : Matrix (l ⊕ l) (l ⊕ l) R) (x y : l ⊕ l → R) :
    symplecticForm l R (A *ᵥ x) (A *ᵥ y) = Matrix.toBilin' (Aᵀ * (J l R)ᵀ * A) x y := by
  rw [symplecticForm, Matrix.toBilin'_apply', Matrix.toBilin'_apply', dotProduct_comm,
    dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc]

/-- Mathlib's symplectic group is Kirillov's `Sp(2n, K)`: a matrix `A` satisfies `A J Aᵀ = J` if
and only if multiplication by `A` preserves the form `symplecticForm l R`, i.e. the form takes the
same value on `A x, A y` as on `x, y`, for all `x, y`.
See more: A. Kirillov Jr., An Introduction to Lie Groups and Lie Algebras, §2.5, pdf p. 15.
Catalogue: qt-def-vector-representation-of-sp-2n. -/
theorem mem_iff_symplecticForm {A : Matrix (l ⊕ l) (l ⊕ l) R} :
    A ∈ symplecticGroup l R ↔
      ∀ x y, symplecticForm l R (A *ᵥ x) (A *ᵥ y) = symplecticForm l R x y := by
  simp only [symplecticForm_mulVec]
  rw [SymplecticGroup.mem_iff', J_transpose]
  constructor
  · intro h x y
    rw [Matrix.mul_neg, Matrix.neg_mul, h, symplecticForm, J_transpose]
  · intro h
    have h' : Matrix.toBilin' (Aᵀ * -J l R * A) = Matrix.toBilin' (-J l R) := by
      refine LinearMap.ext₂ fun x y => ?_
      rw [h x y, symplecticForm, J_transpose]
    have h'' := Matrix.toBilin'.injective h'
    rw [Matrix.mul_neg, Matrix.neg_mul] at h''
    exact neg_injective h''

end Form

section Representation

variable (l R : Type*) [DecidableEq l] [Fintype l] [CommRing R]

/-- The vector (defining) representation of the symplectic group `Sp(2n, R)` on `R²ⁿ`, here on
`l ⊕ l → R`: a symplectic matrix `g` acts by `v ↦ g v` (`Matrix.mulVec`). By
`mem_iff_symplecticForm` the group is the group of `ω`-isometries of this space, so this is the
group's action of the print. Not carried: Def. 4.1's morphism of Lie groups; here a monoid
morphism into `Module.End`.
See more: A. Kirillov Jr., An Introduction to Lie Groups and Lie Algebras, §2.5, pdf p. 15.
See more: A. Kirillov Jr., An Introduction to Lie Groups and Lie Algebras, Def. 4.1, pdf p. 39.
See more: I. Tuba, H. Wenzl, On braided tensor categories of type BCD, §6.1, pdf p. 14.
Catalogue: qt-def-vector-representation-of-sp-2n. -/
def vectorRep : Representation R (symplecticGroup l R) (l ⊕ l → R) where
  toFun g := Matrix.toLin' (g : Matrix (l ⊕ l) (l ⊕ l) R)
  map_one' := by
    rw [OneMemClass.coe_one, Matrix.toLin'_one]
    rfl
  map_mul' _ _ := by
    rw [Submonoid.coe_mul, Matrix.toLin'_mul]
    rfl

variable {l R}

/-- A symplectic matrix acts on a vector by matrix multiplication.
See more: A. Kirillov Jr., An Introduction to Lie Groups and Lie Algebras, §2.5, pdf p. 15.
Catalogue: qt-def-vector-representation-of-sp-2n. -/
@[simp]
theorem vectorRep_apply (g : symplecticGroup l R) (v : l ⊕ l → R) :
    vectorRep l R g v = (g : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ v :=
  Matrix.toLin'_apply _ _

/-- The group acts by isometries of `ω`: `ω(gx, gy) = ω(x, y)`.
See more: A. Kirillov Jr., An Introduction to Lie Groups and Lie Algebras, §2.5, pdf p. 15.
Catalogue: qt-def-vector-representation-of-sp-2n. -/
theorem symplecticForm_vectorRep (g : symplecticGroup l R) (x y : l ⊕ l → R) :
    symplecticForm l R (vectorRep l R g x) (vectorRep l R g y) = symplecticForm l R x y := by
  rw [vectorRep_apply, vectorRep_apply]
  exact mem_iff_symplecticForm.mp g.2 x y

/-- The vector representation is faithful: distinct symplectic matrices act differently.

Catalogue: qt-def-vector-representation-of-sp-2n. -/
theorem vectorRep_injective : Function.Injective (vectorRep l R) := fun _ _ hgh =>
  Subtype.ext (Matrix.toLin'.injective hgh)

omit [DecidableEq l] in
/-- The space of the vector representation has dimension `2 · card l` (`2N` for `Sp(2N)`).
See more: I. Tuba, H. Wenzl, On braided tensor categories of type BCD, §6.1, pdf p. 14.
Catalogue: qt-def-vector-representation-of-sp-2n. -/
theorem finrank_vectorRep [StrongRankCondition R] :
    Module.finrank R (l ⊕ l → R) = 2 * Fintype.card l := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, two_mul]

end Representation

section FDRep

universe u

variable (l R : Type u) [DecidableEq l] [Fintype l] [CommRing R]

/-- The vector representation as an object of the category `FDRep R Sp` of finite
representations of the symplectic group (Tuba and Wenzl's `X_[1]`). The index type `l` lies in
the universe of the scalars, as `FDRep` asks of the space.
See more: I. Tuba, H. Wenzl, On braided tensor categories of type BCD, §6.1, pdf p. 14.
Catalogue: qt-def-vector-representation-of-sp-2n. -/
noncomputable def vectorFDRep : FDRep R (symplecticGroup l R) :=
  FDRep.of (vectorRep l R)

/-- The character of the vector representation is the trace of the matrix:
`χ_V(g) = tr g`.

Catalogue: qt-def-vector-representation-of-sp-2n. -/
theorem vectorFDRep_character {K : Type u} [Field K] (g : symplecticGroup l K) :
    (vectorFDRep l K).character g = Matrix.trace (g : Matrix (l ⊕ l) (l ⊕ l) K) := by
  change LinearMap.trace K (l ⊕ l → K) (Matrix.toLin' (g : Matrix (l ⊕ l) (l ⊕ l) K)) = _
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (l ⊕ l)), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']

end FDRep

end SymplecticGroup

namespace LieAlgebra.Symplectic

open SymplecticGroup

variable (l R : Type*) [DecidableEq l] [Fintype l] [CommRing R]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The vector representation of `sp(2n, R)` on `R²ⁿ`, here on `l ⊕ l → R`, as a morphism of
Lie algebras `sp → gl(l ⊕ l → R)`: a matrix of `sp` acts by `v ↦ A v`. It is `LieModule.toEnd`
of Mathlib's Lie module of square matrices on column vectors, restricted to the subalgebra `sp`.
See more: A. Kirillov Jr., An Introduction to Lie Groups and Lie Algebras, Thm. 6.33, pdf p. 75.
See more: A. Kirillov Jr., An Introduction to Lie Groups and Lie Algebras, Def. 4.1, pdf p. 39.
Catalogue: qt-def-vector-representation-of-sp-2n. -/
def vectorRep : sp l R →ₗ⁅R⁆ Module.End R (l ⊕ l → R) :=
  LieModule.toEnd R (sp l R) (l ⊕ l → R)

variable {l R}

/-- A matrix of `sp` acts on a vector by matrix multiplication.
See more: A. Kirillov Jr., An Introduction to Lie Groups and Lie Algebras, Thm. 6.33, pdf p. 75.
Catalogue: qt-def-vector-representation-of-sp-2n. -/
@[simp]
theorem vectorRep_apply (A : sp l R) (v : l ⊕ l → R) :
    vectorRep l R A v = (A : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ v :=
  rfl

/-- The printed equation of `sp(2n, K)`: `a ∈ sp` if and only if `a + J aᵗ J⁻¹ = 0`.
See more: A. Kirillov Jr., An Introduction to Lie Groups and Lie Algebras, App. C.3, pdf p. 127.
See more: A. Kirillov Jr., An Introduction to Lie Groups and Lie Algebras, Thm. 2.29, pdf p. 18.
Catalogue: qt-def-vector-representation-of-sp-2n. -/
theorem mem_sp_iff {A : Matrix (l ⊕ l) (l ⊕ l) R} :
    A ∈ sp l R ↔ A + J l R * Aᵀ * (J l R)⁻¹ = 0 := by
  rw [sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, J_inv]
  have hJ := J_squared l R
  constructor
  · intro h
    calc A + J l R * Aᵀ * -J l R = A - J l R * (Aᵀ * J l R) := by noncomm_ring
      _ = A - J l R * (J l R * -A) := by rw [h]
      _ = A + (J l R * J l R) * A := by noncomm_ring
      _ = 0 := by rw [hJ]; noncomm_ring
  · intro h
    have hA : A = J l R * Aᵀ * J l R :=
      calc A = -(J l R * Aᵀ * -J l R) := eq_neg_of_add_eq_zero_left h
        _ = J l R * Aᵀ * J l R := by noncomm_ring
    calc Aᵀ * J l R = -(J l R * J l R) * Aᵀ * J l R := by rw [hJ]; noncomm_ring
      _ = J l R * -(J l R * Aᵀ * J l R) := by noncomm_ring
      _ = J l R * -A := by rw [← hA]

/-- The Lie algebra acts by infinitesimal isometries of `ω`: `ω(Ax, y) + ω(x, Ay) = 0`.
See more: A. Kirillov Jr., An Introduction to Lie Groups and Lie Algebras, Thm. 2.29, pdf p. 18.
Catalogue: qt-def-vector-representation-of-sp-2n. -/
theorem symplecticForm_vectorRep (A : sp l R) (x y : l ⊕ l → R) :
    symplecticForm l R (vectorRep l R A x) y + symplecticForm l R x (vectorRep l R A y) = 0 := by
  have h2 : (A : Matrix (l ⊕ l) (l ⊕ l) R) ∈ skewAdjointMatricesLieSubalgebra (J l R) := A.2
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h2
  have hA : ((A : Matrix (l ⊕ l) (l ⊕ l) R))ᵀ * J l R = J l R * -(A : Matrix _ _ R) := h2
  rw [vectorRep_apply, vectorRep_apply, symplecticForm_apply, symplecticForm_apply,
    dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec, ← add_dotProduct,
    ← add_mulVec, hA, Matrix.mul_neg, add_neg_cancel, zero_mulVec, zero_dotProduct]

end LieAlgebra.Symplectic
