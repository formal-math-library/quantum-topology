import Canon.RingTheory.PolynomialLaw.Determinant
import Canon.RingTheory.PolynomialLaw.Determinant.Sanity
import Mathlib.GroupTheory.Perm.Sign

universe u

open scoped TensorProduct Polynomial

open Polynomial PolynomialLaw PolynomialLaw.Sanity

namespace NT.Witnesses.RingTheory.PolynomialLaw.Determinant

attribute [-simp] PolynomialLaw.toFun'_eq_toFun

section General

variable {A : Type u} [CommSemiring A]

theorem rTensor_eq_map {S S' B : Type*} [CommSemiring S] [Algebra A S] [CommSemiring S']
    [Algebra A S'] [Semiring B] [Algebra A B] (f : S →ₐ[A] S') (x : S ⊗[A] B) :
    f.toLinearMap.rTensor B x = Algebra.TensorProduct.map f (AlgHom.id A B) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s b => simp [Algebra.TensorProduct.map_tmul]
  | add x y hx hy => simp_all [map_add]

/-- The determinant `x ↦ φ_S(x) * ψ_S(x)` of the diagonal representation `φ ⊕ ψ : R → M₂(A)`. -/
noncomputable def diagDetLaw {R : Type*} [Semiring R] [Algebra A R] (φ ψ : R →ₐ[A] A) :
    R →ₚₗ[A] A where
  toFun' S _ _ := fun x ↦ (algHomLaw φ).toFun' S x * (algHomLaw ψ).toFun' S x
  isCompat' f := by
    funext x
    simp only [Function.comp_apply, rTensor_eq_map, map_mul]
    rw [← rTensor_eq_map, ← rTensor_eq_map, isCompat_apply', isCompat_apply']
    simp only [rTensor_eq_map]

theorem diagDetLaw_toFun'_apply {R : Type*} [Semiring R] [Algebra A R] (φ ψ : R →ₐ[A] A)
    (S : Type u) [CommSemiring S] [Algebra A S] (x : S ⊗[A] R) :
    (diagDetLaw φ ψ).toFun' S x = (algHomLaw φ).toFun' S x * (algHomLaw ψ).toFun' S x := rfl

/-- `det ∘ (φ ⊕ ψ)` is a `2`-dimensional determinant. -/
theorem isDeterminant_diagDetLaw {R : Type*} [Semiring R] [Algebra A R] (φ ψ : R →ₐ[A] A) :
    (diagDetLaw φ ψ).IsDeterminant 2 where
  isMultiplicative S _ _ x y := by
    simp only [diagDetLaw_toFun'_apply, algHomLaw_toFun'_apply, map_mul]
    exact mul_mul_mul_comm _ _ _ _
  map_one S _ _ := by simp [diagDetLaw_toFun'_apply]
  isHomogeneous S _ _ s x := by
    rw [diagDetLaw_toFun'_apply, diagDetLaw_toFun'_apply, algHomLaw_isHomogeneous_one φ,
      algHomLaw_isHomogeneous_one ψ, pow_one, smul_mul_smul_comm, pow_two]

theorem rid_mul {B : Type*} [CommSemiring B] [Algebra A B] (a b : B ⊗[A] A) :
    TensorProduct.rid A B (a * b) = TensorProduct.rid A B a * TensorProduct.rid A B b := by
  have h : ∀ z : B ⊗[A] A, TensorProduct.rid A B z = Algebra.TensorProduct.rid A A B z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s b => simp
    | add x y hx hy => simp_all [map_add]
  rw [h, h, h, map_mul]

end General

/-- The trivial character `ℤ[S₃] → ℤ`. -/
noncomputable def trivChar : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) →ₐ[ℤ] ℤ :=
  MonoidAlgebra.lift ℤ ℤ (Equiv.Perm (Fin 3)) 1

/-- The sign character `ℤ[S₃] → ℤ`. -/
noncomputable def signChar : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) →ₐ[ℤ] ℤ :=
  MonoidAlgebra.lift ℤ ℤ (Equiv.Perm (Fin 3)) ((Units.coeHom ℤ).comp Equiv.Perm.sign)

/-- `det ∘ ρ : ℤ[S₃] →ₚₗ[ℤ] ℤ` for the 2-dimensional representation `ρ = 1 ⊕ sgn` of `S₃`. -/
noncomputable def detTrivSignLaw : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) →ₚₗ[ℤ] ℤ :=
  diagDetLaw trivChar signChar

/-- The determinant `det ∘ (1 ⊕ sgn)` of the symmetric group `S₃` with values in `ℤ`: a
`2`-dimensional determinant in the sense of Chenevier, the determinant of the 2-dimensional
representation `1 ⊕ sgn : S₃ → GL₂(ℤ)` (the example `D = det ∘ ρ` at `d = 2`).

See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, Definition V.1.8.
Catalogue: nt-def-determinant-in-the-sense-of-chenevier-lafforgue. -/
theorem detS3 : detTrivSignLaw.IsDeterminant 2 :=
  isDeterminant_diagDetLaw trivChar signChar

/-- The characteristic polynomial of `g` under `det ∘ (1 ⊕ sgn)` is `(1 - X)(1 - sgn(g) X)`. -/
theorem charpoly_detTrivSignLaw (g : Equiv.Perm (Fin 3)) :
    detTrivSignLaw.charpoly (MonoidAlgebra.of ℤ _ g) =
      (1 - X) * (1 - C ((Equiv.Perm.sign g : ℤˣ) : ℤ) * X) := by
  have h (φ : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) →ₐ[ℤ] ℤ) :
      TensorProduct.rid ℤ ℤ[X] ((algHomLaw φ).toFun' ℤ[X]
        (1 - (X : ℤ[X]) ⊗ₜ[ℤ] MonoidAlgebra.of ℤ _ g)) =
        (algHomLaw φ).charpoly (MonoidAlgebra.of ℤ _ g) := rfl
  rw [charpoly, detTrivSignLaw, diagDetLaw_toFun'_apply, rid_mul, h, h, charpoly_algHomLaw,
    charpoly_algHomLaw]
  simp [trivChar, signChar]

/-- The determinant is genuinely 2-dimensional: a transposition has characteristic polynomial
`1 - X²`, of degree `2`. -/
theorem charpoly_detTrivSignLaw_swap :
    detTrivSignLaw.charpoly (MonoidAlgebra.of ℤ _ (Equiv.swap 0 1)) = 1 - X ^ 2 := by
  rw [charpoly_detTrivSignLaw, Equiv.Perm.sign_swap (by decide)]
  simp only [Units.val_neg, Units.val_one, map_neg, map_one]
  ring

end NT.Witnesses.RingTheory.PolynomialLaw.Determinant
