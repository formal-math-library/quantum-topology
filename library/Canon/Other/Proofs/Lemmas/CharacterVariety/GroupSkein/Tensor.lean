import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Tensor powers of two-by-two matrices and permutations of the factors

A basis vector of the `n`-th tensor power of the plane is a map `Fin n → Fin 2`, so an operator on
the tensor power is a matrix indexed by such maps. `tensorPower n a` is the `n`-th power of a
matrix `a`, `permMatrix σ` permutes the factors and `permSpan n` is the span of these
permutations.
-/

open Matrix

namespace Canon.CharacterVariety.GroupSkein

variable {n : ℕ}

/-- The matrix of the permutation `σ` of tensor factors: its entry at `(y, x)` is `1` exactly when
`y = x ∘ σ`. -/
def permMatrix (σ : Equiv.Perm (Fin n)) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun y x => if y = x ∘ σ then 1 else 0

/-- The span of the permutations of tensor factors. -/
def permSpan (n : ℕ) : Submodule ℂ (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  Submodule.span ℂ (Set.range permMatrix)

/-- The tensor power of a two-by-two matrix. -/
def tensorPower {R : Type*} [CommRing R] (n : ℕ) (a : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) R :=
  Matrix.of fun y x => ∏ i, a (y i) (x i)

theorem permMatrix_apply (σ : Equiv.Perm (Fin n)) (y x : Fin n → Fin 2) :
    permMatrix σ y x = if y = x ∘ σ then 1 else 0 :=
  rfl

theorem tensorPower_apply {R : Type*} [CommRing R] (a : Matrix (Fin 2) (Fin 2) R)
    (y x : Fin n → Fin 2) : tensorPower n a y x = ∏ i, a (y i) (x i) :=
  rfl

theorem permMatrix_mem_permSpan (σ : Equiv.Perm (Fin n)) : permMatrix σ ∈ permSpan n :=
  Submodule.subset_span ⟨σ, rfl⟩

theorem permMatrix_one : permMatrix (1 : Equiv.Perm (Fin n)) = 1 := by
  ext y x
  simp [permMatrix_apply, Matrix.one_apply]

/-- Permutations of tensor factors compose contravariantly. -/
theorem permMatrix_mul (σ τ : Equiv.Perm (Fin n)) :
    permMatrix σ * permMatrix τ = permMatrix (τ * σ) := by
  ext y z
  rw [Matrix.mul_apply, Finset.sum_eq_single (z ∘ τ)]
  · simp only [permMatrix_apply, ↓reduceIte, mul_one, Equiv.Perm.coe_mul, Function.comp_assoc]
    congr
  · intro x _ hx
    simp [permMatrix_apply, hx]
  · simp

theorem conjTranspose_permMatrix (σ : Equiv.Perm (Fin n)) :
    (permMatrix σ)ᴴ = permMatrix σ⁻¹ := by
  ext y x
  have : x = y ∘ σ ↔ y = x ∘ ⇑σ⁻¹ := by
    rw [← Equiv.comp_symm_eq, eq_comm, Equiv.Perm.inv_def]
  simp only [Matrix.conjTranspose_apply, permMatrix_apply, this]
  split_ifs <;> simp

theorem tensorPower_mul {R : Type*} [CommRing R] (a b : Matrix (Fin 2) (Fin 2) R) :
    tensorPower n (a * b) = tensorPower n a * tensorPower n b := by
  ext y x
  simp only [tensorPower_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem tensorPower_one {R : Type*} [CommRing R] :
    tensorPower n (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext y x
  simp only [tensorPower_apply, Matrix.one_apply, Fintype.prod_boole, funext_iff]
  congr

theorem conjTranspose_tensorPower (a : Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorPower n a)ᴴ = tensorPower n aᴴ := by
  ext y x
  simp [tensorPower_apply, Matrix.conjTranspose_apply, star_prod]

end Canon.CharacterVariety.GroupSkein
