import Canon.TensorCat.Unitary
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# One object with the adjoint of an indefinite form

The category `TensorCat.MatrixPoint` has one object, whose endomorphisms are the complex `2 × 2`
matrices with the product of matrices. Its dagger is the adjoint for the indefinite Hermitian form
`x̄₀ y₁ + x̄₁ y₀`: the conjugate transpose, conjugated by the exchange of the two coordinates. For
the matrix `f` with first row `(1, 1)` and second row `0`, the endomorphism `f† ∘ f` is nilpotent
and not zero, so it is not the square of an endomorphism.

## Main definitions

* `TensorCat.MatrixPoint`: the category with one object, with its dagger.

## Main results

* `TensorCat.MatrixPoint.exists_comp_dagger_ne_comp_self`: some `f† ∘ f` is not the square of an
  endomorphism.
-/

namespace TensorCat

open CategoryTheory
open scoped Matrix

/-- The one object of the category whose endomorphisms are the complex `2 × 2` matrices. -/
inductive MatrixPoint
  /-- The object. -/
  | pt

namespace MatrixPoint

/-- The endomorphisms of the object are the complex `2 × 2` matrices, and composition is their
product. -/
instance : Category MatrixPoint where
  Hom _ _ := Matrix (Fin 2) (Fin 2) ℂ
  id _ := 1
  comp f g := f * g
  id_comp f := one_mul f
  comp_id f := mul_one f
  assoc f g h := mul_assoc f g h

instance : Preadditive MatrixPoint where
  homGroup _ _ := inferInstanceAs (AddCommGroup (Matrix (Fin 2) (Fin 2) ℂ))
  add_comp _ _ _ f f' g := @add_mul (Matrix (Fin 2) (Fin 2) ℂ) _ _ _ f f' g
  comp_add _ _ _ f g g' := @mul_add (Matrix (Fin 2) (Fin 2) ℂ) _ _ _ f g g'

instance : Linear ℂ MatrixPoint where
  homModule _ _ := inferInstanceAs (Module ℂ (Matrix (Fin 2) (Fin 2) ℂ))
  smul_comp _ _ _ r f g := @smul_mul_assoc ℂ (Matrix (Fin 2) (Fin 2) ℂ) _ _ _ r f g
  comp_smul _ _ _ f r g := @mul_smul_comm ℂ (Matrix (Fin 2) (Fin 2) ℂ) _ _ _ r f g

/-- A morphism of the category, as the matrix it is. -/
def toMatrix {a b : MatrixPoint} (f : a ⟶ b) : Matrix (Fin 2) (Fin 2) ℂ := f

/-- The matrix `c` as a morphism. -/
def ofMatrix (a b : MatrixPoint) (c : Matrix (Fin 2) (Fin 2) ℂ) : a ⟶ b := c

/-- The exchange of the two coordinates. -/
def exchange : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem exchange_mul_exchange : exchange * exchange = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exchange]

theorem conjTranspose_exchange : exchangeᴴ = exchange := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exchange]

/-- The dagger is the conjugate transpose, conjugated by the exchange of the two coordinates. -/
instance : DaggerCategory MatrixPoint where
  dagger :=
    { toFun := fun c : Matrix (Fin 2) (Fin 2) ℂ => exchange * cᴴ * exchange
      map_add' := fun c d => by
        change exchange * (c + d)ᴴ * exchange = exchange * cᴴ * exchange + exchange * dᴴ * exchange
        rw [Matrix.conjTranspose_add, mul_add, add_mul]
      map_smul' := fun r c => by
        change exchange * (r • c)ᴴ * exchange = starRingEnd ℂ r • (exchange * cᴴ * exchange)
        have h : (r • c)ᴴ = starRingEnd ℂ r • cᴴ := Matrix.conjTranspose_smul r c
        rw [h, mul_smul_comm, smul_mul_assoc] }
  dagger_comp f g := by
    change exchange * (toMatrix f * toMatrix g)ᴴ * exchange =
      exchange * (toMatrix g)ᴴ * exchange * (exchange * (toMatrix f)ᴴ * exchange)
    rw [Matrix.conjTranspose_mul, ← mul_assoc (exchange * (toMatrix g)ᴴ * exchange),
      ← mul_assoc (exchange * (toMatrix g)ᴴ * exchange), mul_assoc (exchange * (toMatrix g)ᴴ),
      exchange_mul_exchange, mul_one, ← mul_assoc]
  dagger_dagger f := by
    change exchange * (exchange * (toMatrix f)ᴴ * exchange)ᴴ * exchange = toMatrix f
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      conjTranspose_exchange, ← mul_assoc, ← mul_assoc, exchange_mul_exchange, one_mul, mul_assoc,
      exchange_mul_exchange, mul_one]

/-- Some `f† ∘ f` is not the square of an endomorphism: for the matrix `f` with first row `(1, 1)`
and second row `0` it is nilpotent and not zero. -/
theorem exists_comp_dagger_ne_comp_self :
    ∃ f : pt ⟶ pt, ∀ g : pt ⟶ pt, f ≫ DaggerCategory.dagger f ≠ g ≫ g := by
  refine ⟨ofMatrix _ _ !![1, 1; 0, 0], fun g hg => ?_⟩
  have h : !![0, 2; 0, 0] = toMatrix g * toMatrix g := by
    refine Eq.trans ?_ hg
    change _ = !![1, 1; 0, 0] * (exchange * !![1, 1; 0, 0]ᴴ * exchange)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exchange, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        one_add_one_eq_two, -Matrix.cons_mul]
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01 h10 h11
  have hs : toMatrix g 0 0 + toMatrix g 1 1 ≠ 0 := fun h0 => by
    have : (2 : ℂ) = toMatrix g 0 1 * (toMatrix g 0 0 + toMatrix g 1 1) := by rw [h01]; ring
    rw [h0, mul_zero] at this
    exact two_ne_zero this
  have hc : toMatrix g 1 0 = 0 :=
    (mul_eq_zero.1 (show toMatrix g 1 0 * (toMatrix g 0 0 + toMatrix g 1 1) = 0 by
      rw [h10]; ring)).resolve_right hs
  rw [hc, mul_zero, add_zero] at h00
  rw [hc, zero_mul, zero_add] at h11
  exact hs (by rw [mul_self_eq_zero.1 h00.symm, mul_self_eq_zero.1 h11.symm, add_zero])

end MatrixPoint

end TensorCat
