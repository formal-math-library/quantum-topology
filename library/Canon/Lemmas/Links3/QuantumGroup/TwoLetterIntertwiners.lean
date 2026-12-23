/-
Intertwiners between words of length at most two, as relations between the entries of a matrix.
-/
import Canon.Lemmas.Hopf.FRT.Basic
import Canon.Lemmas.Hopf.FRT.Intertwiner

/-!
# Intertwiners between words of length at most two

A scalar matrix between tensor powers of `V` of degree at most two intertwines the tensor powers of
a square matrix `T` exactly when `T` satisfies a relation that can be written with products of
matrices.

## Main results

* `Published3.intertwines_braiding_iff`: for a matrix on `V ⊗ V` this is `R T₁ T₂ = T₂ T₁ R`.
* `Published3.intertwines_cup_iff`: for a vector of `V ⊗ V` it is `T C Tᵗ = C`.
* `Published3.intertwines_cap_iff`: for a form on `V ⊗ V` it is `Tᵗ D T = D`.
-/

namespace Published3

open Bialgebra.FRT Matrix

universe u v

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι] {H : Type v} [Ring H] [Algebra k H]
  (T : Matrix ι ι H)

/-- A sum over the words of length two. -/
private theorem sum_word_two (f : (Fin 2 → ι) → H) : ∑ I, f I = ∑ a, ∑ b, f ![a, b] := by
  rw [← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype ι] in
/-- A word of length two is given by its two letters. -/
private theorem eq_word_two (I : Fin 2 → ι) : I = ![I 0, I 1] :=
  List.ofFn_injective rfl

/-- The matrix of `R` followed by the flip intertwines the square of `T` with itself exactly when
`R T₁ T₂ = T₂ T₁ R`. -/
theorem intertwines_braiding_iff (R : Matrix (ι × ι) (ι × ι) k) :
    Intertwines T (Matrix.of fun I J : Fin 2 → ι => R (I 1, I 0) (J 0, J 1)) ↔ IsRTT R T := by
  have key : ∀ i j m n : ι,
      ((wordMatrix T 2 * (Matrix.of fun I J : Fin 2 → ι => R (I 1, I 0) (J 0, J 1)).map
          (algebraMap k H)) ![j, i] ![m, n] =
        ((Matrix.of fun I J : Fin 2 → ι => R (I 1, I 0) (J 0, J 1)).map (algebraMap k H) *
          wordMatrix T 2) ![j, i] ![m, n]) ↔
      ∑ a, ∑ b, R (i, j) (a, b) • (T a m * T b n) =
        ∑ a, ∑ b, R (a, b) (m, n) • (T j b * T i a) := fun i j m n => by
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_word_two, sum_word_two, eq_comm,
      Finset.sum_comm (γ := ι) (s := .univ) (f := fun a b => R (a, b) (m, n) • (T j b * T i a))]
    simp [List.ofFn_succ, Algebra.smul_def, Algebra.commutes]
  constructor
  · intro h i j m n
    exact (key i j m n).1 (congrFun (congrFun h ![j, i]) ![m, n])
  · intro h
    ext I J
    have := (key (I 1) (I 0) (J 0) (J 1)).2 (h _ _ _ _)
    rwa [← eq_word_two I, ← eq_word_two J] at this

/-- The vector of `V ⊗ V` with the coordinates `C` intertwines the scalars with the square of `T`
exactly when `T C Tᵗ = C`. -/
theorem intertwines_cup_iff (C : Matrix ι ι k) :
    Intertwines T (Matrix.of fun (I : Fin 2 → ι) (_ : Fin 0 → ι) => C (I 0) (I 1)) ↔
      T * C.map (algebraMap k H) * Tᵀ = C.map (algebraMap k H) := by
  have key : ∀ i j : ι, (wordMatrix T 2 * (Matrix.of fun (I : Fin 2 → ι) (_ : Fin 0 → ι) =>
      C (I 0) (I 1)).map (algebraMap k H)) ![i, j] ![] =
        (T * C.map (algebraMap k H) * Tᵀ) i j := fun i j => by
    rw [Matrix.mul_apply, sum_word_two, Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [List.ofFn_succ, mul_assoc, Algebra.commutes]
  have key' : ∀ i j : ι, ((Matrix.of fun (I : Fin 2 → ι) (_ : Fin 0 → ι) =>
      C (I 0) (I 1)).map (algebraMap k H) * wordMatrix T 0) ![i, j] ![] =
        C.map (algebraMap k H) i j := fun i j => by
    rw [Matrix.mul_apply, Fintype.sum_unique]
    simp
  constructor
  · intro h
    ext i j
    rw [← key, ← key']
    exact congrFun (congrFun h _) _
  · intro h
    ext I J
    obtain rfl : J = ![] := Subsingleton.elim _ _
    rw [eq_word_two I, key, key', h]

/-- The form on `V ⊗ V` with the values `D` intertwines the square of `T` with the scalars exactly
when `Tᵗ D T = D`. -/
theorem intertwines_cap_iff (D : Matrix ι ι k) :
    Intertwines T (Matrix.of fun (_ : Fin 0 → ι) (J : Fin 2 → ι) => D (J 0) (J 1)) ↔
      Tᵀ * D.map (algebraMap k H) * T = D.map (algebraMap k H) := by
  have key : ∀ i j : ι, ((Matrix.of fun (_ : Fin 0 → ι) (J : Fin 2 → ι) =>
      D (J 0) (J 1)).map (algebraMap k H) * wordMatrix T 2) ![] ![i, j] =
        (Tᵀ * D.map (algebraMap k H) * T) i j := fun i j => by
    rw [Matrix.mul_apply, sum_word_two, Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [List.ofFn_succ, ← mul_assoc, Algebra.commutes]
  have key' : ∀ i j : ι, (wordMatrix T 0 * (Matrix.of fun (_ : Fin 0 → ι) (J : Fin 2 → ι) =>
      D (J 0) (J 1)).map (algebraMap k H)) ![] ![i, j] = D.map (algebraMap k H) i j := fun i j => by
    rw [Matrix.mul_apply, Fintype.sum_unique]
    simp
  constructor
  · intro h
    ext i j
    rw [← key, ← key']
    exact (congrFun (congrFun h _) _).symm
  · intro h
    ext I J
    obtain rfl : I = ![] := Subsingleton.elim _ _
    rw [eq_word_two J, key, key', h]

end Published3
