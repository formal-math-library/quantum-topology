import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Operators between tensor powers of `ℂⁿ` as matrices

For the free orthogonal quantum groups we write a linear map from the `k`-th to the `l`-th tensor
power of `ℂⁿ` as a matrix indexed by multi-indices `Fin l → Fin n` and `Fin k → Fin n`.  This file
provides the tensor product of such operators, transport along equalities of lengths, and the
operators that insert the vector of a nondegenerate matrix at a given position.
-/

namespace FreeOrth

open Matrix

/-- Linear maps from the `k`-th to the `l`-th tensor power of `ℂⁿ`, as matrices. -/
abbrev TMat (n k l : ℕ) : Type :=
  Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ

variable {n k k' k'' l l' l'' m m' : ℕ}

/-- Transport of an operator along equalities of the numbers of tensor factors. -/
def castM (h : k = k') (h' : l = l') (X : TMat n k l) : TMat n k' l' :=
  X.submatrix (fun I i => I (Fin.cast h' i)) (fun J j => J (Fin.cast h j))

/-- Transport along equalities that hold by reflexivity does nothing. -/
@[simp]
theorem castM_rfl (h : k = k) (h' : l = l) (X : TMat n k l) : castM h h' X = X := rfl

/-- Entries of a transported operator. -/
theorem castM_apply (h : k = k') (h' : l = l') (X : TMat n k l) (I : Fin l' → Fin n)
    (J : Fin k' → Fin n) :
    castM h h' X I J = X (fun i => I (Fin.cast h' i)) (fun j => J (Fin.cast h j)) := rfl

/-- Two transports compose. -/
@[simp]
theorem castM_castM (h : k = k') (h' : l = l') (g : k' = k'') (g' : l' = l'')
    (X : TMat n k l) : castM g g' (castM h h' X) = castM (h.trans g) (h'.trans g') X := rfl

/-- Transport respects composition. -/
theorem castM_mul (h : k = k') (h' : l = l') (g : m = m') (X : TMat n l m) (Y : TMat n k l) :
    castM h g (X * Y) = castM h' g X * castM h h' Y := by
  subst h h' g; rfl

/-- The tensor product of two operators. -/
def tens (A : TMat n k l) (B : TMat n k' l') : TMat n (k + k') (l + l') :=
  Matrix.of fun I J =>
    A (fun i => I (Fin.castAdd l' i)) (fun j => J (Fin.castAdd k' j)) *
      B (fun i => I (Fin.natAdd l i)) (fun j => J (Fin.natAdd k j))

/-- Entries of a tensor product. -/
theorem tens_apply (A : TMat n k l) (B : TMat n k' l') (I : Fin (l + l') → Fin n)
    (J : Fin (k + k') → Fin n) :
    tens A B I J = A (fun i => I (Fin.castAdd l' i)) (fun j => J (Fin.castAdd k' j)) *
      B (fun i => I (Fin.natAdd l i)) (fun j => J (Fin.natAdd k j)) := rfl

/-- Entries of a tensor product at concatenated multi-indices. -/
@[simp]
theorem tens_append (A : TMat n k l) (B : TMat n k' l') (I : Fin l → Fin n) (I' : Fin l' → Fin n)
    (J : Fin k → Fin n) (J' : Fin k' → Fin n) :
    tens A B (Fin.append I I') (Fin.append J J') = A I J * B I' J' := by
  simp [tens_apply]

/-- A sum over multi-indices of length `k + k'` is a double sum. -/
theorem sum_append {M : Type*} [AddCommMonoid M] (f : (Fin (k + k') → Fin n) → M) :
    ∑ I, f I = ∑ I : Fin k → Fin n, ∑ I' : Fin k' → Fin n, f (Fin.append I I') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv k k') _ _ fun _ => rfl).symm

/-- Two operators agree when they agree at concatenated multi-indices. -/
theorem ext_append {X Y : TMat n (k + k') (l + l')}
    (h : ∀ I I' J J', X (Fin.append I I') (Fin.append J J') =
      Y (Fin.append I I') (Fin.append J J')) : X = Y := by
  ext I J
  have hI := @Fin.append_castAdd_natAdd (m := l) (n := l') (α := Fin n) (f := I)
  have hJ := @Fin.append_castAdd_natAdd (m := k) (n := k') (α := Fin n) (f := J)
  rw [← hI, ← hJ]
  exact h _ _ _ _

/-- The interchange law. -/
theorem tens_mul (A : TMat n l m) (B : TMat n l' m') (C : TMat n k l) (D : TMat n k' l') :
    tens A B * tens C D = tens (A * C) (B * D) := by
  refine ext_append fun I I' J J' => ?_
  simp only [Matrix.mul_apply, sum_append, tens_append, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The tensor product of identities is the identity. -/
@[simp]
theorem tens_one : tens (1 : TMat n k k) (1 : TMat n k' k') = 1 := by
  refine ext_append fun I I' J J' => ?_
  simp only [tens_append, Matrix.one_apply]
  have key : Fin.append I I' = Fin.append J J' ↔ I = J ∧ I' = J' := by
    refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
    simpa using (Fin.appendEquiv k k' (α := Fin n)).injective (a₁ := (I, I')) (a₂ := (J, J')) h
  simp only [key]
  by_cases h : I = J <;> by_cases h' : I' = J' <;> simp [h, h']

/-- The adjoint of a tensor product. -/
theorem tens_conjTranspose (A : TMat n k l) (B : TMat n k' l') :
    (tens A B)ᴴ = tens Aᴴ Bᴴ := by
  ext I J
  simp [tens_apply]

/-- The tensor product is additive on the left. -/
theorem tens_add_left (A A' : TMat n k l) (B : TMat n k' l') :
    tens (A + A') B = tens A B + tens A' B := by
  ext I J; simp [tens_apply, add_mul]

/-- The tensor product is additive on the right. -/
theorem tens_add_right (A : TMat n k l) (B B' : TMat n k' l') :
    tens A (B + B') = tens A B + tens A B' := by
  ext I J; simp [tens_apply, mul_add]

/-- The tensor product is homogeneous on the left. -/
theorem tens_smul_left (z : ℂ) (A : TMat n k l) (B : TMat n k' l') :
    tens (z • A) B = z • tens A B := by
  ext I J; simp [tens_apply, mul_assoc]

/-- The tensor product is homogeneous on the right. -/
theorem tens_smul_right (z : ℂ) (A : TMat n k l) (B : TMat n k' l') :
    tens A (z • B) = z • tens A B := by
  ext I J; simp [tens_apply, mul_left_comm]

/-- A tensor product with zero on the left. -/
@[simp]
theorem tens_zero_left (B : TMat n k' l') : tens (0 : TMat n k l) B = 0 := by
  ext I J; simp [tens_apply]

/-- A tensor product with zero on the right. -/
@[simp]
theorem tens_zero_right (A : TMat n k l) : tens A (0 : TMat n k' l') = 0 := by
  ext I J; simp [tens_apply]

/-- Associativity of the tensor product, up to transport. -/
theorem tens_assoc (A : TMat n k l) (B : TMat n k' l') (C : TMat n k'' l'') :
    tens (tens A B) C =
      castM (Nat.add_assoc k k' k'').symm (Nat.add_assoc l l' l'').symm (tens A (tens B C)) := by
  ext I J
  simp only [tens_apply, castM_apply, mul_assoc]
  congr <;> funext i <;> apply congrArg <;> apply Fin.ext <;> simp [Nat.add_assoc]

/-- Tensoring on the right with the identity on no factor. -/
theorem tens_one_zero (A : TMat n k l) : tens A (1 : TMat n 0 0) = A := by
  ext I J
  simp [tens_apply, Matrix.one_apply, Subsingleton.elim _ (fun j : Fin 0 => j.elim0)]

/-- A nondegenerate matrix `mat` whose vector in `ℂⁿ ⊗ ℂⁿ` has norm one and solves the conjugate
equations with parameter `beta`. -/
structure CupData (n : ℕ) where
  /-- The coefficient of `eᵢ ⊗ eⱼ` in the vector is the entry `(i, j)`. -/
  mat : Matrix (Fin n) (Fin n) ℂ
  /-- The value of the snake. -/
  beta : ℝ
  beta_ne : beta ≠ 0
  trace_eq_one : (matᴴ * mat).trace = 1
  conj_mul : mat.map (starRingEnd ℂ) * mat = (beta : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

namespace CupData

variable (D : CupData n)

/-- The matrix times its entrywise conjugate is also the scalar `beta`. -/
theorem mul_conj : D.mat * D.mat.map (starRingEnd ℂ) = (D.beta : ℂ) • 1 := by
  have h := congrArg (fun M => M.map (starRingEnd ℂ)) D.conj_mul
  simp only [Matrix.map_mul, Matrix.map_map] at h
  rw [show (starRingEnd ℂ) ∘ (starRingEnd ℂ) = id from funext fun x => Complex.conj_conj x,
    Matrix.map_id] at h
  rw [h]
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- The vector, as an operator from no factor to two factors. -/
def cupVec : TMat n 0 2 :=
  Matrix.of fun I _ => D.mat (I 0) (I 1)

/-- The multi-index map omitting the positions `i` and `i + 1`. -/
def skip (i : ℕ) (p : Fin k) : Fin (k + 2) :=
  ⟨if (p : ℕ) < i then p else p + 2, by split <;> omega⟩

/-- Insertion of two values at the positions `i` and `i + 1`. -/
def ins {α : Type*} (i : Fin (k + 1)) (J : Fin k → α) (a b : α) : Fin (k + 2) → α := fun p =>
  if h : (p : ℕ) < i then J ⟨p, by omega⟩
  else if h₁ : (p : ℕ) = i then a
  else if h₂ : (p : ℕ) = i + 1 then b
  else J ⟨p - 2, by omega⟩

/-- The vector inserted at the positions `i` and `i + 1`. -/
def cupAt (i : Fin (k + 1)) : TMat n k (k + 2) :=
  Matrix.of fun I J => if (fun p => I (skip i p)) = J then
    D.mat (I ⟨i, by omega⟩) (I ⟨i + 1, by omega⟩) else 0

end CupData

end FreeOrth
