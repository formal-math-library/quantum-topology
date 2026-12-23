import Canon.Other.Proofs.Lemmas.Braid.Burau.Coloured
import Canon.Other.Proofs.Lemmas.LinearAlgebra.AdjugateKernel
import Mathlib.Data.Matrix.Basic

/-!
# The minor of a coloured Burau matrix

The vector `1 - T` of the colours is carried along by the coloured Burau matrices, as are the tail
products from the left. So when the colours come back to themselves the adjugate of one less the
matrix is its last principal minor times these two vectors, and the minor changes under a rotation
of the word only by the difference of the last colours from one.

## Main results

* `Canon.BraidWord.burauMatrix_mulVec_oneSub`
* `Canon.BraidWord.burauMinor_rotate`
-/

noncomputable section

namespace Canon.BraidWord

open BraidGroup Matrix

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Colours passed through a word are permuted. -/
theorem labelThrough_append {A : Type*} : ∀ (u v : BraidWord n) (T : Fin n → A),
    labelThrough (u ++ v : BraidWord n) T = labelThrough v (labelThrough u T)
  | [], _, _ => rfl
  | l :: u, v, T => labelThrough_append u v (labelBelow l T)

/-- The matrix of a concatenation is the product. -/
theorem burauMatrix_append : ∀ (u v : BraidWord n) (T : Fin n → Rˣ),
    burauMatrix (u ++ v : BraidWord n) T = burauMatrix v (labelThrough u T) * burauMatrix u T
  | [], v, T => by simp [burauMatrix, labelThrough]
  | l :: u, v, T => by
    rw [List.cons_append, burauMatrix, burauMatrix_append u v, burauMatrix, labelThrough,
      Matrix.mul_assoc]

/-- The vector `1 - T` of the colours goes to that of the colours below. -/
theorem burauMatrix_mulVec_oneSub : ∀ (w : BraidWord n) (T : Fin n → Rˣ),
    burauMatrix w T *ᵥ (fun p => 1 - (T p : R)) = fun p => 1 - ((labelThrough w T p : Rˣ) : R)
  | [], T => by simp [burauMatrix, labelThrough]
  | l :: w, T => by
    rw [burauMatrix, ← Matrix.mulVec_mulVec, labelThrough]
    rw [show burauLetter T l *ᵥ (fun p => 1 - (T p : R)) = fun p =>
        1 - ((labelBelow l T p : Rˣ) : R) from ?_,
      burauMatrix_mulVec_oneSub w]
    obtain ⟨i, b⟩ := l
    have hne := left_ne_right i
    funext p
    simp only [Matrix.mulVec, dotProduct, burauLetter, Matrix.of_apply, labelBelow,
      Function.comp_apply]
    rcases em (p = left i) with rfl | h₁
    · cases b <;> simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]
      linear_combination (1 - (T (right i) : R)) * (T (left i)).inv_mul
    rcases em (p = right i) with rfl | h₂
    · cases b <;> simp [h₁, Pi.single_apply, add_mul, Finset.sum_add_distrib]
      ring
    · simp [h₁, h₂, Pi.single_apply, Equiv.swap_apply_of_ne_of_ne]

/-- Two words that pass colours in the same way in every semidirect product have the same
coloured Burau matrix. -/
theorem burauMatrix_congr {u v : BraidWord n} (T : Fin n → Rˣ)
    (h : ∀ x : Fin n → Multiplicative (Fin n → R) ⋊[unitAction (MonoidHom.id Rˣ) (Fin n → R)] Rˣ,
      colourThrough u x = colourThrough v x) : burauMatrix u T = burauMatrix v T := by
  have h' := h (moduleColour _ _ (fun p => Pi.single p 1) T)
  rw [colourThrough_moduleColour, colourThrough_moduleColour] at h'
  ext p q
  have e := congrFun (congrArg (fun y => y.left.toAdd) (congrFun h' p)) q
  simpa [moduleColour, Finset.sum_apply, Pi.single_apply] using e

/-- Colours pass back to themselves through a crossing and its inverse. -/
theorem letterColour_cancel {G : Type*} [Group G] (i : Fin (n - 1)) (b : Bool) (x : Fin n → G) :
    letterColour (i, !b) (letterColour (i, b) x) = x := by
  have hne := left_ne_right i
  funext p
  rcases em (p = left i) with rfl | h₁
  · cases b <;> simp [letterColour, hne.symm, mul_assoc]
  rcases em (p = right i) with rfl | h₂
  · cases b <;> simp [letterColour, h₁, mul_assoc]
  · simp [letterColour, h₁, h₂]

/-- The coloured Burau matrix of a crossing is invertible. -/
theorem isUnit_det_burauLetter (T : Fin n → Rˣ) (l : Fin (n - 1) × Bool) :
    IsUnit (burauLetter T l).det := by
  obtain ⟨i, b⟩ := l
  have h := congrArg Matrix.det (burauMatrix_congr (u := [(i, b), (i, !b)]) (v := []) T
    fun x => letterColour_cancel i b x)
  simp only [burauMatrix, Matrix.det_mul, Matrix.det_one, one_mul] at h
  exact IsUnit.of_mul_eq_one_right _ h

/-- A coloured Burau matrix is invertible. -/
theorem isUnit_det_burauMatrix : ∀ (w : BraidWord n) (T : Fin n → Rˣ),
    IsUnit (burauMatrix w T).det
  | [], T => by simp [burauMatrix]
  | l :: w, T => by
    rw [burauMatrix, Matrix.det_mul]
    exact (isUnit_det_burauMatrix w _).mul (isUnit_det_burauLetter T l)

variable {m : ℕ}

/-- The last tail product is one. -/
theorem tailProduct_last (T : Fin (m + 1) → Rˣ) : tailProduct T (Fin.last m) = 1 :=
  Finset.prod_eq_one fun _ hs => absurd (Finset.mem_Ioi.1 hs) (not_lt.2 (Fin.le_last _))

/-- The last principal minor of one less the coloured Burau matrix. -/
def burauMinor (w : BraidWord (m + 1)) (T : Fin (m + 1) → Rˣ) : R :=
  ((1 - burauMatrix w T).submatrix Fin.castSucc Fin.castSucc).det

/-- The minor is the last entry of the adjugate. -/
theorem burauMinor_eq_adjugate (w : BraidWord (m + 1)) (T : Fin (m + 1) → Rˣ) :
    burauMinor w T = (1 - burauMatrix w T).adjugate (Fin.last m) (Fin.last m) := by
  rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, burauMinor]
  simp [← two_mul]

/-- When the colours come back, the adjugate of one less the matrix is the minor times the product
of the two kept vectors. -/
theorem adjugate_one_sub_burauMatrix {w : BraidWord (m + 1)} {T : Fin (m + 1) → Rˣ}
    (hT : labelThrough w T = T) (p q : Fin (m + 1)) :
    (1 - burauMatrix w T).adjugate p q * (1 - (T (Fin.last m) : R)) =
      burauMinor w T * ((1 - (T p : R)) * (tailProduct T q : R)) := by
  rw [burauMinor_eq_adjugate]
  refine adjugate_eq_of_kernels _ (u := fun p => 1 - (T p : R))
    (v := fun q => (tailProduct T q : R)) ?_ ?_ (by simp [tailProduct_last]) p q
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, burauMatrix_mulVec_oneSub, hT, sub_self]
  · have h := tailProduct_vecMul_burauMatrix w T
    rw [hT] at h
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, h, sub_self]

/-- Under a rotation of the word the minor, divided by the last colour less one, is kept. -/
theorem burauMinor_rotate [IsDomain R] (u v : BraidWord (m + 1)) {T : Fin (m + 1) → Rˣ}
    (hT : labelThrough (u ++ v : BraidWord (m + 1)) T = T) (hne : (T (Fin.last m) : R) ≠ 1) :
    burauMinor (v ++ u : BraidWord (m + 1)) (labelThrough u T) * (1 - (T (Fin.last m) : R)) =
      burauMinor (u ++ v : BraidWord (m + 1)) T *
        (1 - ((labelThrough u T (Fin.last m) : Rˣ) : R)) := by
  set S := labelThrough u T with hS
  have hv : labelThrough v S = T := by rw [hS, ← labelThrough_append]; exact hT
  have hS' : labelThrough (v ++ u : BraidWord (m + 1)) S = S := by rw [labelThrough_append, hv]
  set A := burauMatrix u T with hA
  set B := burauMatrix v S with hB
  set X := 1 - burauMatrix (v ++ u : BraidWord (m + 1)) S with hX
  set Y := 1 - burauMatrix (u ++ v : BraidWord (m + 1)) T with hY
  have hXA : X = 1 - A * B := by rw [hX, burauMatrix_append, hv]
  have hYA : Y = 1 - B * A := by rw [hY, burauMatrix_append]
  have hint : A.adjugate * X.adjugate = Y.adjugate * A.adjugate := by
    rw [← adjugate_mul_distrib, ← adjugate_mul_distrib, hXA, hYA, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  set l := Fin.last m
  have h := congrFun (congrFun hint l) l
  simp only [Matrix.mul_apply] at h
  have h1 : (∑ j, A.adjugate l j * X.adjugate j l) * (1 - (S l : R)) =
      burauMinor (v ++ u : BraidWord (m + 1)) S * (A.det * (1 - (T l : R))) := by
    have hk : A.adjugate *ᵥ (fun p => 1 - (S p : R)) = A.det • fun p => 1 - (T p : R) := by
      rw [← burauMatrix_mulVec_oneSub u T, ← hA, Matrix.mulVec_mulVec, adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have hk' := congrFun hk l
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk'
    rw [← hk', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, hX, adjugate_one_sub_burauMatrix hS', tailProduct_last]
    simp [mul_left_comm]
  have h2 : (∑ j, Y.adjugate l j * A.adjugate j l) * (1 - (T l : R)) =
      burauMinor (u ++ v : BraidWord (m + 1)) T * ((1 - (T l : R)) * A.det) := by
    have hk : (fun p => (tailProduct T p : R)) ᵥ* A.adjugate =
        A.det • fun p => (tailProduct S p : R) := by
      rw [← tailProduct_vecMul_burauMatrix u T, ← hA, Matrix.vecMul_vecMul, mul_adjugate,
        Matrix.vecMul_smul, Matrix.vecMul_one]
    have hk' : ∑ j, (tailProduct T j : R) * A.adjugate j l = A.det := by
      have := congrFun hk l
      simpa [Matrix.vecMul, dotProduct, l, tailProduct_last] using this
    rw [← hk', Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_right_comm, hY, adjugate_one_sub_burauMatrix hT]
    ring
  rw [h] at h1
  have key : A.det * (1 - (T l : R)) *
      (burauMinor (v ++ u : BraidWord (m + 1)) S * (1 - (T l : R)) -
        burauMinor (u ++ v : BraidWord (m + 1)) T * (1 - (S l : R))) = 0 := by
    linear_combination -(1 - (T l : R)) * h1 + (1 - (S l : R)) * h2
  refine sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left (mul_ne_zero ?_ ?_))
  · exact (isUnit_det_burauMatrix u T).ne_zero
  · exact sub_ne_zero.2 (Ne.symm hne)

end Canon.BraidWord
