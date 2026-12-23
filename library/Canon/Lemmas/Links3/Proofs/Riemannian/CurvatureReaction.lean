import Canon.Lemmas.Riemannian.Surgery.Harnack.SpaceTime
import Canon.Published3.Riemannian.CurvatureReaction
import Mathlib.Data.Matrix.Block

/-!
# The quadratic terms of a curvature operator

The proof of Hamilton's Harnack inequality has bilinear expressions in two four-tensors `T` and `T'`
where the official definitions have the square and the Lie algebra square of one. Each version
determines the other, for all four-tensors and every matrix of contraction.

## Main results

* `Published3.Links.CurvatureReaction.reactionSq_eq_curvatureSquare`: the product of `T` and `T'` is
  a block of the official square of the operator on two copies of the indices that has `T` and `T'`
  off the diagonal.
* `Published3.Links.CurvatureReaction.curvatureSquare_eq_reactionSq`: the official square is such a
  product.
* `Published3.Links.CurvatureReaction.two_mul_reactionCross_eq_curvatureSharp`,
  `curvatureSharp_eq_reactionCross`: the same for the Lie algebra square.
* `Published3.Links.CurvatureReaction.reactionSq_self`, `reactionSq_add_reactionSq`: for tensors
  that are antisymmetric in their first two indices, the product of `T` with itself is its official
  square, and the symmetrised product comes from the squares of `T`, `T'` and `T + T'`.
-/

open Published3.Riemannian Finset

namespace Published3.Links.CurvatureReaction

variable {κ A : Type*} [CommRing A]

/-- The operator on two copies of the indices with the blocks `T` and `T'` off the diagonal: `T` has
its first two indices in the first copy and its last two in the second, `T'` the other way round.
The first two indices of `T'` are exchanged, with a minus sign, so that a curvature tensor `T'` is
taken as it is. -/
def offDiagonal (T T' : κ → κ → κ → κ → A) (I : Fin 4 → κ ⊕ κ) : A :=
  match I 0, I 1, I 2, I 3 with
  | .inl i, .inl j, .inr k, .inr l => T i j k l
  | .inr i, .inr j, .inl k, .inl l => -T' j i k l
  | _, _, _, _ => 0

/-- The four-tensor on two copies of the indices whose components with all indices in the first copy
are those of `T`, and whose components with the first and third index in the second copy are those
of `T'`. The first two indices are exchanged, for `T'` also the last two, so that curvature tensors
are taken as they are up to the sign of `T`. -/
def crossed (T T' : κ → κ → κ → κ → A) (I : Fin 4 → κ ⊕ κ) : A :=
  match I 0, I 1, I 2, I 3 with
  | .inl i, .inl j, .inl k, .inl l => T j i k l
  | .inr i, .inl j, .inr k, .inl l => T' j i l k
  | _, _, _, _ => 0

variable [Fintype κ]

/-- **The product of two four-tensors** in the proof is a block of the official square: the block in
the first copy of the indices of the square of the operator with `T` and `T'` off the diagonal. -/
theorem reactionSq_eq_curvatureSquare (H : Matrix κ κ A) (T T' : κ → κ → κ → κ → A)
    (b c p q : κ) :
    TensorCalc.reactionSq H T T' b c p q =
      curvatureSquare (Matrix.fromBlocks H 0 0 H) (offDiagonal T T')
        ![.inl b, .inl c, .inl p, .inl q] := by
  simp only [TensorCalc.reactionSq, curvatureSquare, offDiagonal, Matrix.cons_val,
    Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    mul_sum, mul_assoc, mul_neg, mul_zero, zero_mul, sum_neg_distrib, sum_const_zero, zero_add,
    neg_inj]
  exact sum_congr rfl fun _ _ => sum_comm

/-- **The official square** is the product in the proof of the four-tensor with itself, whose first
two indices are exchanged in the second factor, with a minus sign. -/
theorem curvatureSquare_eq_reactionSq (H : Matrix κ κ A) (T : (Fin 4 → κ) → A) (I : Fin 4 → κ) :
    curvatureSquare H T I = TensorCalc.reactionSq H (fun i j k l => T ![i, j, k, l])
      (fun i j k l => -T ![j, i, k, l]) (I 0) (I 1) (I 2) (I 3) := by
  simp only [TensorCalc.reactionSq, curvatureSquare, mul_sum, mul_neg, sum_neg_distrib, neg_neg,
    mul_assoc]
  exact sum_congr rfl fun _ _ => sum_comm

/-- **The crossed product of two four-tensors** in the proof is half a component of the official Lie
algebra square. -/
theorem two_mul_reactionCross_eq_curvatureSharp (H : Matrix κ κ A) (T T' : κ → κ → κ → κ → A)
    (b c p q : κ) :
    2 * TensorCalc.reactionCross H T T' b c p q =
      curvatureSharp (Matrix.fromBlocks H 0 0 H) (crossed T T')
        ![.inl b, .inr c, .inr q, .inl p] := by
  simp only [TensorCalc.reactionCross, curvatureSharp, crossed, Matrix.cons_val,
    Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
    mul_sum, mul_assoc, mul_zero, zero_mul, sub_zero, sum_const_zero, add_zero]
  exact sum_congr rfl fun _ _ => sum_comm

/-- **The official Lie algebra square** is twice the difference of two crossed products in the proof
of the four-tensor with itself, whose indices are exchanged in pairs. -/
theorem curvatureSharp_eq_reactionCross (H : Matrix κ κ A) (T : (Fin 4 → κ) → A) (I : Fin 4 → κ) :
    curvatureSharp H T I = 2 *
      (TensorCalc.reactionCross H (fun i j k l => T ![j, i, k, l]) (fun i j k l => T ![j, i, l, k])
          (I 0) (I 1) (I 3) (I 2) -
        TensorCalc.reactionCross H (fun i j k l => T ![j, i, k, l]) (fun i j k l => T ![j, i, l, k])
          (I 0) (I 1) (I 2) (I 3)) := by
  simp only [TensorCalc.reactionCross, curvatureSharp, mul_sub, sum_sub_distrib, mul_sum, mul_assoc]
  exact congrArg₂ (· - ·) (sum_congr rfl fun _ _ => sum_comm) (sum_congr rfl fun _ _ => sum_comm)

/-- For a four-tensor that is antisymmetric in its first two indices, such as a curvature tensor,
the product with itself is the official square. -/
theorem reactionSq_self (H : Matrix κ κ A) {T : κ → κ → κ → κ → A}
    (hT : ∀ i j k l, T j i k l = -T i j k l) (b c p q : κ) :
    TensorCalc.reactionSq H T T b c p q =
      curvatureSquare H (fun I => T (I 0) (I 1) (I 2) (I 3)) ![b, c, p, q] := by
  simp [curvatureSquare_eq_reactionSq, ← hT]

/-- For two such tensors the symmetrised product is the official square of their sum less those of
the two tensors. -/
theorem reactionSq_add_reactionSq (H : Matrix κ κ A) {T T' : κ → κ → κ → κ → A}
    (hT : ∀ i j k l, T j i k l = -T i j k l) (hT' : ∀ i j k l, T' j i k l = -T' i j k l)
    (b c p q : κ) :
    TensorCalc.reactionSq H T T' b c p q + TensorCalc.reactionSq H T' T b c p q =
      curvatureSquare H (fun I => T (I 0) (I 1) (I 2) (I 3) + T' (I 0) (I 1) (I 2) (I 3))
          ![b, c, p, q] -
        curvatureSquare H (fun I => T (I 0) (I 1) (I 2) (I 3)) ![b, c, p, q] -
        curvatureSquare H (fun I => T' (I 0) (I 1) (I 2) (I 3)) ![b, c, p, q] := by
  rw [← reactionSq_self H hT, ← reactionSq_self H hT',
    ← reactionSq_self H (T := fun i j k l => T i j k l + T' i j k l)
      fun i j k l => by rw [hT, hT', neg_add]]
  simp only [TensorCalc.reactionSq, add_mul, mul_add, sum_add_distrib]
  ring

end Published3.Links.CurvatureReaction
