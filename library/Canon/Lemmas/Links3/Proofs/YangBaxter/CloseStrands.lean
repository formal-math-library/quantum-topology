import Canon.Other.Proofs.Lemmas.KnotPolynomial.ClosureTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.CupCapAlgebra
import Canon.Published3.YangBaxter.CloseStrands

/-!
# Weighted traces that close strands

The weighted traces in the proofs about the Kauffman bracket are cases of the official operation
`Published3.YangBaxter.closeStrands`, which closes the last strands of an operator with given
endomorphisms. In both cases these endomorphisms are diagonal in the two letters.

## Main results

* `Published3.Links.closeStrands_axisTrace`: the weighted trace closes all strands.
* `Published3.Links.closeStrands_firstTrace`: the weighted trace over the first position closes the
  first strand, which is moved to the last place before.
-/

open Matrix

namespace Published3.Links

open YangBaxter

variable {R : Type*} [CommRing R] (A : Rˣ) {n : ℕ}

/-- Closing strands with diagonal endomorphisms takes a weighted sum over the labels of the closed
strands. -/
theorem closeStrands_diagonal {S I : Type*} [CommSemiring S] [Fintype I] [DecidableEq I] {k : ℕ}
    (w : I → S) (f : Matrix (Fin (n + k) → I) (Fin (n + k) → I) S) (a b : Fin n → I) :
    closeStrands (fun _ => diagonal w) f a b =
      ∑ x : Fin k → I, (∏ t, w (x t)) * f (Fin.append a x) (Fin.append b x) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x (fun y _ hy => ?_) fun h => absurd (Finset.mem_univ _) h]
  · simp [mul_comm]
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 hy
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ t) (diagonal_apply_ne w ht))

/-- **The trace round the axis** of a matrix `M` on `n` strands is the only entry of the operator on
no strands that is left when all `n` strands of `M` are closed with the diagonal endomorphism of
the turning weights. -/
theorem closeStrands_axisTrace (M : Matrix (Fin n → Bool) (Fin n → Bool) R)
    (a b : Fin 0 → Bool) :
    closeStrands (fun _ : Fin n => diagonal fun u =>
        (Canon.QHolonomicity.Loops.turnWeight A u : R))
      (M.submatrix (fun s i => s (Fin.natAdd 0 i)) fun s i => s (Fin.natAdd 0 i)) a b =
      Canon.ClosureTrace.axisTrace A M := by
  rw [closeStrands_diagonal, Canon.ClosureTrace.axisTrace]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [submatrix_apply, Fin.append_right]

/-- **The trace over the first position** closes the first strand with the diagonal endomorphism of
the trace weights: the matrix `M` on `n + 1` strands is written with its first strand in the last
place, and then its last strand is closed. -/
theorem closeStrands_firstTrace (M : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) R) :
    closeStrands (fun _ : Fin 1 => diagonal (Canon.LoopOperator.traceWeight A))
      (M.submatrix (fun s => Fin.cons (s (Fin.last n)) (Fin.init s))
        fun s => Fin.cons (s (Fin.last n)) (Fin.init s)) =
      Canon.LoopOperator.firstTrace A M := by
  ext s t
  rw [closeStrands_diagonal, Canon.LoopOperator.firstTrace_apply,
    ← (Equiv.funUnique (Fin 1) Bool).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h (s : Fin n → Bool) : Fin.append s x = Fin.snoc s (x 0) := Fin.append_right_eq_snoc s x
  simp [h]

end Published3.Links
