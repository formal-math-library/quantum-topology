/-
Special cases of closing strands: all strands with diagonal weights, and the first strand instead of
the last one.
-/
import Canon.Published3.YangBaxter.CloseStrands

/-!
# Closing all strands, and closing the first strand

* `Published3.YangBaxter.closeStrands_diagonal`: when all strands are closed with diagonal matrices,
  the sum of the diagonal entries of the operator, each multiplied by the weights of its labels.
* `Published3.YangBaxter.closeStrands_rev`: the first strand is closed by closing the last one after
  the order of the strands has been reversed.
-/

namespace Published3.YangBaxter

variable {R I : Type*} [CommSemiring R] [Fintype I] {n k : ℕ}

/-- Closing all strands of an operator `f` with diagonal matrices: the sum of the diagonal entries
of `f`, each multiplied by the weights `w t` of its labels. -/
theorem closeStrands_diagonal [DecidableEq I] (w : Fin k → I → R)
    (f : Matrix (Fin k → I) (Fin k → I) R) (a b : Fin 0 → I) :
    closeStrands (fun t => Matrix.diagonal (w t))
        (Matrix.of fun p q => f (fun t => p (Fin.natAdd 0 t)) fun t => q (Fin.natAdd 0 t)) a b =
      ∑ x, f x x * ∏ t, w t (x t) := by
  simp only [closeStrands, Matrix.of_apply, Fin.append_right]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hy
    have h0 : ∏ t, Matrix.diagonal (w t) (y t) (x t) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.diagonal_apply_ne (w t) ht)
    rw [h0, mul_zero]
  · simp

/-- Closing the first strand of an operator `f`, with the matrix `μ`: the last strand is closed
after the order of the strands has been reversed. -/
theorem closeStrands_rev (μ : Matrix I I R) (f : Matrix (Fin (n + 1) → I) (Fin (n + 1) → I) R)
    (a b : Fin n → I) :
    closeStrands (fun _ : Fin 1 => μ) (Matrix.of fun p q => f (p ∘ Fin.rev) (q ∘ Fin.rev))
        (a ∘ Fin.rev) (b ∘ Fin.rev) =
      ∑ x, ∑ y, f (Fin.cons x a) (Fin.cons y b) * μ y x := by
  have h : ∀ (c : Fin n → I) (x : Fin 1 → I),
      Fin.append (c ∘ Fin.rev) x ∘ Fin.rev = (Fin.cons (x 0) c : Fin (n + 1) → I) := by
    intro c x
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [Fin.append_right_eq_snoc]
    · simp [Fin.append_right_eq_snoc, Fin.rev_succ]
  simp only [closeStrands, Matrix.of_apply, h, Finset.univ_unique, Finset.prod_singleton]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) I) _ _ fun x =>
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) I) _ _ fun y => rfl

end Published3.YangBaxter
