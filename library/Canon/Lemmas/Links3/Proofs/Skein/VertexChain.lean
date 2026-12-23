import Canon.Lemmas.Links3.YangBaxter.MonodromyMatrix
import Canon.Lemmas.SLnSkein.VertexChain

/-!
# A strand crossing a row of parallel strands is a monodromy matrix

The weights of a strand that crosses a row of parallel strands are the entries of the monodromy
matrix of the row, whose L-operators are the crossings.
-/

open Finset

namespace Published3.Links.VertexChain

section Reverse

variable {α β R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R] {k : ℕ}

/-- The auxiliary line followed backwards. -/
theorem monodromyMatrix_rev (w : Fin k → Matrix (α × β) (α × β) R) (a a' : α) (x x' : Fin k → β) :
    monodromyMatrix w (a', x') (a, x) = monodromyMatrix (fun i => (w i.rev).transpose)
      (a, x ∘ Fin.rev) (a', x' ∘ Fin.rev) := by
  simp only [monodromyMatrix, Matrix.of_apply]
  refine sum_equiv (Fin.revPerm.arrowCongr (Equiv.refl α)) (fun c => ?_) fun c _ => ?_
  · simp [and_comm]
  · refine (Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_)
    simp [Fin.rev_castSucc, Fin.rev_succ]

end Reverse

variable {R : Type*} [CommRing R] {n : ℕ} (v : Rˣ)

/-- **A strand moving down through a row** has the weights of the monodromy matrix: it crosses the
strands of the row from the first to the last. -/
theorem chainDown_eq_monodromyMatrix (k : ℕ) (a d : Fin n) (f g : Fin k → Fin n) :
    SLnSkein.chainDown v k a f g d = monodromyMatrix
      (fun _ => .of fun after before => SLnSkein.rPos v before.1 before.2 after.2 after.1)
      (d, g) (a, f) := by
  induction k generalizing a with
  | zero =>
    rw [monodromyMatrix_zero, SLnSkein.chainDown]
    simp only [eq_comm]
  | succ k ih =>
    rw [monodromyMatrix_succ, SLnSkein.chainDown]
    exact sum_congr rfl fun c _ => (mul_comm _ _).trans (congrArg (· * _) (ih _ _ _))

/-- **A strand moving up through a row** has the weights of the monodromy matrix: it crosses the
strands of the row from the last to the first. -/
theorem chainUp_eq_monodromyMatrix (k : ℕ) (a d : Fin n) (f g : Fin k → Fin n) :
    SLnSkein.chainUp v k f a d g = monodromyMatrix
      (fun _ => .of fun after before => SLnSkein.rPos v before.2 before.1 after.1 after.2)
      (d, g ∘ Fin.rev) (a, f ∘ Fin.rev) := by
  rw [monodromyMatrix_rev]
  simp only [Function.comp_assoc, Fin.rev_involutive.comp_self, Function.comp_id]
  induction k generalizing d with
  | zero => rw [monodromyMatrix_zero, SLnSkein.chainUp]
  | succ k ih =>
    rw [monodromyMatrix_succ, SLnSkein.chainUp]
    exact sum_congr rfl fun c _ => congrArg (· * _) (ih _ _ _)

end Published3.Links.VertexChain
