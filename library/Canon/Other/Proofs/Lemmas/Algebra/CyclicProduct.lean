import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.Perm.List
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# The trace of a product of matrices as a sum over a cycle

Indices placed at the steps of a cycle, one matrix between each two successive ones, sum to the
trace of the product of the matrices along the cycle.
-/

namespace Canon

variable {R : Type*} [CommSemiring R] {d : Type*} [Fintype d] [DecidableEq d]

/-- An entry of a product of matrices is a sum over paths. -/
theorem prod_ofFn_apply_eq_sum {n : ℕ} (M : Fin n → Matrix d d R) (a b : d) :
    (List.ofFn M).prod a b = ∑ j : Fin n → d,
      if (Fin.cons a j : Fin (n + 1) → d) (Fin.last n) = b then
        ∏ i, M i ((Fin.cons a j : Fin (n + 1) → d) i.castSucc) (j i) else 0 := by
  induction n generalizing a with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply,
      ← (Fin.consEquiv fun _ => d).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.consEquiv_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Fin.succ_last, Fin.cons_succ, Fin.prod_univ_succ, mul_ite, mul_zero]
    simp

/-- The trace of a product of matrices is a sum over closed paths. -/
theorem trace_prod_ofFn_eq_sum {n : ℕ} (M : Fin (n + 1) → Matrix d d R) :
    (List.ofFn M).prod.trace =
      ∑ j : Fin (n + 1) → d, ∏ i, M i (j i) (j (i + 1)) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, prod_ofFn_apply_eq_sum]
  rw [Finset.sum_comm, ← (Equiv.arrowCongr (finRotate (n + 1)) (Equiv.refl d)).sum_comp
    (fun j : Fin (n + 1) → d => ∏ i, M i (j i) (j (i + 1)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_eq_single (j (Fin.last n))]
  · rw [← Fin.succ_last, Fin.cons_succ, if_pos rfl]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
      ← finRotate_apply, Equiv.symm_apply_apply]
    refine congrFun (congrArg (M i) ?_) (j i)
    refine Fin.cases ?_ (fun l => ?_) i
    · simp only [Fin.castSucc_zero, Fin.cons_zero]
      exact congrArg j ((finRotate (n + 1)).eq_symm_apply.2 finRotate_last)
    · rw [Fin.castSucc_succ, Fin.cons_succ]
      exact congrArg j ((finRotate (n + 1)).eq_symm_apply.2
        (by rw [finRotate_apply, Fin.coeSucc_eq_succ]))
  · intro a ha
    rw [← Fin.succ_last, Fin.cons_succ, if_neg (Ne.symm ha)]

/-- For matrices placed at the members of a non-empty list without repetitions which exhausts the
type, the sum over indices at the members is the trace of the product along the list. -/
theorem sum_prod_formPerm_eq_trace {P : Type*} [Fintype P] [DecidableEq P] (l : List P)
    (hnd : l.Nodup) (hmem : ∀ p, p ∈ l) (hne : l ≠ []) (M : P → Matrix d d R) :
    ∑ j : P → d, ∏ p, M p (j p) (j (l.formPerm p)) = (l.map M).prod.trace := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.2 hne).ne'
  let e : Fin (n + 1) ≃ P :=
    (finCongr hn.symm).trans (List.Nodup.getEquivOfForallMemList l hnd hmem)
  have he : ∀ i, l.formPerm (e i) = e (i + 1) := fun i => by
    show l.formPerm (l[i.1]'_) = l[(i + 1 : Fin (n + 1)).1]'_
    rw [List.formPerm_apply_getElem l hnd]
    congr 1
    simp [Fin.val_add, hn]
  have hl : l.map M = List.ofFn fun i => M (e i) := by
    refine List.ext_getElem (by simp [hn]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_ofFn]
    rfl
  rw [hl, trace_prod_ofFn_eq_sum, ← (Equiv.arrowCongr e (Equiv.refl d)).sum_comp
    (fun j : P → d => ∏ p, M p (j p) (j (l.formPerm p)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← e.prod_comp fun p => M p (Equiv.arrowCongr e (Equiv.refl d) j p)
    (Equiv.arrowCongr e (Equiv.refl d) j (l.formPerm p))]
  simp [he]

end Canon
