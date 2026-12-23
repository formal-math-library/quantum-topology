/-
The monodromy matrix of a vertex model, site by site.
-/
import Canon.Published3.YangBaxter.MonodromyMatrix
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The monodromy matrix of a vertex model, site by site

* `Published3.monodromyMatrix_zero`, `Published3.monodromyMatrix_succ`: the monodromy matrix by
  recursion on the number of sites.
* `Published3.sum_mul_monodromyMatrix`: a matrix on the auxiliary space that intertwines the
  L-operators of two models intertwines their monodromy matrices.
* `Published3.monodromyMatrix_stack`: two auxiliary lines, one after the other, as one.
-/

open Finset

namespace Published3

variable {α α' β R : Type*} [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
  [CommSemiring R] {k : ℕ}

/-- Without sites the auxiliary line keeps its state. -/
theorem monodromyMatrix_zero (w : Fin 0 → Matrix (α × β) (α × β) R) (a a' : α)
    (x x' : Fin 0 → β) : monodromyMatrix w (a', x') (a, x) = if a' = a then 1 else 0 := by
  simp only [monodromyMatrix, Matrix.of_apply, univ_eq_empty, prod_empty, sum_const, nsmul_one]
  have h : (univ.filter fun c : Fin (0 + 1) → α => c 0 = a ∧ c (Fin.last 0) = a') =
      if a' = a then {fun _ => a} else ∅ := by
    ext c
    split_ifs with h
    · subst h
      simp [funext_iff, Fin.forall_fin_one]
    · simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      rintro rfl rfl
      exact h rfl
  rw [h]
  split_ifs <;> simp

/-- The site `0` is crossed first. -/
theorem monodromyMatrix_succ (w : Fin (k + 1) → Matrix (α × β) (α × β) R) (a a' : α)
    (x x' : Fin (k + 1) → β) :
    monodromyMatrix w (a', x') (a, x) =
      ∑ b, monodromyMatrix (Fin.tail w) (a', Fin.tail x') (b, Fin.tail x) *
        w 0 (b, x' 0) (a, x 0) := by
  simp only [monodromyMatrix, Matrix.of_apply, sum_filter, sum_mul]
  rw [sum_comm, ← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_eq_single a, sum_eq_single (c 0)]
  · simp only [Fin.consEquiv_apply, Fin.cons_zero, true_and, ← Fin.succ_last, Fin.cons_succ,
      Fin.prod_univ_succ, Fin.castSucc_zero, ← Fin.succ_castSucc]
    split_ifs
    · rw [mul_comm]
      rfl
    · rw [zero_mul]
  · intro b _ hb
    rw [if_neg fun h => hb h.1.symm, zero_mul]
  · simp
  · intro b _ hb
    rw [if_neg]
    rintro ⟨h, -⟩
    exact hb h
  · simp

/-- The sum of a triple product over both inner indices, taken in either order. -/
private theorem sum_mul_sum_mul {γ δ : Type*} [Fintype γ] [Fintype δ] (f : γ → R) (g : γ → δ → R)
    (h : δ → R) : ∑ c, f c * ∑ d, g c d * h d = ∑ d, (∑ c, f c * g c d) * h d := by
  simp only [mul_sum, sum_mul, mul_assoc]
  exact sum_comm

/-- A matrix on the auxiliary space that intertwines the L-operators of two models intertwines
their monodromy matrices. -/
theorem sum_mul_monodromyMatrix (S : Matrix α' α R) :
    ∀ {k : ℕ} (w : Fin k → Matrix (α × β) (α × β) R) (w' : Fin k → Matrix (α' × β) (α' × β) R),
      (∀ i a b y y', ∑ c, S b c * w i (c, y') (a, y) = ∑ c, w' i (b, y') (c, y) * S c a) →
      ∀ a b x x', ∑ c, S b c * monodromyMatrix w (c, x') (a, x) =
        ∑ c, monodromyMatrix w' (b, x') (c, x) * S c a
  | 0, w, w', _, a, b, x, x' => by simp [monodromyMatrix_zero]
  | k + 1, w, w', h, a, b, x, x' => by
    have ih := sum_mul_monodromyMatrix S (Fin.tail w) (Fin.tail w') fun i => h i.succ
    simp only [monodromyMatrix_succ]
    refine (sum_mul_sum_mul _ (fun c d => _) fun d => _).trans ?_
    simp only [ih]
    refine (sum_mul_sum_mul _ (fun c d => S c d) fun d => _).symm.trans ?_
    simp only [h 0]
    exact sum_mul_sum_mul _ (fun c d => _) fun d => S d a

/-- The L-operator of two auxiliary lines that cross a site, the first one before the second. -/
def MonodromyMatrix.stack [Fintype β] (w : Matrix (α × β) (α × β) R)
    (w' : Matrix (α' × β) (α' × β) R) :
    Matrix ((α × α') × β) ((α × α') × β) R :=
  .of fun p p' => ∑ y, w' (p.1.2, p.2) (p'.1.2, y) * w (p.1.1, y) (p'.1.1, p'.2)

/-- Two auxiliary lines, one after the other, as one line. -/
theorem monodromyMatrix_stack [Fintype β] :
    ∀ {k : ℕ} (w : Fin k → Matrix (α × β) (α × β) R) (w' : Fin k → Matrix (α' × β) (α' × β) R)
      (a a' : α) (b b' : α') (x x' : Fin k → β),
      monodromyMatrix (fun i => MonodromyMatrix.stack (w i) (w' i)) ((a', b'), x') ((a, b), x) =
        ∑ y, monodromyMatrix w' (b', x') (b, y) * monodromyMatrix w (a', y) (a, x)
  | 0, w, w', a, a', b, b', x, x' => by
    simp [monodromyMatrix_zero, Prod.ext_iff, ite_and]
  | k + 1, w, w', a, a', b, b', x, x' => by
    rw [monodromyMatrix_succ, Fintype.sum_prod_type]
    have ih := monodromyMatrix_stack (Fin.tail w) (Fin.tail w')
    change ∑ c, ∑ d, monodromyMatrix (fun i => MonodromyMatrix.stack (Fin.tail w i) (Fin.tail w' i))
      ((a', b'), Fin.tail x') ((c, d), Fin.tail x) * _ = _
    simp only [ih, monodromyMatrix_succ]
    rw [← (Fin.consEquiv fun _ => β).sum_comp, Fintype.sum_prod_type_right]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, MonodromyMatrix.stack, Matrix.of_apply,
      sum_mul_sum]
    refine (sum_congr rfl fun c _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun y _ => ?_))
    refine (sum_congr rfl fun c _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun m _ => ?_))
    exact sum_comm.trans (sum_congr rfl fun d _ => sum_congr rfl fun c _ => mul_mul_mul_comm ..)

end Published3
