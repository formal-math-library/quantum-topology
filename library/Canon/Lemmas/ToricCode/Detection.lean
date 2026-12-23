import Canon.Lemmas.ToricCode.MinWeight
import Mathlib.Order.Interval.Finset.Fin

/-!
# Changes of the recorded syndrome

Consecutive records of a history differ by the boundary of the history chain: the new qubit
errors and the wrong measurements at the two rounds.
-/

open Finset

namespace EdgeTrail

variable {V ι : Type*} {T : ℕ}

/-- The changes between consecutive records, the last one against the final record. -/
def detect (r : Fin T → V → ZMod 2) (rf : V → ZMod 2) (x : V × Fin (T + 1)) : ZMod 2 :=
  Fin.snoc (α := fun _ => ZMod 2) (fun k => r k x.1) (rf x.1) x.2 +
    Fin.cons (α := fun _ => ZMod 2) 0 (fun k => r k x.1) x.2

/-- The history chain of the qubit errors `c` and the wrong measurements `m`. -/
def historyChain (c : Fin T → ι → ZMod 2) (m : Fin T → V → ZMod 2) :
    ι × Fin T ⊕ V × Fin T → ZMod 2 :=
  Sum.elim (fun y => c y.2 y.1) fun y => m y.2 y.1

variable [DecidableEq V] [Fintype V] [Fintype ι] {s t : ι → V}

omit [DecidableEq V] [Fintype V] [Fintype ι] in
/-- The projection of a history chain is the sum of the qubit errors. -/
theorem proj_historyChain (c : Fin T → ι → ZMod 2) (m : Fin T → V → ZMod 2) :
    proj (historyChain c m) = ∑ k, c k := by
  funext e
  simp [proj, historyChain, Finset.sum_apply]

omit [Fintype V] in
/-- The boundary of a sum of chains. -/
theorem boundary_sum {α : Type*} (A : Finset α) (c : α → ι → ZMod 2) (v : V) :
    boundary s t (∑ a ∈ A, c a) v = ∑ a ∈ A, boundary s t (c a) v := by
  simp only [boundary, Finset.sum_apply, sum_mul]
  exact sum_comm

/-- The boundary of a history chain in each layer. -/
theorem boundary_historyChain (c : Fin T → ι → ZMod 2) (m : Fin T → V → ZMod 2) (v : V)
    (u : Fin (T + 1)) :
    boundary (histSrc s) (histTgt t) (historyChain c m) (v, u) =
      Fin.snoc (α := fun _ => ZMod 2) (fun k => boundary s t (c k) v + m k v) 0 u +
        Fin.cons (α := fun _ => ZMod 2) 0 (fun k => m k v) u := by
  have hl : ∀ u : Fin (T + 1), ∑ y : ι × Fin T, c y.2 y.1 *
      ((if (s y.1, y.2.castSucc) = (v, u) then 1 else 0) +
        if (t y.1, y.2.castSucc) = (v, u) then 1 else 0) =
      ∑ k, if k.castSucc = u then boundary s t (c k) v else 0 := fun u => by
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun k _ => ?_
    split_ifs with h <;> simp [boundary, Prod.ext_iff, h]
  have hr : ∀ u : Fin (T + 1), ∑ y : V × Fin T, m y.2 y.1 *
      ((if (y.1, y.2.castSucc) = (v, u) then 1 else 0) +
        if (y.1, y.2.succ) = (v, u) then 1 else 0) =
      (∑ k, if k.castSucc = u then m k v else 0) + ∑ k, if k.succ = u then m k v else 0 :=
    fun u => by
    rw [Fintype.sum_prod_type_right, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp [mul_add, sum_add_distrib, Prod.ext_iff, ite_and]
  rw [boundary, Fintype.sum_sum_type]
  refine (congrArg₂ (· + ·) (hl u) (hr u)).trans ?_
  rw [← add_assoc, ← sum_add_distrib]
  congr 1
  · induction u using Fin.lastCases with
    | last => simp [Fin.castSucc_ne_last]
    | cast k => simp [Fin.castSucc_inj, sum_add_distrib]
  · induction u using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ k => simp [Fin.succ_inj]

/-- The changes of the records are the boundary of the history chain. -/
theorem detect_eq_boundary (c : Fin T → ι → ZMod 2) (m : Fin T → V → ZMod 2) :
    detect (fun k v => boundary s t (∑ j ∈ Iic k, c j) v + m k v)
        (fun v => boundary s t (∑ j, c j) v) =
      boundary (histSrc s) (histTgt t) (historyChain c m) := by
  funext ⟨v, u⟩
  rw [boundary_historyChain, detect]
  simp only [boundary_sum]
  set σ : Fin T → ZMod 2 := fun j => boundary s t (c j) v
  have h : ∀ a b x y z : ZMod 2, a = b + x → a + y + (b + z) = x + y + z := by decide
  induction u using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Fin.snoc_last]
    cases T with
    | zero => simp
    | succ n =>
      rw [← Fin.succ_last, Fin.cons_succ, Fin.cons_succ]
      have : (Iic (Fin.last n) : Finset (Fin (n + 1))) = univ := by ext; simp [Fin.le_last]
      rw [this, ← add_assoc, CharTwo.add_self_eq_zero]
  | cast k =>
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    cases T with
    | zero => exact k.elim0
    | succ n =>
      induction k using Fin.cases with
      | zero =>
        have : (Iic (0 : Fin (n + 1))) = {0} := by ext; simp
        rw [this, sum_singleton, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_zero]
      | succ j =>
        rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]
        refine h _ _ _ _ _ ?_
        have : Iic j.succ = insert j.succ (Iic j.castSucc) := by
          ext i
          simp [Fin.le_iff_val_le_val, Fin.ext_iff]
          omega
        rw [this, sum_insert (by simp [Fin.le_iff_val_le_val]), add_comm]

end EdgeTrail
