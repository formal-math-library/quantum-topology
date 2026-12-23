import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Function.Basic

/-!
# Alternating products and balanced tensors

In a product `a 0 * m 0 * a 1 * m 1 * ⋯ * a k * m k` in a monoid, an element that commutes with
`a (i + 1)` can be moved from the right of `m i` to the left of `m (i + 1)`. This is what makes
such a product, as a function of `m`, a balanced multilinear map over the algebra of the
elements that commute with every `a i`.

## Main statements

* `Subfactor.prod_ofFn_mul_update_eq`: the two updated products are equal.
-/

namespace Subfactor

/-- In an alternating product `a 0 * m 0 * a 1 * m 1 * ⋯ * a k * m k`, an element `n` that
commutes with `a (i + 1)` can be moved from the right of `m i` to the left of `m (i + 1)`. -/
theorem prod_ofFn_mul_update_eq {R : Type*} [Monoid R] {k : ℕ} (a m : Fin (k + 1) → R)
    (i : Fin k) (n : R) (hn : a i.succ * n = n * a i.succ) :
    (List.ofFn fun j => a j * Function.update m i.castSucc (m i.castSucc * n) j).prod =
      (List.ofFn fun j => a j * Function.update m i.succ (n * m i.succ) j).prod := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    have peel : ∀ g : Fin (k + 2) → R,
        (List.ofFn g).prod = g 0 * (List.ofFn fun j => g j.succ).prod := fun g => by
      rw [List.ofFn_succ, List.prod_cons]
    have peel' : ∀ g : Fin (k + 1) → R,
        (List.ofFn g).prod = g 0 * (List.ofFn fun j => g j.succ).prod := fun g => by
      rw [List.ofFn_succ, List.prod_cons]
    rw [peel, peel]
    induction i using Fin.cases with
    | zero =>
      rw [peel', peel']
      have e1 : ∀ j : Fin (k + 1), Function.update m (0 : Fin (k + 1)).castSucc
          (m (0 : Fin (k + 1)).castSucc * n) j.succ = m j.succ := fun j =>
        Function.update_of_ne (Fin.succ_ne_zero j) _ _
      have e2 : ∀ j : Fin k, Function.update m (0 : Fin (k + 1)).succ
          (n * m (0 : Fin (k + 1)).succ) j.succ.succ = m j.succ.succ := fun j =>
        Function.update_of_ne (fun hj => Fin.succ_ne_zero j (Fin.succ_injective _ hj)) _ _
      have e3 : Function.update m (0 : Fin (k + 1)).succ (n * m (0 : Fin (k + 1)).succ) 0 = m 0 :=
        Function.update_of_ne (Fin.succ_ne_zero _).symm _ _
      simp only [e1, e2, e3]
      rw [show (0 : Fin (k + 1)).castSucc = 0 from rfl, Function.update_self,
        Function.update_self]
      simp only [mul_assoc]
      rw [← mul_assoc n (a (0 : Fin (k + 1)).succ), ← hn]
      simp only [mul_assoc]
    | succ i' =>
      have hc : (i'.succ.castSucc : Fin (k + 2)) = i'.castSucc.succ := (Fin.succ_castSucc i').symm
      rw [hc]
      have e0 : Function.update m i'.castSucc.succ (m i'.castSucc.succ * n) 0 = m 0 :=
        Function.update_of_ne (Fin.succ_ne_zero i'.castSucc).symm _ _
      have e0' : Function.update m i'.succ.succ (n * m i'.succ.succ) 0 = m 0 :=
        Function.update_of_ne (Fin.succ_ne_zero i'.succ).symm _ _
      rw [e0, e0']
      congr 1
      have key := ih (fun j => a j.succ) (fun j => m j.succ) i' hn
      have l1 : ∀ j : Fin (k + 1),
          Function.update m i'.castSucc.succ (m i'.castSucc.succ * n) j.succ =
            Function.update (fun j : Fin (k + 1) => m j.succ) i'.castSucc
              (m i'.castSucc.succ * n) j := by
        intro j
        by_cases hj : j = i'.castSucc
        · subst hj
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hj, Function.update_of_ne]
          exact fun h => hj (Fin.succ_injective _ h)
      have l2 : ∀ j : Fin (k + 1), Function.update m i'.succ.succ (n * m i'.succ.succ) j.succ =
          Function.update (fun j : Fin (k + 1) => m j.succ) i'.succ (n * m i'.succ.succ) j := by
        intro j
        by_cases hj : j = i'.succ
        · subst hj
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hj, Function.update_of_ne]
          exact fun h => hj (Fin.succ_injective _ h)
      simp only [l1, l2]
      exact key

end Subfactor
