/-
Products of lists that differ at two neighbouring places.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-!
# Changing two neighbouring factors of a product

The product over `List.ofFn` does not change when two neighbouring factors are replaced by two with
the same product.

* `List.prod_ofFn_eq_of_adjacent`.
-/

/-- Changing two neighbouring factors without changing their product does not change the product
of a list. -/
theorem List.prod_ofFn_eq_of_adjacent {M : Type*} [Monoid M] :
    ∀ {n : ℕ} (f f' : Fin (n + 1) → M) (k : Fin n),
      (∀ j, j ≠ k.castSucc → j ≠ k.succ → f' j = f j) →
      f' k.castSucc * f' k.succ = f k.castSucc * f k.succ →
      (List.ofFn f').prod = (List.ofFn f).prod := by
  intro n
  induction n with
  | zero => exact fun _ _ k => k.elim0
  | succ n ih =>
    intro f f' k hne hk
    induction k using Fin.cases with
    | zero =>
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ (f := f), List.ofFn_succ, List.prod_cons,
        List.prod_cons, List.prod_cons, List.prod_cons, ← mul_assoc, ← mul_assoc]
      rw [Fin.castSucc_zero] at hk
      rw [hk]
      congr 3
      funext j
      exact hne _ (by simp) (by simp [Fin.ext_iff])
    | succ k =>
      rw [List.ofFn_succ, List.ofFn_succ (f := f), List.prod_cons, List.prod_cons]
      rw [Fin.castSucc_succ] at hk hne
      rw [hne 0 (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm,
        ih (fun j => f j.succ) (fun j => f' j.succ) k
          (fun j h h' => hne _ (Fin.succ_inj.not.2 h) (Fin.succ_inj.not.2 h')) hk]
