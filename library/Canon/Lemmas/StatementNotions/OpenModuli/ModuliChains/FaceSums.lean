/-
Signed sums over the faces of a simplex.
-/
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.Fin.Parity
import Mathlib.Data.Fintype.BigOperators

/-!
# Signed sums over the faces of a simplex

## Main results

* `StatementNotions.OpenModuli.sum_faces_degenerate`: the signed sum over the faces of a degenerate
  simplex is zero.
* `StatementNotions.OpenModuli.sum_faces_faces`: the signed sum over the faces of all faces is zero.
-/

open Fin Finset

namespace StatementNotions.OpenModuli

variable {K M : Type*} [Ring K] [AddCommGroup M] [Module K M] {n : ℕ}

theorem sum_faces_faces (F : (Fin (n + 1) → Fin (n + 3)) → M) :
    ∑ i : Fin (n + 3), (-1 : K) ^ (i : ℕ) • ∑ j : Fin (n + 2), (-1 : K) ^ (j : ℕ) •
      F (i.succAbove ∘ j.succAbove) = 0 := by
  simp only [smul_sum, smul_smul, ← pow_add]
  rw [← Fintype.sum_prod_type']
  refine sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1)) (fun p _ => ?_)
    (fun p _ _ h => succAbove_ne p.1 p.2 (congrArg Prod.fst h)) (fun _ _ => mem_univ _) fun p _ =>
      Prod.ext (succAbove_succAbove_predAbove _ _) (predAbove_predAbove_succAbove _ _)
  rw [neg_one_pow_succAbove_add_predAbove, neg_smul, ← sub_eq_add_neg, sub_eq_zero]
  exact congrArg _ (congrArg F (funext fun k =>
    (succAbove_succAbove_succAbove_predAbove _ _ k).symm))

theorem sum_faces_degenerate (F : (Fin (n + 1) → Fin (n + 1)) → M)
    (hF : ∀ θ, ∀ k : Fin n, θ k.castSucc = θ k.succ → F θ = 0) (j : Fin (n + 1)) :
    ∑ i : Fin (n + 2), (-1 : K) ^ (i : ℕ) • F (j.predAbove ∘ i.succAbove) = 0 := by
  have h : ∀ i : Fin (n + 2), i ≠ j.castSucc ∧ i ≠ j.succ → F (j.predAbove ∘ i.succAbove) = 0 := by
    intro i hi
    have hi' : (i : ℕ) ≠ j ∧ (i : ℕ) ≠ j + 1 :=
      ⟨fun h => hi.1 (Fin.ext h), fun h => hi.2 (Fin.ext h)⟩
    refine hF _ ⟨if (i : ℕ) < j then j - 1 else j, by split_ifs <;> omega⟩ (Fin.ext ?_)
    simp only [Function.comp_apply, succAbove, predAbove, lt_def, val_castSucc, val_succ,
      apply_dite Fin.val, val_pred, coe_castPred, apply_ite Fin.val, dite_eq_ite]
    split_ifs <;> omega
  rw [sum_eq_add j.castSucc j.succ castSucc_lt_succ.ne (fun i _ hi => by rw [h i hi, smul_zero])
    (by simp) (by simp)]
  have h1 : j.predAbove ∘ j.castSucc.succAbove = id := funext fun k => predAbove_succAbove j k
  have h2 : j.predAbove ∘ j.succ.succAbove = id := funext fun k => Fin.ext <| by
    simp only [Function.comp_apply, id_eq, succAbove, predAbove, lt_def, val_castSucc, val_succ,
      apply_dite Fin.val, val_pred, coe_castPred, apply_ite Fin.val, dite_eq_ite]
    split_ifs <;> omega
  rw [h1, h2, val_castSucc, val_succ, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

end StatementNotions.OpenModuli
