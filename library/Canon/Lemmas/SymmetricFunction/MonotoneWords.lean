/-
The complete functions as sums over increasing words.
-/
import Canon.Lemmas.SymmetricFunction.CompleteFunctions

/-!
# The complete functions as sums over increasing words

* `JacobiTrudi.completeHom_eq_sum_monotone`: the complete function of degree `k` of `x` is the
  sum of the products `x (f 1) ⋯ x (f k)` over the weakly increasing words `f` of length `k`.
-/

open Finset

namespace JacobiTrudi

variable {C : Type*} [CommRing C]

/-- A complete function of positive degree of no elements is zero. -/
theorem completeHom_fin_zero_succ (x : Fin 0 → C) (k : ℕ) : completeHom x (k + 1) = 0 := by
  simp [completeHom, PowerSeries.coeff_one]

open Classical in
/-- **The complete function is the sum over the weakly increasing words.** -/
theorem completeHom_eq_sum_monotone :
    ∀ {N : ℕ} (x : Fin N → C) (k : ℕ),
      completeHom x k = ∑ f : Fin k → Fin N with Monotone f, ∏ i, x (f i)
  | _, x, 0 => by
    rw [completeHom_zero, Finset.sum_eq_single (fun i => i.elim0)
      (fun f _ hf => absurd (funext fun i => i.elim0) hf)
      (fun h => absurd (mem_filter.2 ⟨mem_univ _, fun i => i.elim0⟩) h), Fin.prod_univ_zero]
  | 0, x, k + 1 => by
    rw [completeHom_fin_zero_succ, Finset.sum_eq_zero fun f _ => (f 0).elim0]
  | N + 1, x, k + 1 => by
    rw [completeHom_succ_eq_add, completeHom_eq_sum_monotone (fun a => x a.castSucc) (k + 1),
      completeHom_eq_sum_monotone x k, Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not (s := univ.filter fun f : Fin (k + 1) → Fin (N + 1) =>
        Monotone f) (fun f => f (Fin.last k) ≠ Fin.last N)]
    congr 1
    · refine Finset.sum_bij (fun f _ => fun i => (f i).castSucc) (fun f hf => ?_)
        (fun f _ g _ h => funext fun i => Fin.castSucc_injective _ (congrFun h i))
        (fun g hg => ?_) fun f _ => rfl
      · simp only [mem_filter, mem_univ, true_and] at hf ⊢
        exact ⟨fun i j hij => Fin.castSucc_le_castSucc_iff.2 (hf hij),
          (f (Fin.last k)).castSucc_lt_last.ne⟩
      · simp only [mem_filter, mem_univ, true_and] at hg
        have hlt : ∀ i, g i ≠ Fin.last N := fun i e =>
          hg.2 (le_antisymm (Fin.le_last _) (e ▸ hg.1 (Fin.le_last i)))
        refine ⟨fun i => (g i).castPred (hlt i), mem_filter.2 ⟨mem_univ _, fun i j hij => ?_⟩,
          funext fun i => Fin.castSucc_castPred _ _⟩
        simpa using hg.1 hij
    · refine Finset.sum_bij (fun f _ => (Fin.snoc f (Fin.last N) : Fin (k + 1) → Fin (N + 1)))
        (fun f hf => ?_) (fun f _ g _ h => (Fin.snoc_inj.1 h).1) (fun g hg => ?_) fun f _ => ?_
      · simp only [mem_filter, mem_univ, true_and, ne_eq, not_not] at hf ⊢
        refine ⟨fun i j hij => ?_, Fin.snoc_last _ _⟩
        induction j using Fin.lastCases with
        | last => rw [Fin.snoc_last]; exact Fin.le_last _
        | cast j =>
          induction i using Fin.lastCases with
          | last =>
            exfalso
            have hlt := j.isLt
            simp only [Fin.le_def, Fin.val_last, Fin.val_castSucc] at hij
            omega
          | cast i =>
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hf (Fin.castSucc_le_castSucc_iff.1 hij)
      · simp only [mem_filter, mem_univ, true_and, ne_eq, not_not] at hg
        exact ⟨Fin.init g, mem_filter.2 ⟨mem_univ _, fun i j hij =>
          hg.1 (Fin.castSucc_le_castSucc_iff.2 hij)⟩, by
            rw [← hg.2]
            exact Fin.snoc_init_self g⟩
      · rw [Fin.prod_univ_castSucc, Fin.snoc_last, mul_comm (x (Fin.last N))]
        simp only [Fin.snoc_castSucc]

end JacobiTrudi
