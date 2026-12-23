/-
Aiston's closed curves in the closed positive and negative winding braids.
-/
import Canon.Homfly.SolidTorusSkein
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Juxtapose
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Switch

/-!
# The crossing series of Aiston's curves

Write `F (k, i)` for the closed braid of `k` turns with `i` positive and then negative crossings
and `A_k = F (k, k - 1)`, `N_k = F (k, 0)`.  The skein relation at the crossing `i` separates the
first `i + 1` strands from the others, so `F (k, i + 1) - F (k, i) = z A_(i+1) N_(k-i-1)`.

## Main results

* `SkeinStructure.closure_crossingWord_pred`: `F (k, k - 1) = A_k`.
* `SkeinStructure.closure_crossingWord_succ_sub`: one step.
* `SkeinStructure.closure_crossingWord_eq_sub_sum`: every curve by the `A` and the `N`.
* `SkeinStructure.closure_crossingWord_zero`, `SkeinStructure.sum_closure_crossingWord`: the
  recursion of the `N_k` and the sum over `i`.
-/

noncomputable section

namespace SkeinStructure

open Homfly Homfly.FramedAnnulus Braid

variable {K : Type*} [Field K] (v s : Kˣ)

/-- The curve with all crossings positive is the closed winding braid. -/
theorem closure_crossingWord_pred (k : ℕ) :
    closure _ _ _ (crossingWord k (k - 1)) = windingClosure v s (k : ℤ) := by
  simp only [windingClosure, Int.natCast_nonneg, if_true, Int.natAbs_natCast, crossingWord,
    Fin.is_lt, decide_true]

/-- The skein relation at the crossing `i` of the curve of `i + 1 + n` turns. -/
theorem closure_crossingWord_succ_sub (i : ℕ) {n : ℕ} (hn : 0 < n) :
    closure _ _ _ (crossingWord (i + 1 + n) (i + 1)) -
        closure _ _ _ (crossingWord (i + 1 + n) i) =
      ((s : K) - ↑s⁻¹) • (windingClosure v s ((i + 1 : ℕ) : ℤ) *
        closure _ _ _ (crossingWord n 0)) := by
  have hsplit : ∀ b : Bool, crossingWord (i + 1 + n) (bif b then i + 1 else i) =
      (crossingWord (i + 1) i).map (shiftLetter 0 (show 0 + (i + 1) ≤ i + 1 + n by omega)) ++
        ((⟨i, by omega⟩ : Fin (i + 1 + n - 1)), b) ::
          (crossingWord n 0).map (shiftLetter (i + 1) (le_refl (i + 1 + n))) := by
    intro b
    refine List.ext_getElem (by simp [crossingWord]; omega) fun l h₁ h₂ => ?_
    simp only [crossingWord, List.getElem_ofFn, List.getElem_append, List.getElem_cons,
      List.getElem_map, List.length_map, List.length_ofFn, shiftLetter]
    split_ifs with h h' <;> cases b <;>
      simp only [Prod.mk.injEq, Fin.ext_iff, cond_true, cond_false, decide_eq_decide,
        decide_eq_true_eq, decide_eq_false_iff_not, and_true] <;>
      omega
  rw [show crossingWord (i + 1 + n) (i + 1) = _ from hsplit true,
    show crossingWord (i + 1 + n) i = _ from hsplit false, AnnulusClosure.closure_switch,
    AnnulusClosure.closure_juxtapose]
  exact congrArg (fun x => _ • (x * _)) (closure_crossingWord_pred v s (i + 1))

/-- Aiston's curve is the closed winding braid less the products `A_j N_(k-j)`, `i < j < k`. -/
theorem closure_crossingWord_eq_sub_sum {k i : ℕ} (hi : i < k) :
    closure _ _ _ (crossingWord k i) = windingClosure v s (k : ℤ) -
      ((s : K) - ↑s⁻¹) • ∑ j ∈ Finset.Ico (i + 1) k,
        windingClosure v s (j : ℤ) * closure _ _ _ (crossingWord (k - j) 0) := by
  induction hd : k - i generalizing i with
  | zero => omega
  | succ d ih =>
    obtain rfl | hlt : i + 1 = k ∨ i + 1 < k := by omega
    · rw [Finset.Ico_self, Finset.sum_empty, smul_zero, sub_zero, ← closure_crossingWord_pred]
      rfl
    · obtain ⟨n, rfl⟩ : ∃ n, k = i + 1 + n := ⟨k - (i + 1), by omega⟩
      have h := closure_crossingWord_succ_sub v s i (show 0 < n by omega)
      rw [← Finset.insert_Ico_add_one_left_eq_Ico hlt, Finset.sum_insert (by simp), smul_add,
        add_comm (_ • _ : AnnulusAlgebra v s), ← sub_sub, ← ih hlt (by omega),
        Nat.add_sub_cancel_left, ← h, sub_sub_cancel]

/-- The recursion of the curves with negative crossings. -/
theorem closure_crossingWord_zero {k : ℕ} (hk : 0 < k) :
    closure _ _ _ (crossingWord k 0) = windingClosure v s (k : ℤ) -
      ((s : K) - ↑s⁻¹) • ∑ j ∈ Finset.Ico 1 k,
        windingClosure v s (j : ℤ) * closure _ _ _ (crossingWord (k - j) 0) :=
  closure_crossingWord_eq_sub_sum v s hk

/-- The sum of Aiston's curves of `k` turns. -/
theorem sum_closure_crossingWord (k : ℕ) :
    ∑ i ∈ Finset.range k, closure _ _ _ (crossingWord k i) =
      k • windingClosure v s (k : ℤ) - ((s : K) - ↑s⁻¹) • ∑ j ∈ Finset.Ico 1 k,
        (j : K) • (windingClosure v s (j : ℤ) * closure _ _ _ (crossingWord (k - j) 0)) := by
  rw [Finset.sum_congr rfl fun i hi =>
      closure_crossingWord_eq_sub_sum v s (Finset.mem_range.1 hi),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Finset.smul_sum,
    Finset.sum_comm' (s' := fun j => Finset.range j) (t' := Finset.Ico 1 k)
      (fun i j => by simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  simp only [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]

end SkeinStructure

end
