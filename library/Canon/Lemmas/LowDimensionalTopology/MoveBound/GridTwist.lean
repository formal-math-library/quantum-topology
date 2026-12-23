/-
The twist of a rim of a grid diagram is the writhe plus half the tilt.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.GridTilt
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Twist
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The twist of a rim from the picture

The rows passed at a column on the way from start to stop without going through the last level are
the segments crossing it, so each counts as the crossing does; going round through the last level
adds the tilt of the column.  Hence twice the twist is the double twist of the diagram, whatever
the rim.

## Main results

* `LowDimensionalTopology.GridTilt.two_mul_twist_eq`.
-/

open Finset Grid

namespace LowDimensionalTopology.GridTilt

open GridJoin

variable {n : ℕ} [NeZero n]

/-- A lifted level is read at its residue. -/
theorem rowOfLevel_mul_add (q : ℤ) (i : Fin n) : rowOfLevel (q * n + i.val) = i := by
  refine Fin.ext ?_
  have h : ((q * n + i.val) % (n : ℤ)) = i.val := by
    rw [add_comm, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 i.isLt)
  simp [rowOfLevel, h]

/-- A lifted level is its row and a number of turns. -/
theorem exists_mul_add_rowOfLevel (l : ℤ) : ∃ q : ℤ, l = q * n + (rowOfLevel l : Fin n).val := by
  refine ⟨l / n, ?_⟩
  have h := Int.emod_nonneg l (Int.natCast_ne_zero.2 (NeZero.ne n))
  simp only [rowOfLevel, Int.toNat_of_nonneg h]
  exact (Int.ediv_mul_add_emod l n).symm

/-- Less than one turn runs over the rows after the first and before the last, cyclically. -/
theorem sum_Ioo_rowOfLevel {lo hi : ℤ} (h : lo < hi) (h' : hi < lo + n) (f : Fin n → ℤ) :
    ∑ l ∈ Ioo lo hi, f (rowOfLevel l) =
      if (rowOfLevel lo : Fin n) < rowOfLevel hi then
        ∑ i with rowOfLevel lo < i ∧ i < rowOfLevel hi, f i
      else ∑ i with rowOfLevel lo < i ∨ i < rowOfLevel hi, f i := by
  obtain ⟨q, hq⟩ := exists_mul_add_rowOfLevel (n := n) lo
  obtain ⟨q', hq'⟩ := exists_mul_add_rowOfLevel (n := n) hi
  set A : Fin n := rowOfLevel lo
  set B : Fin n := rowOfLevel hi
  have hA := A.isLt
  have hB := B.isLt
  -- the lift of a row in the turn that starts after `lo`
  let up : Fin n → ℤ := fun i => (if A < i then q else q + 1) * n + i.val
  have hup : ∀ i, rowOfLevel (up i) = i := fun i => rowOfLevel_mul_add _ i
  have hinv : ∀ l ∈ Ioo lo hi, up (rowOfLevel l) = l := fun l hl => by
    obtain ⟨p, hp⟩ := exists_mul_add_rowOfLevel (n := n) l
    rw [mem_Ioo] at hl
    have hi' := (rowOfLevel l : Fin n).isLt
    simp only [up]
    have h₁ : (q - 1) * (n : ℤ) < p * n := by rw [sub_one_mul]; omega
    have h₂ : p * (n : ℤ) < (q + 2) * n := by rw [add_mul, two_mul]; omega
    have h₁' := lt_of_mul_lt_mul_right h₁ (Int.natCast_nonneg n)
    have h₂' := lt_of_mul_lt_mul_right h₂ (Int.natCast_nonneg n)
    obtain rfl | rfl : p = q ∨ p = q + 1 := by omega
    · rw [if_pos (Fin.lt_def.2 (by omega)), ← hp]
    · rw [if_neg (fun e => by have := Fin.lt_def.1 e; rw [add_one_mul] at hp; omega), ← hp]
  have h₁ : (q - 1) * (n : ℤ) < q' * n := by rw [sub_one_mul]; omega
  have h₂ : q' * (n : ℤ) < (q + 2) * n := by rw [add_mul, two_mul]; omega
  have h₁' := lt_of_mul_lt_mul_right h₁ (Int.natCast_nonneg n)
  have h₂' := lt_of_mul_lt_mul_right h₂ (Int.natCast_nonneg n)
  obtain rfl | rfl : q' = q ∨ q' = q + 1 := by omega
  all_goals
    split_ifs with hAB <;> rw [Fin.lt_def] at hAB <;>
      first
      | (exfalso; simp only [add_one_mul] at *; omega)
      | (refine sum_nbij' rowOfLevel up ?_ ?_ hinv (fun i _ => hup i) (fun l _ => rfl)
         · intro l hl
           have e := hinv l hl
           rw [mem_Ioo] at hl
           simp only [up] at e
           simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
           split_ifs at e with hi <;> simp only [add_one_mul, Fin.lt_def] at * <;> omega
         · intro i hi
           simp only [mem_filter, mem_univ, true_and, Fin.lt_def] at hi
           simp only [up, mem_Ioo]
           split_ifs with hAi <;> simp only [add_one_mul, Fin.lt_def] at * <;>
             constructor <;> omega)

omit [NeZero n] in
/-- The rows outside an interval pass as often as those inside and its ends, the other way. -/
private theorem sum_outside (G : Diagram n) (g a b : Fin n) (hab : b < a) :
    ∑ i with a < i ∨ i < b, rowCross G g i =
      -(∑ i with b < i ∧ i < a, rowCross G g i) - rowCross G g a - rowCross G g b := by
  have key : ∀ i, (if a < i ∨ i < b then rowCross G g i else 0) +
      (if b < i ∧ i < a then rowCross G g i else 0) +
      (if i = a then rowCross G g i else 0) + (if i = b then rowCross G g i else 0) =
        rowCross G g i := fun i => by
    simp only [Fin.lt_def, Fin.ext_iff] at hab ⊢
    split_ifs <;> omega
  have hsum := sum_congr (s₁ := (univ : Finset (Fin n))) rfl fun i _ => key i
  rw [sum_rowCross] at hsum
  simp only [sum_add_distrib] at hsum
  rw [Fintype.sum_ite_eq', Fintype.sum_ite_eq'] at hsum
  simp only [sum_filter]
  omega

omit [NeZero n] in
/-- The rows strictly inside a column count as its crossings. -/
private theorem sum_inside (G : Diagram n) (s : Fin n) :
    -endSign G s * ∑ i with min (G.O s) (G.X s) < i ∧ i < max (G.O s) (G.X s), rowCross G s i =
      ∑ k, if (s, k) ∈ crossings G then
        (if k < G.next k then endSign G s else -endSign G s) else 0 := by
  rw [sum_filter, ← Equiv.sum_comp G.O, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [crossings, mem_filter, mem_univ, true_and]
  by_cases hk : min (G.O s) (G.X s) < G.O k ∧ G.O k < max (G.O s) (G.X s)
  swap
  · rw [if_neg hk, mul_zero, if_neg fun e => hk ⟨e.2.2.1, e.2.2.2⟩]
  have h₁ : k ≠ s := by rintro rfl; rcases (G.O_ne_X k).lt_or_gt with h | h <;> simp [h.le] at hk
  have h₂ : G.next k ≠ s := fun e => by
    have : G.X s = G.O k := by rw [← e]; simp [Diagram.next_apply]
    simp only [this, Fin.lt_def, Fin.coe_min, Fin.coe_max] at hk; omega
  rw [if_pos hk, rowCross, Equiv.symm_apply_apply, ← Diagram.next_apply]
  simp only [hk.1, hk.2, and_true]
  have hne := G.next_ne k
  simp only [ne_eq, Fin.ext_iff] at h₁ h₂ hne
  simp only [Fin.le_def, Fin.lt_def, Fin.coe_min, Fin.coe_max]
  split_ifs <;> omega

/-- **The twist of a rim** is the writhe plus the tilts of the columns at which the surface passes
through the last level. -/
theorem twist_eq (G : Diagram n) {R : Matching.Rim n} (hR : R.IsRimOf G) :
    twist G R = writhe G +
      ∑ s with (R.hi s : ZMod n).val < (R.lo s : ZMod n).val, columnTilt G s := by
  have hw : writhe G = ∑ s, ∑ k, if (s, k) ∈ crossings G then
      (if k < G.next k then endSign G s else -endSign G s) else 0 := by
    rw [writhe, ← Fintype.sum_prod_type', sum_ite_mem, univ_inter]
  rw [hw, sum_filter, twist, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_inside, sum_Ioo_rowOfLevel (R.lo_lt_hi s) (hR.hi_lt s)]
  have key : ∀ l : ℤ, ∀ r : Fin n, (l : ZMod n) = ((r.val : ℕ) : ZMod n) → rowOfLevel l = r :=
    fun l r e => Matching.Rim.natCast_val_injective <| by
      obtain ⟨q, hq⟩ := exists_mul_add_rowOfLevel (n := n) l
      rw [hq] at e
      simpa using e
  have hval : ∀ r : Fin n, ((r.val : ℕ) : ZMod n).val = r.val := fun r =>
    ZMod.val_natCast_of_lt r.isLt
  have hO : rowCross G s (G.O s) = -if s < G.next s then (1 : ℤ) else 0 := by
    have := G.next_ne s
    simp only [rowCross, Equiv.symm_apply_apply, ← Diagram.next_apply, le_refl, if_true]
    simp only [ne_eq, Fin.ext_iff, Fin.le_def, Fin.lt_def] at this ⊢
    split_ifs <;> omega
  have hX : rowCross G s (G.X s) = if s < G.next.symm s then (1 : ℤ) else 0 := by
    have e : G.O.symm (G.X s) = G.next.symm s := by
      rw [Equiv.eq_symm_apply]; simp [Diagram.next_apply]
    simp only [rowCross, Equiv.symm_apply_apply, e, le_refl, if_true]
    simp only [Fin.le_def, Fin.lt_def]
    split_ifs <;> omega
  rcases (G.O_ne_X s).lt_or_gt with h | h <;> rcases hR.rows s with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    simp [h₁, h₂, key _ _ h₁, key _ _ h₂, hval, endSign, columnTilt, h, h.not_gt, h.le,
      h.ne, h.ne', sum_outside G s _ _ h, hO, hX] <;> omega

/-- **Twice the twist of any rim of a diagram is the double twist of the diagram.** -/
theorem two_mul_twist_eq (G : Diagram n) {R : Matching.Rim n} (hR : R.IsRimOf G) :
    2 * twist G R = doubleTwist G := by
  rw [twist_eq G hR, mul_add, two_mul_sum_wrapped_eq G hR, doubleTwist]

end LowDimensionalTopology.GridTilt
