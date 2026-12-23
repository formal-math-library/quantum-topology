import Canon.Other.Proofs.Braid.GarsideElement
import Canon.Other.Proofs.Lemmas.Braid.Garside.Classical
import Canon.Other.Proofs.Lemmas.Braid.Word.NatGenerator
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Products of all generators and the full twist

The product of the odd generators followed by that of the even ones is conjugate to the product of
all generators in increasing order, and the full twist is the `n`-th power of the latter and of
the decreasing product.

## Main results

* `Canon.BraidGroup.isConj_parityProd_ascending`, `Canon.BraidGroup.halfTwist_sq_eq_ascending_pow`
* `Canon.BraidGroup.dualGarsideElement_pow`
-/

namespace Canon

namespace PositiveBraidMonoid

variable {n : ℕ}

/-- The product of the `j` generators from `i` on, in increasing order. -/
def segment (n i : ℕ) : ℕ → PositiveBraidMonoid n
  | 0 => 1
  | j + 1 => segment n i j * gen n (i + j)

lemma segment_zero (k : ℕ) : segment n 0 k = row n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [segment, row, ih, Nat.zero_add]

lemma rev_gen (i : ℕ) : rev (gen n i) = gen n i := by
  unfold gen
  split_ifs
  · exact rev_σ _
  · rfl

/-- A decreasing segment below the top of a row moves down by one across it. -/
lemma rev_segment_succ_mul_row {i j k : ℕ} (h : i + j < k) (hk : k ≤ n - 1) :
    rev (segment n (i + 1) j) * row n k = row n k * rev (segment n i j) := by
  induction j with
  | zero =>
    have h1 : rev (1 : PositiveBraidMonoid n) = 1 := rfl
    simp [segment, h1]
  | succ j ih =>
    simp only [segment, rev_mul, rev_gen]
    rw [mul_assoc, ih (by omega), ← mul_assoc, show i + 1 + j = i + j + 1 by omega,
      ← row_mul_gen (i := i + j) (by omega) hk, mul_assoc]

/-- The half twist is also the smaller one followed by a decreasing row. -/
lemma twist_succ_eq {k : ℕ} (hk : k + 1 ≤ n - 1) :
    twist n (k + 1) = twist n k * rev (row n (k + 1)) := by
  induction k with
  | zero =>
    have h1 : rev (1 : PositiveBraidMonoid n) = 1 := rfl
    simp [twist, row, rev_gen]
  | succ k ih =>
    calc twist n (k + 2) = row n (k + 1) * gen n (k + 1) * twist n (k + 1) := rfl
      _ = row n (k + 1) * (gen n (k + 1) * twist n k) * rev (row n (k + 1)) := by
          rw [ih (by omega)]; simp only [mul_assoc]
      _ = row n (k + 1) * (twist n k * gen n (k + 1)) * rev (row n (k + 1)) := by
          rw [(commute_gen_twist le_rfl (by omega)).eq]
      _ = twist n (k + 1) * rev (row n (k + 2)) := by
          simp only [twist, row, rev_mul, rev_gen, mul_assoc]

/-- A decreasing row followed by the increasing one commutes with the generators below its top. -/
lemma commute_rev_row_mul_row {i k : ℕ} (h : i + 1 < k) (hk : k ≤ n - 1) :
    Commute (rev (row n k) * row n k) (gen n i) := by
  have e := congrArg rev (row_mul_gen h hk)
  simp only [rev_mul, rev_gen] at e
  rw [Commute, SemiconjBy, mul_assoc, row_mul_gen h hk, ← mul_assoc, ← e, mul_assoc]

lemma commute_row_of_forall {x : PositiveBraidMonoid n} {k : ℕ}
    (h : ∀ i < k, Commute x (gen n i)) : Commute x (row n k) := by
  induction k with
  | zero => exact Commute.one_right x
  | succ k ih => exact (ih fun i hi => h i (by omega)).mul_right (h k (by omega))

lemma commute_twist_of_forall {x : PositiveBraidMonoid n} {k : ℕ}
    (h : ∀ i < k, Commute x (gen n i)) : Commute x (twist n k) := by
  induction k with
  | zero => exact Commute.one_right x
  | succ k ih => exact (commute_row_of_forall h).mul_right (ih fun i hi => h i (by omega))

/-- The powers of a row up to its length plus one. -/
lemma row_succ_pow {k : ℕ} (hk : k + 1 ≤ n - 1) {j : ℕ} (hj : j ≤ k + 1) :
    row n (k + 1) ^ j = row n k ^ j * rev (segment n (k + 1 - j) j) := by
  induction j with
  | zero => rw [pow_zero, pow_zero, one_mul]; rfl
  | succ j ih =>
    rw [pow_succ, ih (by omega), mul_assoc, show k + 1 - j = k - j + 1 by omega,
      rev_segment_succ_mul_row (by omega) hk, ← mul_assoc,
      show k + 1 - (j + 1) = k - j by omega]
    simp only [row, segment, rev_mul, rev_gen, pow_succ, mul_assoc, show k - j + j = k by omega]

/-- The square of the half twist on the first `k + 1` strands is a power of the row. -/
theorem twist_sq {k : ℕ} (hk : k ≤ n - 1) : twist n k ^ 2 = row n k ^ (k + 1) := by
  induction k with
  | zero => simp [twist, row]
  | succ k ih =>
    calc twist n (k + 1) ^ 2
        = twist n k * (rev (row n (k + 1)) * row n (k + 1)) * twist n k := by
          rw [pow_two]
          nth_rw 1 [twist_succ_eq hk]
          simp only [twist, mul_assoc]
      _ = twist n k ^ 2 * (rev (row n (k + 1)) * row n (k + 1)) := by
          rw [mul_assoc, (commute_twist_of_forall fun i hi =>
            commute_rev_row_mul_row (by omega) hk).eq, ← mul_assoc, ← pow_two]
      _ = row n (k + 1) ^ (k + 1 + 1) := by
          rw [ih (by omega), pow_succ (row n (k + 1)), row_succ_pow hk le_rfl, Nat.sub_self,
            segment_zero, mul_assoc]

end PositiveBraidMonoid

namespace BraidGroup

open PositiveBraidMonoid (row)

variable {n : ℕ}

/-- The product of the generators below `k` whose index has the parity of `s`, in increasing
order. -/
def parityProd (n s k : ℕ) : BraidGroup n :=
  (((List.range k).filter fun i => i % 2 == s % 2).map (natGen n)).prod

/-- The subgroup of the generators below `k`. -/
def belowSubgroup (n k : ℕ) : Subgroup (BraidGroup n) :=
  Subgroup.closure (natGen n '' Set.Iio k)

lemma belowSubgroup_mono {j k : ℕ} (h : j ≤ k) : belowSubgroup n j ≤ belowSubgroup n k :=
  Subgroup.closure_mono (Set.image_mono (Set.Iio_subset_Iio h))

lemma commute_of_mem_belowSubgroup {j k : ℕ} (h : j + 1 ≤ k) {x : BraidGroup n}
    (hx : x ∈ belowSubgroup n j) : Commute x (natGen n k) := by
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    exact commute_natGen (Or.inl (by simp only [Set.mem_Iio] at hi; omega))
  | one => exact Commute.one_left _
  | mul y z _ _ hy hz => exact hy.mul_left hz
  | inv y _ hy => exact hy.inv_left

lemma parityProd_succ (s k : ℕ) :
    parityProd n s (k + 1) =
      parityProd n s k * if k % 2 = s % 2 then natGen n k else 1 := by
  simp only [parityProd, List.range_succ, List.filter_append, List.map_append, List.prod_append]
  by_cases h : k % 2 = s % 2 <;> simp [h]

lemma parityProd_mem (s k : ℕ) : parityProd n s k ∈ belowSubgroup n k :=
  (belowSubgroup n k).list_prod_mem fun x hx => by
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hx
    obtain ⟨i, ⟨hi, -⟩, rfl⟩ := hx
    exact Subgroup.subset_closure ⟨i, hi, rfl⟩

/-- A generator commutes with the product of those below it of its own parity. -/
lemma commute_parityProd (k : ℕ) : Commute (parityProd n k k) (natGen n k) :=
  Commute.list_prod_left _ _ fun x hx => by
    simp only [List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq] at hx
    obtain ⟨i, ⟨hi, hpar⟩, rfl⟩ := hx
    exact commute_natGen (Or.inl (by omega))

lemma parityProd_congr {s t : ℕ} (h : s % 2 = t % 2) (k : ℕ) :
    parityProd n s k = parityProd n t k := by rw [parityProd, parityProd, h]

/-- The even generators followed by the odd ones, one more: the new one at an end. -/
lemma parityProd_mul_succ (k : ℕ) :
    parityProd n 0 (k + 1) * parityProd n 1 (k + 1) =
      if k % 2 = 0 then natGen n k * (parityProd n 0 k * parityProd n 1 k)
        else parityProd n 0 k * parityProd n 1 k * natGen n k := by
  rw [parityProd_succ, parityProd_succ]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [if_pos h, if_neg (by omega), if_pos h, mul_one, parityProd_congr (t := k) (by omega),
      (commute_parityProd k).eq, mul_assoc]
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), mul_one, mul_assoc]

lemma natGen_eq_toBraidGroup (i : ℕ) :
    PositiveBraidMonoid.toBraidGroup (PositiveBraidMonoid.gen n i) = natGen n i := by
  unfold PositiveBraidMonoid.gen natGen
  split_ifs
  · exact PositiveBraidMonoid.toBraidGroup_σ _
  · exact map_one _

lemma parityProd_mul_mem (k : ℕ) :
    parityProd n 0 k * parityProd n 1 k ∈ belowSubgroup n k :=
  mul_mem (parityProd_mem 0 k) (parityProd_mem 1 k)

/-- Even times odd generators, conjugated into increasing order by generators below the top. -/
lemma exists_conj_parityProd_ascending (k : ℕ) :
    ∃ g ∈ belowSubgroup n (k - 1), g * (parityProd n 0 k * parityProd n 1 k) * g⁻¹ =
      PositiveBraidMonoid.toBraidGroup (row n k) := by
  induction k with
  | zero => exact ⟨1, one_mem _, by simp [parityProd, PositiveBraidMonoid.row]⟩
  | succ k ih =>
    obtain ⟨g, hg, he⟩ := ih
    have hc : g * natGen n k = natGen n k * g := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have : g = 1 := by
          have hbot : belowSubgroup n (0 - 1) = ⊥ := by simp [belowSubgroup]
          rw [hbot] at hg
          exact hg
        simp [this]
      · exact (commute_of_mem_belowSubgroup (by omega) hg).eq
    rw [Nat.add_sub_cancel, PositiveBraidMonoid.row, map_mul, natGen_eq_toBraidGroup,
      parityProd_mul_succ, ← he]
    have hX := parityProd_mul_mem (n := n) k
    set X := parityProd n 0 k * parityProd n 1 k
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · refine ⟨g * X, mul_mem (belowSubgroup_mono (Nat.sub_le k 1) hg) hX, ?_⟩
      rw [if_pos h]
      simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
      rw [← (show Commute g (natGen n k) from hc).inv_left.eq]
    · refine ⟨g, belowSubgroup_mono (Nat.sub_le k 1) hg, ?_⟩
      rw [if_neg (by omega)]
      simp only [mul_assoc]
      rw [← (show Commute g (natGen n k) from hc).inv_left.eq]

/-- The increasing product of all generators, from the monoid. -/
lemma toBraidGroup_row_top (n : ℕ) :
    PositiveBraidMonoid.toBraidGroup (row n (n - 1)) =
      (List.ofFn fun i : Fin (n - 1) => σ i).prod :=
  PositiveBraidMonoid.toBraidGroup_row _ le_rfl

/-- Even times odd generators are conjugate to the increasing product of all of them. -/
theorem isConj_parityProd_ascending (n : ℕ) :
    IsConj (parityProd n 0 (n - 1) * parityProd n 1 (n - 1))
      (List.ofFn fun i : Fin (n - 1) => σ i).prod := by
  obtain ⟨g, -, hg⟩ := exists_conj_parityProd_ascending (n := n) (n - 1)
  exact isConj_iff.2 ⟨g, hg.trans (toBraidGroup_row_top n)⟩

/-- The full twist is the `n`-th power of the increasing product of all generators. -/
theorem halfTwist_sq_eq_ascending_pow (n : ℕ) :
    halfTwist n ^ 2 = (List.ofFn fun i : Fin (n - 1) => σ i).prod ^ n := by
  rw [← toBraidGroup_row_top, ← PositiveBraidMonoid.toBraidGroup_twist_eq, ← map_pow,
    PositiveBraidMonoid.twist_sq le_rfl, ← map_pow]
  rcases n with _ | n <;> simp [PositiveBraidMonoid.row]

lemma toBraidGroup_rev_row_top (n : ℕ) :
    PositiveBraidMonoid.toBraidGroup (PositiveBraidMonoid.rev (row n (n - 1))) =
      dualGarsideElement n := by
  have h : ∀ (k : ℕ) (hk : k ≤ n - 1),
      PositiveBraidMonoid.toBraidGroup (PositiveBraidMonoid.rev (row n k)) =
      (List.ofFn fun i : Fin k => σ (n := n) ⟨k - 1 - i, by omega⟩).prod := by
    intro k hk
    induction k with
    | zero =>
      have h1 : PositiveBraidMonoid.rev (1 : PositiveBraidMonoid n) = 1 := rfl
      simp [PositiveBraidMonoid.row, h1]
    | succ k ih =>
      rw [PositiveBraidMonoid.row, PositiveBraidMonoid.rev_mul, PositiveBraidMonoid.rev_gen,
        map_mul, ih (by omega), natGen_eq_toBraidGroup, natGen_of_lt (by omega : k < n - 1),
        List.ofFn_succ (f := fun i : Fin (k + 1) => σ (n := n) ⟨k + 1 - 1 - i, by omega⟩),
        List.prod_cons]
      refine congrArg₂ (· * ·) ?_ (congrArg List.prod (congrArg List.ofFn (funext fun i => ?_)))
      · simp
      · congr 2
        simp only [Fin.val_succ]
        omega
  rw [h _ le_rfl]
  rfl

/-- The full twist is the `n`-th power of the dual Garside element, by word reversal. -/
theorem dualGarsideElement_pow (n : ℕ) : dualGarsideElement n ^ n = halfTwist n ^ 2 := by
  have htwist : ∀ k, k ≤ n - 1 →
      PositiveBraidMonoid.rev (PositiveBraidMonoid.twist n k) = PositiveBraidMonoid.twist n k := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      rw [PositiveBraidMonoid.twist, PositiveBraidMonoid.rev_mul, ih (by omega),
        ← PositiveBraidMonoid.twist_succ_eq hk, PositiveBraidMonoid.twist]
  have hpow : ∀ (x : PositiveBraidMonoid n) (k : ℕ),
      PositiveBraidMonoid.rev (x ^ k) = PositiveBraidMonoid.rev x ^ k := by
    intro x k
    induction k with
    | zero => simp only [pow_zero]; rfl
    | succ k ih => rw [pow_succ, PositiveBraidMonoid.rev_mul, ih, pow_succ']
  rcases n with _ | n
  · have h0 : ∀ β : BraidGroup 0, β = 1 := fun β => by
      induction β using induction_on with
      | one => rfl
      | σ_mul i => exact i.elim0
      | inv_σ_mul i => exact i.elim0
    exact (h0 _).trans (h0 _).symm
  rw [← toBraidGroup_rev_row_top, ← PositiveBraidMonoid.toBraidGroup_twist_eq, ← map_pow,
    ← map_pow, ← hpow]
  congr 1
  rw [← htwist _ le_rfl, ← hpow, PositiveBraidMonoid.twist_sq le_rfl]
  rfl

end BraidGroup

end Canon
