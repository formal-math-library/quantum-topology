import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Sums of residues of a quotient of products of linear factors

For families `s`, `t` of points in a field, `residueSum` is the sum over `c ∈ s` of the residue at
`c` of `z ^ m ∏ₜ (z - t) / ∏ₛ (z - s)`. It is the coefficient of the expansion at infinity of that
function, and the sums with one or two of the factors of `t` removed are those coefficients
convolved with geometric series.

## Main statements

* `residueSum_eq`, `sum_residue_div`, `sum_residue_div_div`.
-/

noncomputable section

open PowerSeries

namespace Canon

namespace ResidueSums

variable {ι K : Type*} [DecidableEq ι] [Field K] (x : ι → K)

/-- The geometric series of `a`. -/
def geometric (a : K) : K⟦X⟧ := PowerSeries.mk fun n => a ^ n

/-- The product of the `1 - x i X` over a finite family. -/
def prodSeries (s : Finset ι) : K⟦X⟧ := ∏ i ∈ s, (1 - C (x i) * X)

/-- The expansion at infinity of `∏ₜ (z - t) / ∏ₛ (z - s)`, without its power of `z`. -/
def ratioSeries (t s : Finset ι) : K⟦X⟧ := prodSeries x t * ∏ i ∈ s, geometric (x i)

/-- The coefficient at an integer, zero at negative ones. -/
def coeffInt (f : K⟦X⟧) (j : ℤ) : K := if 0 ≤ j then coeff j.toNat f else 0

/-- The sum over `c ∈ s` of the residues of `z ^ m ∏ₜ (z - t) / ∏ₛ (z - s)`. -/
def residueSum (s t : Finset ι) (m : ℕ) : K :=
  ∑ c ∈ s, x c ^ m * (∏ i ∈ t, (x c - x i)) / ∏ i ∈ s.erase c, (x c - x i)

variable {x}

omit [DecidableEq ι] in
lemma coeff_geometric (a : K) (n : ℕ) : coeff n (geometric a) = a ^ n := coeff_mk _ _

omit [DecidableEq ι] in
lemma one_sub_mul_geometric (a : K) : (1 - C a * X) * geometric a = 1 := by
  ext (_ | n)
  · simp [geometric]
  · rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_geometric,
      coeff_geometric, coeff_one, if_neg n.succ_ne_zero, pow_succ']
    ring

omit [DecidableEq ι] in
lemma prodSeries_mul_prod_geometric (s : Finset ι) :
    prodSeries x s * ∏ i ∈ s, geometric (x i) = 1 := by
  rw [prodSeries, ← Finset.prod_mul_distrib]
  simp [one_sub_mul_geometric]

omit [DecidableEq ι] in
/-- The expansions of a quotient and of its inverse are inverse to each other. -/
lemma ratioSeries_mul_ratioSeries (t s : Finset ι) :
    ratioSeries x t s * ratioSeries x s t = 1 := by
  rw [ratioSeries, ratioSeries, mul_mul_mul_comm, mul_comm (∏ i ∈ s, geometric (x i)),
    ← mul_mul_mul_comm, prodSeries_mul_prod_geometric, prodSeries_mul_prod_geometric, one_mul]

omit [DecidableEq ι] in
lemma coeff_zero_ratioSeries (t s : Finset ι) : coeff 0 (ratioSeries x t s) = 1 := by
  simp [ratioSeries, prodSeries, geometric, map_prod]

/-- The coefficients of `∏ₜ (1 - t X)` times a geometric series beyond the size of `t`. -/
lemma coeff_prodSeries_mul_geometric (t : Finset ι) (a : K) (n : ℕ) :
    coeff (n + t.card) (prodSeries x t * geometric a) = a ^ n * ∏ i ∈ t, (a - x i) := by
  induction t using Finset.induction_on generalizing n with
  | empty => simp [prodSeries, coeff_geometric]
  | insert i t hi ih =>
    have h1 := ih (n + 1)
    rw [show n + 1 + t.card = n + t.card + 1 by omega] at h1
    rw [Finset.card_insert_of_notMem hi, prodSeries, Finset.prod_insert hi,
      Finset.prod_insert hi, ← prodSeries, mul_assoc, sub_mul, one_mul, map_sub, mul_assoc,
      coeff_C_mul, ← add_assoc, coeff_succ_X_mul, h1, ih n, pow_succ]
    ring

variable (hx : Function.Injective x)

include hx in
/-- Partial fractions of the reciprocal of a product of linear factors. -/
lemma sum_geometric_div (s : Finset ι) (hs : s.Nonempty) :
    ∑ c ∈ s, C (∏ i ∈ s.erase c, (x c - x i))⁻¹ * geometric (x c) =
      X ^ (s.card - 1) * ∏ i ∈ s, geometric (x i) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    obtain ⟨a, ha⟩ := hs
    rcases (s.erase a).eq_empty_or_nonempty with h | ⟨b, hb⟩
    · obtain rfl : s = {a} := by
        rcases Finset.erase_eq_empty_iff _ _ |>.1 h with h | h
        · exact absurd (h ▸ ha) (Finset.notMem_empty a)
        · exact h
      simp
    · have hab : a ≠ b := fun e => (Finset.ne_of_mem_erase hb) e.symm
      have hb' : b ∈ s := Finset.mem_of_mem_erase hb
      have hne : x a - x b ≠ 0 := sub_ne_zero.2 fun e => hab (hx e)
      obtain ⟨r, hra, hrb, rfl⟩ : ∃ r : Finset ι, a ∉ r ∧ b ∉ r ∧ s = insert a (insert b r) :=
        ⟨(s.erase a).erase b, by simp, by simp, by
          rw [Finset.insert_erase hb, Finset.insert_erase ha]⟩
      have hbr : a ∉ insert b r := by simp [hab, hra]
      have har : b ∉ insert a r := by simp [Ne.symm hab, hrb]
      have ea := ih _ (by simp [hbr, hra, hrb]) (insert a r) ⟨a, by simp⟩ rfl
      have eb := ih _ (by simp [hbr, hrb]) (insert b r) ⟨b, by simp⟩ rfl
      simp only [Finset.card_insert_of_notMem hra, Finset.card_insert_of_notMem hrb,
        Nat.add_sub_cancel] at ea eb
      refine mul_left_cancel₀ (a := C (x a - x b)) ?_ ?_
      · exact (map_ne_zero_iff _ PowerSeries.C_injective).2 hne
      calc C (x a - x b) * _
          = (∑ c ∈ insert a r, C (∏ i ∈ (insert a r).erase c, (x c - x i))⁻¹ * geometric (x c)) -
            ∑ c ∈ insert b r, C (∏ i ∈ (insert b r).erase c, (x c - x i))⁻¹ * geometric (x c) := ?_
        _ = X ^ r.card * ((∏ i ∈ insert a r, geometric (x i)) -
            ∏ i ∈ insert b r, geometric (x i)) := by rw [ea, eb, mul_sub]
        _ = _ := ?_
      · rw [Finset.mul_sum, Finset.sum_insert hbr, Finset.sum_insert hrb, Finset.sum_insert hra,
          Finset.sum_insert hrb, Finset.erase_insert hbr, Finset.erase_insert hra,
          Finset.erase_insert_of_ne hab, Finset.erase_insert hrb,
          Finset.prod_insert hrb, Finset.prod_insert hra]
        have hsum : ∀ c ∈ r, C (x a - x b) *
            (C (∏ i ∈ (insert a (insert b r)).erase c, (x c - x i))⁻¹ * geometric (x c)) =
            C (∏ i ∈ (insert a r).erase c, (x c - x i))⁻¹ * geometric (x c) -
              C (∏ i ∈ (insert b r).erase c, (x c - x i))⁻¹ * geometric (x c) := by
          intro c hc
          have hca : c ≠ a := fun e => hra (e ▸ hc)
          have hcb : c ≠ b := fun e => hrb (e ▸ hc)
          have h1 : x c - x a ≠ 0 := sub_ne_zero.2 fun e => hca (hx e)
          have h2 : x c - x b ≠ 0 := sub_ne_zero.2 fun e => hcb (hx e)
          rw [Finset.erase_insert_of_ne (Ne.symm hca), Finset.erase_insert_of_ne (Ne.symm hcb),
            Finset.erase_insert_of_ne (Ne.symm hca), Finset.prod_insert (by simp [hab, hra]),
            Finset.prod_insert (by simp [hrb]), Finset.prod_insert (by simp [hra]),
            ← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]
          congr 2
          field_simp
          ring
        rw [Finset.sum_congr rfl hsum, Finset.sum_sub_distrib, ← mul_assoc, ← map_mul,
          ← mul_assoc, ← map_mul]
        have e1 : (x a - x b) * ((x a - x b) * ∏ i ∈ r, (x a - x i))⁻¹ =
            (∏ i ∈ r, (x a - x i))⁻¹ := by field_simp
        have e2 : (x a - x b) * ((x b - x a) * ∏ i ∈ r, (x b - x i))⁻¹ =
            -(∏ i ∈ r, (x b - x i))⁻¹ := by
          rw [show x b - x a = -(x a - x b) by ring]
          field_simp
        rw [e1, e2, map_neg, neg_mul]
        ring
      · rw [Finset.card_insert_of_notMem hbr, Finset.card_insert_of_notMem hrb,
          Nat.add_sub_cancel, pow_succ, Finset.prod_insert hra, Finset.prod_insert hrb,
          Finset.prod_insert hbr, Finset.prod_insert hrb, map_sub]
        linear_combination
          (X ^ r.card * geometric (x a) * ∏ i ∈ r, geometric (x i)) *
              (one_sub_mul_geometric (x b)).symm -
            (X ^ r.card * geometric (x b) * ∏ i ∈ r, geometric (x i)) *
              (one_sub_mul_geometric (x a)).symm

include hx in
/-- The sums of residues are coefficients of the expansion at infinity. -/
lemma residueSum_eq (s t : Finset ι) (m : ℕ) :
    residueSum x s t m = coeffInt (ratioSeries x t s) (m + 1 + t.card - s.card) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [residueSum, Finset.sum_empty, ratioSeries, Finset.prod_empty, mul_one,
      Finset.card_empty, Nat.cast_zero, sub_zero]
    rw [coeffInt, if_pos (by positivity),
      show ((m : ℤ) + 1 + t.card).toNat = (m + 1) + t.card by omega]
    induction t using Finset.induction_on generalizing m with
    | empty => simp [prodSeries]
    | insert i t hi ih =>
      rw [Finset.card_insert_of_notMem hi, prodSeries, Finset.prod_insert hi, ← prodSeries,
        sub_mul, one_mul, map_sub, ← add_assoc, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
        show m + 1 + t.card + 1 = (m + 1 + 1) + t.card by omega, ← ih (m + 1), ← ih m]
      simp
  · have hk := hs.card_pos
    calc residueSum x s t m
        = coeff (m + t.card)
          (prodSeries x t * ∑ c ∈ s, C (∏ i ∈ s.erase c, (x c - x i))⁻¹ * geometric (x c)) := by
          rw [Finset.mul_sum, map_sum, residueSum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← mul_assoc, mul_comm _ (C _), mul_assoc, coeff_C_mul,
            coeff_prodSeries_mul_geometric, div_eq_mul_inv, mul_comm]
      _ = coeff (m + t.card) (X ^ (s.card - 1) * ratioSeries x t s) := by
          rw [sum_geometric_div hx s hs, ratioSeries]
          ring_nf
      _ = _ := by
          rw [coeff_X_pow_mul', coeffInt]
          by_cases h : s.card - 1 ≤ m + t.card
          · rw [if_pos h, if_pos (by omega)]
            congr 2
            omega
          · rw [if_neg h, if_neg (by omega)]

include hx in
/-- The sum of residues divided by the difference to a point `a` of `t`. -/
lemma sum_residue_div {s t : Finset ι} (hst : Disjoint s t) {a : ι} (ha : a ∈ t) :
    ∑ c ∈ s, (∏ i ∈ t, (x c - x i)) / (∏ i ∈ s.erase c, (x c - x i)) / (x c - x a) =
      coeffInt (geometric (x a) * ratioSeries x t s) ((t.card : ℤ) - s.card) := by
  have h := residueSum_eq hx s (t.erase a) 0
  rw [Finset.card_erase_of_mem ha, Nat.cast_sub (Finset.card_pos.2 ⟨a, ha⟩)] at h
  rw [show (t.card : ℤ) - s.card = (0 : ℕ) + 1 + ((t.card : ℤ) - (1 : ℕ)) - s.card by
    push_cast; ring]
  rw [show geometric (x a) * ratioSeries x t s = ratioSeries x (t.erase a) s by
    rw [ratioSeries, ratioSeries, prodSeries, prodSeries, ← Finset.mul_prod_erase t _ ha,
      ← mul_assoc, ← mul_assoc (geometric (x a)), mul_comm (geometric (x a)) (1 - _),
      one_sub_mul_geometric, one_mul], ← h, residueSum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hne : x c - x a ≠ 0 :=
    sub_ne_zero.2 fun e => Finset.disjoint_left.1 hst hc (hx e ▸ ha)
  rw [← Finset.mul_prod_erase t _ ha, pow_zero, one_mul]
  field_simp

include hx in
/-- The sum of residues divided by the differences to two points of `t`. -/
lemma sum_residue_div_div {s t : Finset ι} (hst : Disjoint s t) {a e : ι} (ha : a ∈ t)
    (he : e ∈ t) :
    ∑ c ∈ s, (∏ i ∈ t, (x c - x i)) / (∏ i ∈ s.erase c, (x c - x i)) /
          ((x c - x a) * (x c - x e)) +
        (if a = e then (∏ i ∈ t.erase a, (x a - x i)) / ∏ i ∈ s, (x a - x i) else 0) =
      coeffInt (geometric (x a) * geometric (x e) * ratioSeries x t s)
        ((t.card : ℤ) - s.card - 1) := by
  have hne : ∀ c ∈ s, ∀ b ∈ t, x c - x b ≠ 0 := fun c hc b hb =>
    sub_ne_zero.2 fun h => Finset.disjoint_left.1 hst hc (hx h ▸ hb)
  have htc := Finset.card_pos.2 ⟨a, ha⟩
  split_ifs with hae
  · subst hae
    have has : a ∉ s := Finset.disjoint_right.1 hst ha
    have h := residueSum_eq hx (insert a s) (t.erase a) 0
    rw [Finset.card_erase_of_mem ha, Nat.cast_sub htc,
      Finset.card_insert_of_notMem has] at h
    rw [show ((t.card : ℤ) - s.card - 1) = (0 : ℕ) + 1 + ((t.card : ℤ) - (1 : ℕ)) - (s.card + 1 : ℕ)
      by push_cast; ring]
    rw [show geometric (x a) * geometric (x a) * ratioSeries x t s =
        ratioSeries x (t.erase a) (insert a s) by
      rw [ratioSeries, ratioSeries, prodSeries, prodSeries, ← Finset.mul_prod_erase t _ ha,
        Finset.prod_insert has]
      linear_combination (geometric (x a) * (∏ i ∈ t.erase a, (1 - C (x i) * X)) *
        ∏ i ∈ s, geometric (x i)) * one_sub_mul_geometric (x a), ← h, residueSum,
      Finset.sum_insert has, Finset.erase_insert has, pow_zero, one_mul, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.erase_insert_of_ne (fun e : a = c => has (e ▸ hc)), pow_zero, one_mul,
      Finset.prod_insert (fun e => has (Finset.mem_of_mem_erase e)),
      ← Finset.mul_prod_erase t _ ha]
    have := hne c hc a ha
    field_simp
  · rw [add_zero]
    have hea : e ∈ t.erase a := Finset.mem_erase.2 ⟨Ne.symm hae, he⟩
    have h2 := Finset.card_pos.2 ⟨e, hea⟩
    have h := residueSum_eq hx s ((t.erase a).erase e) 0
    rw [Finset.card_erase_of_mem hea, Nat.cast_sub h2, Finset.card_erase_of_mem ha,
      Nat.cast_sub htc] at h
    rw [show ((t.card : ℤ) - s.card - 1) =
      (0 : ℕ) + 1 + ((t.card : ℤ) - (1 : ℕ) - (1 : ℕ)) - s.card by push_cast; ring]
    rw [show geometric (x a) * geometric (x e) * ratioSeries x t s =
        ratioSeries x ((t.erase a).erase e) s by
      rw [ratioSeries, ratioSeries, prodSeries, prodSeries, ← Finset.mul_prod_erase t _ ha,
        ← Finset.mul_prod_erase (t.erase a) _ hea]
      linear_combination (geometric (x e) * (1 - C (x e) * X) *
          (∏ i ∈ (t.erase a).erase e, (1 - C (x i) * X)) * ∏ i ∈ s, geometric (x i)) *
          one_sub_mul_geometric (x a) +
        ((∏ i ∈ (t.erase a).erase e, (1 - C (x i) * X)) * ∏ i ∈ s, geometric (x i)) *
          one_sub_mul_geometric (x e), ← h, residueSum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [← Finset.mul_prod_erase t _ ha, ← Finset.mul_prod_erase (t.erase a) _ hea, pow_zero,
      one_mul]
    have := hne c hc a ha
    have := hne c hc e he
    field_simp

omit [DecidableEq ι] in
/-- A coefficient of a series times a geometric one, as a sum over the power of the ratio. -/
lemma coeffInt_geometric_mul (a : K) (f : K⟦X⟧) (j : ℤ) :
    coeffInt (geometric a * f) j =
      ∑ A ∈ Finset.range (j + 1).toNat, a ^ A * coeff (j.toNat - A) f := by
  unfold coeffInt
  split_ifs with h
  · rw [show (j + 1).toNat = j.toNat + 1 by omega, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [coeff_geometric]
  · rw [show (j + 1).toNat = 0 by omega, Finset.range_zero, Finset.sum_empty]

omit [DecidableEq ι] in
/-- A coefficient of a series times two geometric ones, as a double sum. -/
lemma coeffInt_geometric_mul_geometric_mul (a e : K) (f : K⟦X⟧) (n : ℤ) :
    coeffInt (geometric a * geometric e * f) (n - 1) =
      ∑ A ∈ Finset.range n.toNat, ∑ B ∈ Finset.range (n.toNat - A),
        a ^ A * e ^ B * coeff (n.toNat - 1 - A - B) f := by
  rw [mul_assoc, coeffInt_geometric_mul, sub_add_cancel]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.mem_range] at hA
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    show ((n - 1).toNat - A).succ = n.toNat - A by omega]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [coeff_geometric, show (n - 1).toNat - A - B = n.toNat - 1 - A - B by omega]
  ring

end ResidueSums

end Canon
