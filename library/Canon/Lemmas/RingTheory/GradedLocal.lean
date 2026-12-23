/-
A ring covered by a bounded family of graded pieces is local when its piece of degree zero is
local with a nilpotent radical.
-/
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Rings with a bounded grading and a local piece of degree zero

Let a nontrivial ring `R` be the sum of additive subgroups `G c`, `c : ℤ`, with `1 ∈ G 0`,
`G c * G d ⊆ G (c + d)` and `G c = 0` for `|c|` large. Let `N ⊆ G 0` be an additive subgroup
that is stable under multiplication by `G 0` on both sides, such that the products of `ν`
elements of `N` vanish and every element of `G 0` lies in `N` or is invertible in `G 0`. Then
`R` is a local ring.

The proof: for `x ∈ G c` and `y ∈ G (-c)` with `c ≠ 0` the product `x * y` lies in `N`
(otherwise `x` would be a unit, but its powers vanish). A long product of elements of `N` and
of the `G c`, `c ≠ 0`, then contains `ν` adjacent factors of total degree zero, each in `N`,
by the pigeonhole principle applied to the partial sums of the degrees; so such products
vanish, and every element whose part of degree zero lies in `N` is nilpotent.

## Main results

* `IsLocalRing.of_bounded_family`: the criterion.
-/

namespace IsLocalRing

namespace BoundedFamily

variable {R : Type*} [Ring R] {G : ℤ → AddSubgroup R} {N : AddSubgroup R}

/-- A pair of a degree `c` and an element of `G c` that lies in `N` when `c = 0`. -/
def IsStep (G : ℤ → AddSubgroup R) (N : AddSubgroup R) (p : ℤ × R) : Prop :=
  p.2 ∈ G p.1 ∧ (p.1 = 0 → p.2 ∈ N)

/-- The sum of the first `i` degrees of a list. -/
def deg (l : List (ℤ × R)) (i : ℕ) : ℤ :=
  ((l.take i).map Prod.fst).sum

/-- The product of the entries of a list from the place `i` to the place `j`. -/
def seg (l : List (ℤ × R)) (i j : ℕ) : R :=
  (((l.take j).drop i).map Prod.snd).prod

omit [Ring R] in
/-- For `i ≤ j`, the first `j` entries of a list are its first `i` entries followed by its entries
from the place `i` to the place `j`. -/
theorem take_eq_append (l : List (ℤ × R)) {i j : ℕ} (hij : i ≤ j) :
    l.take j = l.take i ++ (l.take j).drop i := by
  have h := (List.take_append_drop i (l.take j)).symm
  rwa [List.take_take, min_eq_left hij] at h

/-- The product of the entries of a list from a place to the same place is `1`. -/
theorem seg_self (l : List (ℤ × R)) (i : ℕ) : seg l i i = 1 := by
  have h : (l.take i).drop i = [] := List.drop_eq_nil_of_le (List.length_take_le i l)
  simp [seg, h]

/-- The product of the entries of a list from the place `0` to its length is the product of all its
entries. -/
theorem seg_zero_length (l : List (ℤ × R)) : seg l 0 l.length = (l.map Prod.snd).prod := by
  simp [seg]

/-- For `i ≤ j ≤ k` up to the length of a list, the product of its entries from `i` to `j` times the
product of its entries from `j` to `k` is the product of its entries from `i` to `k`. -/
theorem seg_mul (l : List (ℤ × R)) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (hk : k ≤ l.length) : seg l i j * seg l j k = seg l i k := by
  have h : (l.take k).drop i = (l.take j).drop i ++ (l.take k).drop j := by
    conv_lhs => rw [take_eq_append l hjk]
    exact List.drop_append_of_le_length (by
      rw [List.length_take, min_eq_left (hjk.trans hk)]; exact hij)
  simp [seg, h]

omit [Ring R] in
/-- For `i ≤ j`, the sum of the first `j` degrees of a list is the sum of its first `i` degrees plus
the sum of its degrees from the place `i` to the place `j`. -/
theorem deg_eq_add (l : List (ℤ × R)) {i j : ℕ} (hij : i ≤ j) :
    deg l j = deg l i + (((l.take j).drop i).map Prod.fst).sum := by
  unfold deg
  conv_lhs => rw [take_eq_append l hij]
  simp

/-- If `1 ∈ G 0` and `G c * G d ⊆ G (c + d)`, the product of the entries of a list, each in the
piece of its degree, lies in the piece of the sum of the degrees. -/
theorem prod_mem (hone : (1 : R) ∈ G 0)
    (hmul : ∀ c d, ∀ x ∈ G c, ∀ y ∈ G d, x * y ∈ G (c + d)) :
    ∀ l : List (ℤ × R), (∀ p ∈ l, p.2 ∈ G p.1) →
      (l.map Prod.snd).prod ∈ G (l.map Prod.fst).sum
  | [], _ => by simpa using hone
  | p :: t, h => by
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons]
    exact hmul _ _ _ (h p List.mem_cons_self) _
      (prod_mem hone hmul t fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- If `1 ∈ G 0` and `G c * G d ⊆ G (c + d)`, the product of the entries from the place `i` to the
place `j ≥ i` of a list of entries in the pieces of their degrees lies in `G (deg l j - deg l i)`.
-/
theorem seg_mem (hone : (1 : R) ∈ G 0)
    (hmul : ∀ c d, ∀ x ∈ G c, ∀ y ∈ G d, x * y ∈ G (c + d)) {l : List (ℤ × R)}
    (hl : ∀ p ∈ l, p.2 ∈ G p.1) {i j : ℕ} (hij : i ≤ j) :
    seg l i j ∈ G (deg l j - deg l i) := by
  have h := prod_mem hone hmul ((l.take j).drop i) fun p hp =>
    hl p (List.mem_of_mem_take (List.mem_of_mem_drop hp))
  rw [deg_eq_add l hij, add_sub_cancel_left]
  exact h

/-- The product of an element of `G c` and an element of `G (-c)`, `c ≠ 0`, lies in `N`. -/
theorem mul_mem_of_neg [Nontrivial R] (hone : (1 : R) ∈ G 0)
    (hmul : ∀ c d, ∀ x ∈ G c, ∀ y ∈ G d, x * y ∈ G (c + d))
    {W : ℕ} (hW : ∀ c : ℤ, (W : ℤ) < |c| → G c = ⊥)
    {ν : ℕ} (hnil : ∀ l : List R, l.length = ν → (∀ x ∈ l, x ∈ N) → l.prod = 0)
    (hloc : ∀ x ∈ G 0, x ∈ N ∨ ∃ y ∈ G 0, x * y = 1 ∧ y * x = 1)
    {c : ℤ} (hc : c ≠ 0) {x y : R} (hx : x ∈ G c) (hy : y ∈ G (-c)) : x * y ∈ N := by
  have hxy : x * y ∈ G 0 := by simpa using hmul c (-c) x hx y hy
  rcases hloc _ hxy with h | ⟨u, hu, hu1, -⟩
  · exact h
  exfalso
  have he : y * u * x ∈ G 0 := by
    have h := hmul _ _ _ (hmul _ _ _ hy _ hu) _ hx
    simpa using h
  have hee : (y * u * x) * (y * u * x) = y * u * x := by
    calc (y * u * x) * (y * u * x) = y * u * (x * y * u) * x := by noncomm_ring
      _ = y * u * x := by rw [hu1, mul_one]
  have hz : x * (y * u) = 1 := by rw [← mul_assoc]; exact hu1
  have hone' : y * u * x = 1 := by
    rcases hloc _ he with h | ⟨e', -, he1, -⟩
    · exfalso
      have h0 : y * u * x = 0 := by
        have hpow : ∀ n : ℕ, (List.replicate (n + 1) (y * u * x)).prod = y * u * x := by
          intro n
          induction n with
          | zero => simp
          | succ n ih => rw [List.replicate_succ, List.prod_cons, ih, hee]
        rcases Nat.eq_zero_or_pos ν with h0 | hpos
        · subst h0
          have h1 := hnil [] rfl (by simp)
          simp at h1
        · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
          rw [← hpow n]
          exact hnil _ (by simp) fun z hz => by rw [List.eq_of_mem_replicate hz]; exact h
      have h1 : (1 : R) = 0 := by
        calc (1 : R) = (x * y * u) * (x * y * u) := by rw [hu1, mul_one]
          _ = x * (y * u * x) * (y * u) := by noncomm_ring
          _ = 0 := by rw [h0, mul_zero, zero_mul]
      exact one_ne_zero h1
    · calc y * u * x = (y * u * x) * ((y * u * x) * e') := by rw [he1, mul_one]
        _ = ((y * u * x) * (y * u * x)) * e' := (mul_assoc _ _ _).symm
        _ = 1 := by rw [hee, he1]
  have hpowmem : ∀ n : ℕ, x ^ n ∈ G (n * c) := by
    intro n
    induction n with
    | zero => simpa using hone
    | succ n ih =>
      have h := hmul _ _ _ ih _ hx
      rw [pow_succ]
      have hd : ((n + 1 : ℕ) : ℤ) * c = n * c + c := by push_cast; ring
      rw [hd]
      exact h
  have hpow1 : ∀ n : ℕ, x ^ n * (y * u) ^ n = 1 := by
    intro n
    have hcomm : Commute x (y * u) := by
      change x * (y * u) = y * u * x
      rw [hz, hone']
    rw [← hcomm.mul_pow, hz, one_pow]
  have hzero : x ^ (W + 1) = 0 := by
    have hmem := hpowmem (W + 1)
    rw [hW] at hmem
    · simpa using hmem
    · rw [abs_mul]
      have h1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hc
      have h2 : |((W + 1 : ℕ) : ℤ)| = (W : ℤ) + 1 := by
        rw [abs_of_nonneg (by positivity)]; push_cast; ring
      rw [h2]
      nlinarith
  have h1 := hpow1 (W + 1)
  rw [hzero, zero_mul] at h1
  exact zero_ne_one h1

/-- A nonempty product of steps of total degree zero lies in `N`. -/
theorem block_mem [Nontrivial R] (hone : (1 : R) ∈ G 0)
    (hmul : ∀ c d, ∀ x ∈ G c, ∀ y ∈ G d, x * y ∈ G (c + d))
    {W : ℕ} (hW : ∀ c : ℤ, (W : ℤ) < |c| → G c = ⊥)
    (hNr : ∀ n ∈ N, ∀ x ∈ G 0, n * x ∈ N)
    {ν : ℕ} (hnil : ∀ l : List R, l.length = ν → (∀ x ∈ l, x ∈ N) → l.prod = 0)
    (hloc : ∀ x ∈ G 0, x ∈ N ∨ ∃ y ∈ G 0, x * y = 1 ∧ y * x = 1)
    {l : List (ℤ × R)} (hne : l ≠ []) (hl : ∀ p ∈ l, IsStep G N p)
    (hsum : (l.map Prod.fst).sum = 0) : (l.map Prod.snd).prod ∈ N := by
  obtain ⟨p, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.map_cons, List.sum_cons] at hsum
  rw [List.map_cons, List.prod_cons]
  have ht := prod_mem hone hmul t fun q hq => (hl q (List.mem_cons_of_mem _ hq)).1
  have hp := hl p List.mem_cons_self
  by_cases h0 : p.1 = 0
  · rw [h0, zero_add] at hsum
    rw [hsum] at ht
    exact hNr _ (hp.2 h0) _ ht
  · have hs : (t.map Prod.fst).sum = -p.1 := by linarith
    rw [hs] at ht
    exact mul_mem_of_neg hone hmul hW hnil hloc h0 hp.1 ht

/-- Under the hypotheses of `block_mem` on `G` and `N`, the product of the entries of a list of
steps from a place `i` to a later place `j` with `deg l i = deg l j` lies in `N`. -/
theorem seg_mem_of_deg_eq [Nontrivial R] (hone : (1 : R) ∈ G 0)
    (hmul : ∀ c d, ∀ x ∈ G c, ∀ y ∈ G d, x * y ∈ G (c + d))
    {W : ℕ} (hW : ∀ c : ℤ, (W : ℤ) < |c| → G c = ⊥)
    (hNr : ∀ n ∈ N, ∀ x ∈ G 0, n * x ∈ N)
    {ν : ℕ} (hnil : ∀ l : List R, l.length = ν → (∀ x ∈ l, x ∈ N) → l.prod = 0)
    (hloc : ∀ x ∈ G 0, x ∈ N ∨ ∃ y ∈ G 0, x * y = 1 ∧ y * x = 1)
    {l : List (ℤ × R)} (hl : ∀ p ∈ l, IsStep G N p) {i j : ℕ} (hij : i < j)
    (hj : j ≤ l.length) (hdeg : deg l i = deg l j) : seg l i j ∈ N := by
  refine block_mem hone hmul hW hNr hnil hloc ?_
    (fun p hp => hl p (List.mem_of_mem_take (List.mem_of_mem_drop hp))) ?_
  · intro h
    have hlen := congrArg List.length h
    rw [List.length_drop, List.length_take, min_eq_left hj] at hlen
    simp at hlen
    omega
  · have h := deg_eq_add l hij.le
    rw [hdeg] at h
    linarith

/-- Places of a list with the same partial sum of degrees give adjacent factors in `N`. -/
theorem exists_list_prod_eq_seg [Nontrivial R] (hone : (1 : R) ∈ G 0)
    (hmul : ∀ c d, ∀ x ∈ G c, ∀ y ∈ G d, x * y ∈ G (c + d))
    {W : ℕ} (hW : ∀ c : ℤ, (W : ℤ) < |c| → G c = ⊥)
    (hNr : ∀ n ∈ N, ∀ x ∈ G 0, n * x ∈ N)
    {ν : ℕ} (hnil : ∀ l : List R, l.length = ν → (∀ x ∈ l, x ∈ N) → l.prod = 0)
    (hloc : ∀ x ∈ G 0, x ∈ N ∨ ∃ y ∈ G 0, x * y = 1 ∧ y * x = 1)
    {l : List (ℤ × R)} (hl : ∀ p ∈ l, IsStep G N p) (v : ℤ) (T : Finset ℕ) :
    (∀ i ∈ T, i ≤ l.length ∧ deg l i = v) → ∀ lo hi, IsLeast (T : Set ℕ) lo →
      IsGreatest (T : Set ℕ) hi →
      ∃ ns : List R, ns.length + 1 = T.card ∧ (∀ x ∈ ns, x ∈ N) ∧ ns.prod = seg l lo hi := by
  induction T using Finset.induction_on_max with
  | empty =>
    intro _ lo hi hlo
    exact absurd hlo.1 (by simp)
  | insert a s hlt ih =>
    intro hT lo hi hlo hhi
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hhi' : hi = a := by
      apply le_antisymm
      · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hhi.1) with h | h
        · exact h.le
        · exact (hlt _ h).le
      · exact hhi.2 (by simp)
    subst hhi'
    rcases s.eq_empty_or_nonempty with rfl | hne
    · have hlo' : lo = hi := by simpa using hlo.1
      subst hlo'
      exact ⟨[], by simp, by simp, by simp [seg_self]⟩
    · have hs : ∀ i ∈ s, i ≤ l.length ∧ deg l i = v := fun i hi =>
        hT i (Finset.mem_insert_of_mem hi)
      have hlos : lo ∈ s := by
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hlo.1) with h | h
        · exfalso
          have h1 := hlo.2 (Finset.mem_coe.2 (Finset.mem_insert_of_mem (s.min'_mem hne)))
          have h2 := hlt _ (s.min'_mem hne)
          omega
        · exact h
      have hlo' : IsLeast (s : Set ℕ) lo :=
        ⟨hlos, fun i hi => hlo.2 (Finset.mem_coe.2 (Finset.mem_insert_of_mem hi))⟩
      obtain ⟨ns, hlen, hmem, hprod⟩ := ih hs lo (s.max' hne) hlo' (s.isGreatest_max' hne)
      have hmax := s.max'_mem hne
      have hhiT := hT hi (Finset.mem_insert_self _ _)
      refine ⟨ns ++ [seg l (s.max' hne) hi], ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem has, ← hlen]
        simp
      · intro x hx
        rcases List.mem_append.1 hx with h | h
        · exact hmem x h
        · rw [List.mem_singleton.1 h]
          exact seg_mem_of_deg_eq hone hmul hW hNr hnil hloc hl (hlt _ hmax) hhiT.1
            ((hs _ hmax).2.trans hhiT.2.symm)
      · rw [List.prod_append, List.prod_singleton, hprod]
        exact seg_mul l (hlo'.2 hmax) (hlt _ hmax).le hhiT.1

/-- A long product of steps vanishes. -/
theorem prod_eq_zero [Nontrivial R] (hone : (1 : R) ∈ G 0)
    (hmul : ∀ c d, ∀ x ∈ G c, ∀ y ∈ G d, x * y ∈ G (c + d))
    {W : ℕ} (hW : ∀ c : ℤ, (W : ℤ) < |c| → G c = ⊥)
    (hNr : ∀ n ∈ N, ∀ x ∈ G 0, n * x ∈ N)
    {ν : ℕ} (hnil : ∀ l : List R, l.length = ν → (∀ x ∈ l, x ∈ N) → l.prod = 0)
    (hloc : ∀ x ∈ G 0, x ∈ N ∨ ∃ y ∈ G 0, x * y = 1 ∧ y * x = 1)
    {l : List (ℤ × R)} (hl : ∀ p ∈ l, IsStep G N p) (hlen : (2 * W + 1) * ν ≤ l.length) :
    (l.map Prod.snd).prod = 0 := by
  by_contra hne
  have hl' : ∀ p ∈ l, p.2 ∈ G p.1 := fun p hp => (hl p hp).1
  have hdeg0 : deg l 0 = 0 := by simp [deg]
  -- the partial sums stay in the window
  have hwin : ∀ i ∈ Finset.range (l.length + 1), deg l i ∈ Finset.Icc (-(W : ℤ)) W := by
    intro i hi
    have hi' : i ≤ l.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [Finset.mem_Icc, ← abs_le]
    by_contra hlt
    have hmem := seg_mem hone hmul hl' (Nat.zero_le i)
    rw [hdeg0, sub_zero, hW _ (not_le.1 hlt)] at hmem
    have h0 : seg l 0 i = 0 := by simpa using hmem
    have h := seg_mul l (Nat.zero_le i) hi' le_rfl
    rw [h0, zero_mul, seg_zero_length] at h
    exact hne h.symm
  have hcard : (Finset.Icc (-(W : ℤ)) W).card * ν < (Finset.range (l.length + 1)).card := by
    rw [Int.card_Icc, Finset.card_range]
    have h : ((W : ℤ) + 1 - -(W : ℤ)).toNat = 2 * W + 1 := by omega
    rw [h]
    omega
  obtain ⟨v, -, hv⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hwin hcard
  set T := (Finset.range (l.length + 1)).filter fun i => deg l i = v with hTdef
  have hT : ∀ i ∈ T, i ≤ l.length ∧ deg l i = v := fun i hi => by
    rw [hTdef, Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨Nat.lt_succ_iff.1 hi.1, hi.2⟩
  have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨ns, hnslen, hnsmem, hnsprod⟩ := exists_list_prod_eq_seg hone hmul hW hNr hnil hloc hl v T
    hT (T.min' hTne) (T.max' hTne) (T.isLeast_min' hTne) (T.isGreatest_max' hTne)
  have hν : ν ≤ ns.length := by omega
  have hns0 : ns.prod = 0 := by
    rw [← List.take_append_drop ν ns, List.prod_append,
      hnil (ns.take ν) (by rw [List.length_take, min_eq_left hν])
        fun x hx => hnsmem x (List.mem_of_mem_take hx), zero_mul]
  have hlo := (hT _ (T.min'_mem hTne)).1
  have hhi := (hT _ (T.max'_mem hTne)).1
  have h1 := seg_mul l (Nat.zero_le _) (T.min'_le _ (T.max'_mem hTne)) hhi
  have h2 := seg_mul l (Nat.zero_le _) hhi le_rfl
  rw [← h1, ← hnsprod, hns0, mul_zero, zero_mul, seg_zero_length] at h2
  exact hne h2.symm

/-- The additive subgroup spanned by the products of `M` steps. -/
def wordSpan (G : ℤ → AddSubgroup R) (N : AddSubgroup R) (M : ℕ) : AddSubgroup R :=
  AddSubgroup.closure {r | ∃ l : List (ℤ × R), l.length = M ∧ (∀ p ∈ l, IsStep G N p) ∧
    (l.map Prod.snd).prod = r}

/-- The product of an element of `wordSpan G N a` and an element of `wordSpan G N b` lies in
`wordSpan G N (a + b)`. -/
theorem mul_mem_wordSpan {a b : ℕ} {x y : R} (hx : x ∈ wordSpan G N a)
    (hy : y ∈ wordSpan G N b) : x * y ∈ wordSpan G N (a + b) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l₁, hl₁, hs₁, rfl⟩ := hx
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨l₂, hl₂, hs₂, rfl⟩ := hy
      refine AddSubgroup.subset_closure ⟨l₁ ++ l₂, by simp [hl₁, hl₂], fun p hp => ?_, by simp⟩
      rcases List.mem_append.1 hp with h | h
      · exact hs₁ p h
      · exact hs₂ p h
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | neg y _ hy => rw [mul_neg]; exact neg_mem hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | neg x _ hx => rw [neg_mul]; exact neg_mem hx

/-- The `M`-th power of an element of `wordSpan G N 1` lies in `wordSpan G N M`. -/
theorem pow_mem_wordSpan {x : R} (hx : x ∈ wordSpan G N 1) (M : ℕ) :
    x ^ M ∈ wordSpan G N M := by
  induction M with
  | zero => exact AddSubgroup.subset_closure ⟨[], rfl, by simp, by simp⟩
  | succ M ih => rw [pow_succ]; exact mul_mem_wordSpan ih hx

/-- Under the hypotheses of `block_mem` on `G` and `N`, every element of `wordSpan G N 1` is
nilpotent. -/
theorem isNilpotent_of_mem_wordSpan [Nontrivial R] (hone : (1 : R) ∈ G 0)
    (hmul : ∀ c d, ∀ x ∈ G c, ∀ y ∈ G d, x * y ∈ G (c + d))
    {W : ℕ} (hW : ∀ c : ℤ, (W : ℤ) < |c| → G c = ⊥)
    (hNr : ∀ n ∈ N, ∀ x ∈ G 0, n * x ∈ N)
    {ν : ℕ} (hnil : ∀ l : List R, l.length = ν → (∀ x ∈ l, x ∈ N) → l.prod = 0)
    (hloc : ∀ x ∈ G 0, x ∈ N ∨ ∃ y ∈ G 0, x * y = 1 ∧ y * x = 1)
    {x : R} (hx : x ∈ wordSpan G N 1) : IsNilpotent x := by
  refine ⟨(2 * W + 1) * ν, ?_⟩
  have h := pow_mem_wordSpan hx ((2 * W + 1) * ν)
  have hbot : wordSpan G N ((2 * W + 1) * ν) = ⊥ := by
    rw [wordSpan, AddSubgroup.closure_eq_bot_iff]
    rintro r ⟨l, hlen, hl, rfl⟩
    exact prod_eq_zero hone hmul hW hNr hnil hloc hl hlen.ge
  rw [hbot] at h
  simpa using h

end BoundedFamily

open BoundedFamily in
/-- A nontrivial ring that is the sum of additive subgroups `G c`, `c : ℤ`, with `1 ∈ G 0`,
`G c * G d ⊆ G (c + d)` and `G c = 0` for `W < |c|`, is local as soon as `G 0` is local with
a nilpotent radical: there is an additive subgroup `N ⊆ G 0`, stable under multiplication by
`G 0` on both sides, such that the products of `ν` elements of `N` vanish and every element of
`G 0` lies in `N` or has an inverse in `G 0`. -/
theorem of_bounded_family {R : Type*} [Ring R] [Nontrivial R] (G : ℤ → AddSubgroup R)
    (hone : (1 : R) ∈ G 0) (hmul : ∀ c d, ∀ x ∈ G c, ∀ y ∈ G d, x * y ∈ G (c + d))
    (hsup : ∀ r : R, r ∈ ⨆ c, G c) (W : ℕ) (hW : ∀ c : ℤ, (W : ℤ) < |c| → G c = ⊥)
    (N : AddSubgroup R) (hN : N ≤ G 0) (hNr : ∀ n ∈ N, ∀ x ∈ G 0, n * x ∈ N)
    (ν : ℕ) (hnil : ∀ l : List R, l.length = ν → (∀ x ∈ l, x ∈ N) → l.prod = 0)
    (hloc : ∀ x ∈ G 0, x ∈ N ∨ ∃ y ∈ G 0, x * y = 1 ∧ y * x = 1) : IsLocalRing R := by
  have hN1 : N ≤ wordSpan G N 1 := fun x hx =>
    AddSubgroup.subset_closure ⟨[(0, x)], rfl, by simpa [IsStep] using ⟨hN hx, hx⟩, by simp⟩
  have hG1 : (⨆ c : {c : ℤ // c ≠ 0}, G c) ≤ wordSpan G N 1 := iSup_le fun c x hx =>
    AddSubgroup.subset_closure ⟨[((c : ℤ), x)], rfl, by simpa [IsStep] using ⟨hx, fun h => absurd h c.2⟩,
      by simp⟩
  have hdec : (⨆ c, G c) ≤ G 0 ⊔ ⨆ c : {c : ℤ // c ≠ 0}, G c := iSup_le fun c => by
    by_cases hc : c = 0
    · subst hc; exact le_sup_left
    · exact le_sup_of_le_right (le_iSup (fun c : {c : ℤ // c ≠ 0} => G c) ⟨c, hc⟩)
  refine of_isUnit_or_isUnit_one_sub_self fun r => ?_
  obtain ⟨r₀, hr₀, r', hr', rfl⟩ := AddSubgroup.mem_sup.1 (hdec (hsup r))
  rcases hloc r₀ hr₀ with h | ⟨u, hu, hu1, hu2⟩
  · right
    exact (isNilpotent_of_mem_wordSpan hone hmul hW hNr hnil hloc
      (add_mem (hN1 h) (hG1 hr'))).isUnit_one_sub
  · left
    have hur : u * r' ∈ ⨆ c : {c : ℤ // c ≠ 0}, G c := by
      refine AddSubgroup.iSup_induction (fun c : {c : ℤ // c ≠ 0} => G c)
        (C := fun x => u * x ∈ ⨆ c : {c : ℤ // c ≠ 0}, G c) hr' (fun c x hx => ?_) ?_ ?_
      · have h := hmul 0 c u hu x hx
        rw [zero_add] at h
        exact AddSubgroup.mem_iSup_of_mem c h
      · rw [mul_zero]; exact zero_mem _
      · intro x y hx hy
        rw [mul_add]; exact add_mem hx hy
    have h1 : IsUnit (1 + u * r') :=
      (isNilpotent_of_mem_wordSpan hone hmul hW hNr hnil hloc (hG1 hur)).isUnit_one_add
    have h2 : IsUnit r₀ := ⟨⟨r₀, u, hu1, hu2⟩, rfl⟩
    have h3 : r₀ + r' = r₀ * (1 + u * r') := by
      rw [mul_add, mul_one, ← mul_assoc, hu1, one_mul]
    rw [h3]
    exact h2.mul h1

end IsLocalRing
