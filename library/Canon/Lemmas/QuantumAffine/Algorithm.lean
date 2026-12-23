import Canon.Lemmas.QuantumAffine.Expansion
import Canon.QuantumGroup.QuantumAffineMonomialOrder
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.WellFoundedSet

/-!
# The expansion algorithm reproduces a character with one dominant monomial

At each node `j` an expansion `L j m` of every `j`-dominant monomial is given, the only one, and a
character `χ` decomposes at each node as a nonnegative combination of these expansions. If `χ` has
only one dominant monomial, of coefficient one, then every run of the algorithm started there
meets only admissible monomials, whatever is chosen among the monomials with no higher one left,
lasts at most as many steps as `χ` has monomials, and ends with `χ`.  Here `n` is lower than `m`
when they differ and `m` is `n` times a product of factors `A_{i,a}`.

## Main statements

* `QuantumGroup.QuantumAffine.IsAProductBelow.trans`: the order of monomials is transitive.
* `QuantumGroup.QuantumAffine.Special.invariant_of_reaches`: the invariant of the runs.
-/

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine.Algorithm (State start)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- For a Cartan matrix of finite type and `q` not a root of unity the order of monomials is
transitive. -/
theorem IsAProductBelow.trans (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {a b c : I × ℂˣ →₀ ℤ} (hab : IsAProductBelow C q a b) (hbc : IsAProductBelow C q b c) :
    IsAProductBelow C q a c := by
  obtain ⟨hne, β, hβ⟩ := hab
  obtain ⟨-, β', hβ'⟩ := hbc
  refine ⟨fun hac => ?_, β + β', by rw [aProduct_add, ← add_assoc, hβ, hβ']⟩
  have h0 : β + β' = 0 := aProduct_eq_zero hC hq (by
    rw [aProduct_add]
    rw [← hβ, ← hac, add_assoc] at hβ'
    exact add_eq_left.1 hβ')
  refine hne ?_
  rw [← hβ, (add_eq_zero.1 h0).1]
  simp [aProduct]

/-- What is asked of the character: it is supported on `supp`, decomposes at each node into the
expansions of monomials dominant there, and `top` is its only dominant monomial. -/
structure Special (C : CartanDatum I) (q : ℂˣ)
    (L : I → (I × ℂˣ →₀ ℤ) → (I × ℂˣ →₀ ℤ) →₀ ℕ) (top : I × ℂˣ →₀ ℤ)
    (χ : (I × ℂˣ →₀ ℤ) → ℕ) (supp : Finset (I × ℂˣ →₀ ℤ))
    (coeff : I → (I × ℂˣ →₀ ℤ) → ℕ) : Prop where
  /-- The order of monomials is transitive. -/
  below_trans : ∀ a b c,
    IsAProductBelow C q a b → IsAProductBelow C q b c → IsAProductBelow C q a c
  /-- The support of the character. -/
  mem_supp : ∀ n, n ∈ supp ↔ χ n ≠ 0
  /-- Every expansion is the given one. -/
  expansion_eq : ∀ j m L', IsSl2Expansion C q j m L' → L' = L j m
  /-- The highest monomial of an expansion has coefficient one. -/
  expansion_self : ∀ j m, IsDominantAt j m → L j m m = 1
  /-- The other monomials of an expansion are lower. -/
  expansion_lt : ∀ j m n, IsDominantAt j m → n ≠ m → L j m n ≠ 0 → IsAProductBelow C q n m
  /-- Expanded monomials are `j`-dominant. -/
  coeff_dom : ∀ j m, coeff j m ≠ 0 → IsDominantAt j m ∧ m ∈ supp
  /-- The decomposition at each node. -/
  decomposition : ∀ j n, χ n = ∑ m ∈ supp, coeff j m * L j m n
  /-- The top monomial has coefficient one. -/
  top_one : χ top = 1
  /-- No other monomial of the character is dominant. -/
  unique_dom : ∀ n ∈ supp, IsDominant n → n = top

namespace Special

variable {L : I → (I × ℂˣ →₀ ℤ) → (I × ℂˣ →₀ ℤ) →₀ ℕ} {top : I × ℂˣ →₀ ℤ}
  {χ : (I × ℂˣ →₀ ℤ) → ℕ} {supp : Finset (I × ℂˣ →₀ ℤ)} {coeff : I → (I × ℂˣ →₀ ℤ) → ℕ}
  (h : Special C q L top χ supp coeff)
include h

/-- A nonempty finite set of monomials has a highest element. -/
theorem exists_highest {A : Finset (I × ℂˣ →₀ ℤ)} (hA : A.Nonempty) :
    ∃ x ∈ A, ∀ y ∈ A, ¬ IsAProductBelow C q x y := by
  have : IsStrictOrder (I × ℂˣ →₀ ℤ) (fun a b => IsAProductBelow C q b a) :=
    { irrefl := fun _ ha => ha.1 rfl
      trans := fun a b c hab hbc => h.below_trans c b a hbc hab }
  obtain ⟨a, ha⟩ := hA
  obtain ⟨⟨x, hx⟩, -, hmax⟩ :=
    (A.finite_toSet.wellFoundedOn : (A : Set (I × ℂˣ →₀ ℤ)).WellFoundedOn
      fun a b => IsAProductBelow C q b a).has_min
      Set.univ ⟨⟨a, ha⟩, trivial⟩
  exact ⟨x, hx, fun y hy => hmax ⟨y, hy⟩ trivial⟩

open Classical in
/-- The value of the character at a monomial: its own coefficient plus the higher expansions. -/
theorem eq_add (j : I) (n : I × ℂˣ →₀ ℤ) :
    χ n = coeff j n + ∑ m ∈ supp with IsAProductBelow C q n m, coeff j m *
        L j m n := by
  rw [h.decomposition j n]
  by_cases hn : n ∈ supp
  · rw [← Finset.add_sum_erase _ _ hn]
    congr 1
    · by_cases h0 : coeff j n = 0
      · simp [h0]
      · rw [h.expansion_self j n (h.coeff_dom j n h0).1, mul_one]
    · refine (Finset.sum_subset (fun m hm => ?_) fun m hm hm' => ?_).symm
      · simp only [Finset.mem_filter] at hm
        exact Finset.mem_erase.mpr ⟨hm.2.1.symm, hm.1⟩
      · simp only [Finset.mem_filter, not_and] at hm'
        by_contra h0
        obtain ⟨hne, hms⟩ := Finset.mem_erase.mp hm
        exact hm' hms (h.expansion_lt j m n (h.coeff_dom j m (left_ne_zero_of_mul h0)).1 hne.symm
          (right_ne_zero_of_mul h0))
  · rw [(not_not.mp fun h0 => hn (h.coeff_dom j n h0).2 : coeff j n = 0), zero_add]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun m hm hm' => ?_).symm
    by_contra h0
    simp only [Finset.mem_filter, not_and] at hm'
    exact hm' hm (h.expansion_lt j m n (h.coeff_dom j m (left_ne_zero_of_mul h0)).1
      (fun he => hn (he ▸ hm)) (right_ne_zero_of_mul h0))

/-- A monomial other than the top one gets its whole coefficient from higher expansions at some
node. -/
theorem exists_full_node {n : I × ℂˣ →₀ ℤ} (hn : n ∈ supp) (hne : n ≠ top) :
    ∃ j, coeff j n = 0 := by
  by_contra hall
  push Not at hall
  exact hne (h.unique_dom n hn fun x => (h.coeff_dom x.1 n (hall x.1)).1 x.2)

/-- The invariant of the algorithm. -/
structure Invariant (h : Special C q L top χ supp coeff) (S : State I) : Prop where
  /-- Only monomials of the character are expanded. -/
  done_subset : S.done ⊆ supp
  /-- Expanded monomials have their final values. -/
  done_eq : ∀ n ∈ S.done, S.s n = χ n ∧ ∀ j, S.c j n = χ n
  /-- Colours of the other monomials come from the expansions made. -/
  colour : ∀ n ∉ S.done, ∀ j, S.c j n = ∑ m ∈ S.done, coeff j m * L j m n
  /-- Coefficients of the other monomials are the largest colours. -/
  coeff_eq : ∀ n ∉ S.done,
    S.s n = if n = top then 1 else Finset.univ.sup fun j => S.c j n
  /-- Expanded monomials are closed upwards. -/
  done_upper : ∀ n ∈ S.done, ∀ m ∈ supp, IsAProductBelow C q n m → m ∈ S.done

/-- Bookkeeping: the expansions made contribute at most the character. -/
theorem sum_done_le {D : Finset (I × ℂˣ →₀ ℤ)} (hD : D ⊆ supp) (j : I) (n : I × ℂˣ →₀ ℤ) :
    ∑ m ∈ D, coeff j m * L j m n ≤ χ n := by
  rw [h.decomposition j n]
  exact Finset.sum_le_sum_of_subset_of_nonneg hD fun _ _ _ => Nat.zero_le _

/-- The invariant forces coefficients to lie below the character. -/
theorem Invariant.le {S : State I} (hS : h.Invariant S) (n : I × ℂˣ →₀ ℤ) : S.s n ≤ χ n := by
  by_cases hn : n ∈ S.done
  · exact (hS.done_eq n hn).1.le
  · rw [hS.coeff_eq n hn]
    split_ifs with ht
    · rw [ht, h.top_one]
    · exact Finset.sup_le fun j _ => hS.colour n hn j ▸ h.sum_done_le hS.done_subset j n

/-- A monomial with nonzero coefficient belongs to the character. -/
theorem Invariant.mem_supp {S : State I} (hS : h.Invariant S) {n : I × ℂˣ →₀ ℤ}
    (hn : S.s n ≠ 0) : n ∈ supp :=
  (h.mem_supp n).mpr fun h0 => hn (Nat.le_zero.mp (h0 ▸ hS.le h n))

/-- With all higher monomials of the character expanded, a monomial of the character that has
not been expanded has the right coefficient and colours. -/
theorem Invariant.values {S : State I} (hS : h.Invariant S) {n : I × ℂˣ →₀ ℤ} (hn : n ∈ supp)
    (hnd : n ∉ S.done) (hup : ∀ m ∈ supp, IsAProductBelow C q n m → m ∈ S.done) :
    S.s n = χ n ∧ ∀ j, S.c j n + coeff j n = χ n := by
  classical
  have hc : ∀ j, S.c j n + coeff j n = χ n := fun j => by
    rw [hS.colour n hnd j, h.eq_add j n, add_comm]
    congr 1
    refine (Finset.sum_subset (fun m hm => ?_) fun m hm hm' => ?_).symm
    · simp only [Finset.mem_filter] at hm
      exact hup m hm.1 hm.2
    · simp only [Finset.mem_filter, not_and] at hm'
      by_contra h0
      exact hm' (hS.done_subset hm) (h.expansion_lt j m n
        (h.coeff_dom j m (left_ne_zero_of_mul h0)).1 (fun he => hnd (he ▸ hm))
        (right_ne_zero_of_mul h0))
  refine ⟨?_, hc⟩
  by_cases ht : n = top
  · rw [hS.coeff_eq n hnd, if_pos ht, ht, h.top_one]
  · refine le_antisymm (hS.le h n) ?_
    obtain ⟨j, hj⟩ := h.exists_full_node hn ht
    have := hc j
    rw [hj, add_zero] at this
    rw [hS.coeff_eq n hnd, if_neg ht, ← this]
    exact Finset.le_sup (f := fun j => S.c j n) (Finset.mem_univ j)

/-- When `m` is to be expanded, the monomials of the character above it have been expanded. -/
theorem Invariant.upper_done {S : State I} (hS : h.Invariant S) {m : I × ℂˣ →₀ ℤ}
    (hm : CanExpandAlong (IsAProductBelow C q) S m) : ∀ n ∈ supp, IsAProductBelow C q m n →
        n ∈ S.done := by
  classical
  intro n hn hlt
  by_contra hnd
  obtain ⟨x, hx, hmax⟩ := h.exists_highest (A := supp.filter fun x =>
    IsAProductBelow C q m x ∧ x ∉ S.done) ⟨n, Finset.mem_filter.mpr ⟨hn, hlt, hnd⟩⟩
  obtain ⟨hxs, hmx, hxd⟩ := Finset.mem_filter.mp hx
  have hval := (hS.values h hxs hxd fun y hy hxy => by
    by_contra hyd
    exact hmax y (Finset.mem_filter.mpr ⟨hy, h.below_trans m x y hmx hxy, hyd⟩) hxy).1
  exact hxd (hm.2.2 x hmx (hval ▸ (h.mem_supp x).mp hxs))

/-- A monomial to be expanded is admissible, and it is not dominant unless it is the first. -/
theorem Invariant.isAdmissibleAt {S : State I} (hS : h.Invariant S) {m : I × ℂˣ →₀ ℤ}
    (hm : CanExpandAlong (IsAProductBelow C q) S m) :
    S.IsAdmissibleAt m ∧ (m ≠ top → ¬ IsDominant m) := by
  have hms := hS.mem_supp h hm.2.1
  obtain ⟨hs, hc⟩ := hS.values h hms hm.1 (hS.upper_done h hm)
  refine ⟨fun j hj => ?_, fun hne hdom => hne (h.unique_dom m hms hdom)⟩
  have := hc j
  exact (h.coeff_dom j m (by omega)).1

/-- The start satisfies the invariant. -/
theorem invariant_start : h.Invariant (start top) where
  done_subset := Finset.empty_subset _
  done_eq := by simp [start]
  colour := by simp [start]
  coeff_eq n _ := by
    by_cases hn : n = top
    · simp [start, hn]
    · rw [if_neg hn]
      refine (Finsupp.single_eq_of_ne hn).trans
        (le_antisymm (Nat.zero_le _) (Finset.sup_le fun _ _ => le_rfl))
  done_upper := by simp [start]

/-- An expansion keeps the invariant. -/
theorem Invariant.expansion {S S' : State I} (hS : h.Invariant S) {m : I × ℂˣ →₀ ℤ}
    (hm : CanExpandAlong (IsAProductBelow C q) S m) (hS' : IsExpansion C q S m S') :
    h.Invariant S' ∧ S'.done = insert m S.done := by
  obtain ⟨-, -, L', hL', rfl⟩ := hS'
  refine ⟨?_, rfl⟩
  have hms := hS.mem_supp h hm.2.1
  have hup := hS.upper_done h hm
  obtain ⟨hs, hc⟩ := hS.values h hms hm.1 hup
  have hk : ∀ j, S.s m - S.c j m = coeff j m := fun j => by have := hc j; omega
  have hcol : ∀ n, n ≠ m → ∀ j, S.newColour L' m j n = S.c j n + coeff j m * L j m n := by
    intro n hn j
    rw [State.newColour, if_neg hn]
    by_cases hj : S.c j m < S.s m
    · rw [h.expansion_eq j m _ (hL' j hj), hk]
    · rw [← hk j, Nat.sub_eq_zero_of_le (not_lt.1 hj), zero_mul, zero_mul]
  have hzero : ∀ n ∈ S.done, ∀ j, coeff j m * L j m n = 0 := fun n hn j => by
    by_contra h0
    have hne : n ≠ m := fun he => hm.1 (he ▸ hn)
    exact hm.1 (hS.done_upper n hn m hms (h.expansion_lt j m n
      (h.coeff_dom j m (left_ne_zero_of_mul h0)).1 hne (right_ne_zero_of_mul h0)))
  refine ⟨Finset.insert_subset hms hS.done_subset, fun n hn => ?_, fun n hn j => ?_,
    fun n hn => ?_, fun n hn x hx hlt => ?_⟩
  · rcases Finset.mem_insert.mp hn with rfl | hn'
    · exact ⟨by simp [State.process, hs], fun j => by simp [State.process, State.newColour, hs]⟩
    · have hne : n ≠ m := fun he => hm.1 (he ▸ hn')
      obtain ⟨h1, h2⟩ := hS.done_eq n hn'
      have hcj : ∀ j, S.newColour L' m j n = χ n := fun j => by
        rw [hcol n hne, hzero n hn', add_zero, h2]
      refine ⟨?_, hcj⟩
      simp only [State.process, Finsupp.onFinset_apply, if_neg hne, h1, hcj]
      exact max_eq_left (Finset.sup_le fun _ _ => le_rfl)
  · simp only [State.process, Finset.mem_insert, not_or] at hn ⊢
    rw [hcol n hn.1, hS.colour n hn.2 j, Finset.sum_insert hm.1, add_comm]
  · simp only [State.process, Finsupp.onFinset_apply, Finset.mem_insert, not_or] at hn ⊢
    rw [if_neg hn.1, hS.coeff_eq n hn.2]
    split_ifs with ht
    · subst ht
      refine max_eq_left (Finset.sup_le fun j _ => ?_)
      rw [hcol n hn.1, hS.colour n hn.2, add_comm, ← Finset.sum_insert (f := fun x =>
        coeff j x * L j x n) hm.1]
      exact h.top_one ▸ h.sum_done_le (Finset.insert_subset hms hS.done_subset) j n
    · refine max_eq_right (Finset.sup_mono_fun fun j _ => ?_)
      rw [hcol n hn.1]
      exact Nat.le_add_right _ _
  · simp only [State.process, Finset.mem_insert] at hn ⊢
    rcases hn with rfl | hn'
    · exact Or.inr (hup x hx hlt)
    · exact Or.inr (hS.done_upper n hn' x hx hlt)

/-- Every state that is reached satisfies the invariant and has expanded one monomial per step. -/
theorem invariant_of_reaches {S : State I} {k : ℕ} (hr : ReachesAlong C q (IsAProductBelow C q) top S k) :
    h.Invariant S ∧ S.done.card = k := by
  induction hr with
  | start => exact ⟨h.invariant_start, rfl⟩
  | step _ hm hexp ih =>
    obtain ⟨hinv, hdone⟩ := ih.1.expansion h hm hexp
    exact ⟨hinv, by rw [hdone, Finset.card_insert_of_notMem hm.1, ih.2]⟩

/-- Every run has at most as many steps as the character has monomials. -/
theorem steps_le {S : State I} {k : ℕ} (hr : ReachesAlong C q (IsAProductBelow C q) top S k) : k ≤ supp.card :=
  (h.invariant_of_reaches hr).2 ▸ Finset.card_le_card (h.invariant_of_reaches hr).1.done_subset

/-- When every monomial that occurs has been expanded, the output is the character. -/
theorem eq_of_terminal {S : State I} {k : ℕ} (hr : ReachesAlong C q (IsAProductBelow C q) top S k)
    (hfin : ∀ n, S.s n ≠ 0 → n ∈ S.done) (n : I × ℂˣ →₀ ℤ) : S.s n = χ n := by
  classical
  obtain ⟨hS, -⟩ := h.invariant_of_reaches hr
  by_cases hn : n ∈ S.done
  · exact (hS.done_eq n hn).1
  · by_cases h0 : χ n = 0
    · exact le_antisymm (hS.le h n) (h0 ▸ Nat.zero_le _)
    · obtain ⟨x, hx, hmax⟩ := h.exists_highest (A := supp.filter fun x => x ∉ S.done)
        ⟨n, Finset.mem_filter.mpr ⟨(h.mem_supp n).mpr h0, hn⟩⟩
      obtain ⟨hxs, hxd⟩ := Finset.mem_filter.mp hx
      have hval := (hS.values h hxs hxd fun y hy hxy => by
        by_contra hyd
        exact hmax y (Finset.mem_filter.mpr ⟨hy, hyd⟩) hxy).1
      exact absurd (hfin x (hval ▸ (h.mem_supp x).mp hxs)) hxd

/-- While a monomial that occurs has not been expanded, some monomial is to be expanded. -/
theorem exists_canExpand {S : State I} {k : ℕ} (hr : ReachesAlong C q (IsAProductBelow C q) top S k)
    {n : I × ℂˣ →₀ ℤ} (hn : S.s n ≠ 0) (hnd : n ∉ S.done) : ∃ m, CanExpandAlong (IsAProductBelow C q) S m := by
  classical
  obtain ⟨hS, -⟩ := h.invariant_of_reaches hr
  obtain ⟨x, hx, hmax⟩ := h.exists_highest (A := supp.filter fun x => S.s x ≠ 0 ∧ x ∉ S.done)
    ⟨n, Finset.mem_filter.mpr ⟨hS.mem_supp h hn, hn, hnd⟩⟩
  obtain ⟨-, hx0, hxd⟩ := Finset.mem_filter.mp hx
  refine ⟨x, hxd, hx0, fun y hlt hy0 => ?_⟩
  by_contra hyd
  exact hmax y (Finset.mem_filter.mpr ⟨hS.mem_supp h hy0, hy0, hyd⟩) hlt

end Special

end QuantumGroup.QuantumAffine
