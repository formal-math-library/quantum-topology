import Canon.Lemmas.Links3.Proofs.OrbitCounting.IntervalPairings
import Canon.Lemmas.NormalSurfaces.OrbitCount.Progress
import Canon.Published3.OrbitCounting.Cycle

/-!
# The cycles that count orbits

The bound on the number of cycles is proved for families of pairings of natural numbers with a
parity.  If no two of the pairings can be merged, a cycle of such a family consists of the official
transmissions and truncation, followed by the trimming of all pairings, and none of them is lost.

## Main results

* `Published3.Links.OrbitCycles.exists_isTransmitted`: all possible transmissions.
* `Published3.Links.OrbitCycles.exists_isCycleEnd_iff`: the cycles.
-/

open Finset Published3.OrbitCounting Published3.Links.IntervalPairings NormalSurfaces.OrbitCount

namespace Published3.Links.OrbitCycles

/-- The result of all possible transmissions is unique. -/
theorem isTransmitted_unique {g h k l : IntervalPairing} (hk : IsTransmitted g h k)
    (hl : IsTransmitted g h l) : k = l := by
  obtain ⟨hk, hk'⟩ := hk
  induction hk using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨hl, -⟩ := hl
    rcases hl.cases_head with h | ⟨c, h, -⟩
    · exact h
    · exact absurd h.1 hk'
  | head h1 _ ih =>
    refine ih ⟨?_, hl.2⟩
    rcases hl.1.cases_head with h | ⟨c, h, h2⟩
    · exact absurd (h ▸ h1.1) hl.2
    · rwa [h1.2, ← h.2]

theorem official_low_le {p : Pairing} (hp : p.IsNormal) : p.low ≤ p.high :=
  hp.low_lt_high.le

/-- A pairing in normal form is neither trimmed nor left out. -/
theorem kept_trimmed_official {p : Pairing} (hp : p.IsNormal) :
    kept (trimmed (official p)) = some (official p) := by
  have h := hp.2
  have h1 := hp.low_lt_high
  rw [trimmed, if_neg, kept_official h1.le, if_neg]
  · rintro (h2 | h2)
    · exact h1.ne h2
    · exact hp.1.ne' h2
  · rw [official_eq h1.le]
    rintro ⟨h2, h3⟩
    dsimp only at h2 h3
    rw [h2, if_pos rfl] at h
    omega

/-- Trimming keeps the end of the range. -/
theorem top_of_kept {h k : IntervalPairing} (hk : kept (trimmed h) = some k) :
    k.high + k.width = h.high + h.width ∧ 0 < k.width ∧ 0 < h.width := by
  have := h.low_le_high
  rw [kept] at hk
  split_ifs at hk with h1
  obtain rfl := Option.some.inj hk
  push Not at h1
  rw [trimmed] at h1 ⊢
  split_ifs at h1 ⊢ with h2
  · simp only [IntervalPairing.trim, IntervalPairing.between] at h1 ⊢
    omega
  · exact ⟨rfl, Nat.pos_of_ne_zero h1.2, Nat.pos_of_ne_zero h1.2⟩

/-- A pairing is moved down by all possible official transmissions.  The result is then trimmed, and
it is left out if it moves nothing. -/
theorem exists_isTransmitted {g p : Pairing} (hg : g.IsNormal) (hp : p.IsNormal)
    (ht : p.top ≤ g.top) : ∃ r, IsTransmitted (official g) (official p) r ∧
      (g.transmit p).1.map official = kept (trimmed r) := by
  by_cases h : (official p).range ⊆ (official g).range
  · obtain ⟨n, hn, e⟩ := exists_transmit_eq hg hp h
    refine ⟨_, ⟨?_, fun h1 => ((hn n le_rfl).1 h1).false⟩, e⟩
    have key : ∀ m ≤ n, Relation.ReflTransGen
        (fun a b => a.range ⊆ (official g).range ∧ b = (official g).transmit a) (official p)
        ((official g).transmit^[m] (official p)) := by
      intro m
      induction m with
      | zero => exact fun _ => .refl
      | succ m ih =>
        intro hm
        refine (ih (by omega)).tail ⟨(hn m (by omega)).2 (by omega), ?_⟩
        rw [Function.iterate_succ_apply']
    exact key n le_rfl
  · refine ⟨official p, ⟨.refl, h⟩, ?_⟩
    rw [Pairing.transmit_eq_self, Option.map_some, kept_trimmed_official hp]
    by_contra h1
    refine h ?_
    rw [official_eq (official_low_le hg), official, range_between_subset hp.1]
    have := hp.low_lt_high
    simp only [Pairing.top] at ht
    dsimp only
    omega

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

theorem map_univ_eq_cons (f : ι → α) (j : ι) :
    univ.val.map f = f j ::ₘ (univ.val.erase j).map f := by
  rw [← Multiset.map_cons f, Multiset.cons_erase (mem_univ_val j)]

theorem mem_erase_univ {i j : ι} : i ∈ (univ : Finset ι).val.erase j ↔ i ≠ j := by
  rw [← erase_val, mem_val, mem_erase, and_iff_left (mem_univ i)]

/-- The greatest number that the ranges reach is the one before their greatest end. -/
theorem isGreatest_iff {j : ι} {r : ι → IntervalPairing} {q : ι → Pairing}
    (hq : ∀ i ≠ j, kept (trimmed (r i)) = some (official (q i)) ∧ (q i).low ≤ (q i).high) {n : ℕ} :
    ((∃ h ∈ (univ.val.erase j).map r, (n : ℤ) - 1 ∈ h.range) ∧
      ∀ h ∈ (univ.val.erase j).map r, ∀ x ∈ h.range, x ≤ (n : ℤ) - 1) ↔
      (∀ i, i ≠ j → (q i).top ≤ n) ∧ ∃ i, i ≠ j ∧ (q i).top = n := by
  have key : ∀ i ≠ j, (r i).high + (r i).width = (q i).top ∧ 0 < (r i).width := fun i hi => by
    have h1 := top_of_kept (hq i hi).1
    rw [official_eq (hq i hi).2] at h1
    exact ⟨by rw [← h1.1]; simp [Pairing.top], h1.2.2⟩
  simp only [Multiset.mem_map, mem_erase_univ, exists_exists_and_eq_and, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, IntervalPairing.range, mem_Ico]
  constructor
  · rintro ⟨⟨i, hi, h1⟩, h2⟩
    have h3 : ∀ i, i ≠ j → (q i).top ≤ n := fun i hi => by
      have := key i hi
      have := h2 i hi ((q i).top - 1)
      omega
    have := key i hi
    have := h3 i hi
    exact ⟨h3, i, hi, by omega⟩
  · rintro ⟨h1, i, hi, h2⟩
    have := key i hi
    refine ⟨⟨i, hi, by omega⟩, fun i hi x _ h4 => ?_⟩
    have := key i hi
    have := h1 i hi
    omega

/-- A reversal in normal form has disjoint intervals. -/
theorem disjoint_of_isNormal {p : Pairing} (hp : p.IsNormal) (h : (official p).reversing = true) :
    Disjoint (official p).domain (official p).range := by
  rw [official_eq (official_low_le hp)] at h ⊢
  have h1 := hp.low_add_width_le h
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  simp only [IntervalPairing.domain, IntervalPairing.range, mem_Ico] at hx hx'
  omega

omit [DecidableEq ι] in
/-- If no two of the pairings `p` can be merged, then the cycles that start with them are the
official transmissions and truncations, followed by trimming, that lose no pairing. -/
theorem exists_isCycleEnd_iff {N : ℕ} {p : ι → Pairing} (hp : ∀ i, (p i).IsNormal ∧ (p i).top ≤ N)
    (hm : ∀ i j, i ≠ j → (p j).canMerge (p i) = false) (Q : Multiset IntervalPairing) :
    (∃ q j, NormalSurfaces.OrbitCount.IsCycle N p q j ∧
        univ.val.map (fun i => official (q i)) = Q) ↔
      ∃ R, OrbitCounting.IsCycleEnd (univ.val.map fun i => official (p i)) R ∧
        Multiset.card R = Fintype.card ι ∧ R.map (fun h => kept (trimmed h)) = Q.map some := by
  classical
  have ep : ∀ i, official (p i) = _ := fun i => official_eq (official_low_le (hp i).1)
  have hmax : ∀ j, (∀ h ∈ univ.val.map fun i => official (p i),
      h.high + h.width < (official (p j)).high + (official (p j)).width ∨
        h.high + h.width = (official (p j)).high + (official (p j)).width ∧
          h.width ≤ (official (p j)).width) ↔
      (∀ i, (p i).top ≤ (p j).top) ∧ ∀ i, (p i).top = (p j).top → (p i).width ≤ (p j).width := by
    intro j
    simp only [Multiset.mem_map, mem_univ_val, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, ep, Pairing.top, ← forall_and]
    refine forall_congr' fun i => ?_
    omega
  constructor
  · rintro ⟨q, j, h, rfl⟩
    choose r hr using fun i => exists_isTransmitted (hp j).1 (hp i).1 (h.top_le i)
    have hn : ∀ i ≠ j, (q i).IsNormal := fun i hi =>
      (Pairing.transmit_bounds (hp j).1 (hp i).1 (h.top_le i) (h.moved i hi)).1
    have hq : ∀ i ≠ j, kept (trimmed (r i)) = some (official (q i)) ∧ (q i).low ≤ (q i).high :=
      fun i hi => ⟨by rw [← (hr i).2, h.moved i hi, Option.map_some], official_low_le (hn i hi)⟩
    obtain ⟨n, hn1, hn2, hn3⟩ := h.cut
    have hj := cut_eq (official_low_le (hp j).1) hn1
    rw [hn2, Option.map_some] at hj
    split_ifs at hj with h1
    have h2 := (isGreatest_iff hq).2 hn3
    refine ⟨(official (p j)).truncate (n - 1) ::ₘ (univ.val.erase j).map r,
      ⟨official (p j), Multiset.mem_map_of_mem _ (mem_univ_val j),
        (hmax j).2 ⟨h.top_le, h.width_le⟩, (hp j).1.1, ?_, disjoint_of_isNormal (hp j).1, _, ?_,
        .inl ⟨n - 1, h2.1, h2.2, ?_, rfl⟩⟩, ?_, ?_⟩
    · rw [ep]
      exact Int.ofNat_lt.2 (hp j).1.low_lt_high
    · rw [map_univ_eq_cons _ j, Multiset.erase_cons_head, Multiset.rel_map]
      exact Multiset.rel_refl_of_refl_on fun i _ => (hr i).1
    · rw [ep]
      dsimp only
      omega
    · rw [Multiset.card_cons, Multiset.card_map, ← Multiset.card_cons,
        Multiset.cons_erase (mem_univ_val j)]
      rfl
    · rw [map_univ_eq_cons _ j, Multiset.map_cons, Multiset.map_cons, ← Option.some.inj hj,
        kept_trimmed_official (Pairing.cut_bounds (hp j).1 hn1 hn2).1, Multiset.map_map,
        Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun i hi => (hq i (mem_erase_univ.1 hi)).1
  · rintro ⟨R, ⟨g, hg, h1, -, -, -, S, h2, ⟨m, h3, h4, h5, rfl⟩ | ⟨-, rfl⟩⟩, hc, hQ⟩
    swap
    · rw [← Multiset.card_eq_card_of_rel h2, Multiset.card_erase_of_mem hg, Multiset.card_map] at hc
      exact absurd hc (Nat.pred_lt (Multiset.card_pos_iff_exists_mem.2
        ⟨_, (Multiset.mem_map.1 hg).choose_spec.1⟩).ne').ne
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hg
    obtain ⟨htop, hwidth⟩ := (hmax j).1 h1
    choose r hr using fun i => exists_isTransmitted (hp j).1 (hp i).1 (htop i)
    obtain rfl : (univ.val.erase j).map r = S := by
      rw [map_univ_eq_cons _ j, Multiset.erase_cons_head, Multiset.rel_map_left] at h2
      exact Multiset.rel_eq.1 (Multiset.rel_map_left.2
        (h2.mono fun i _ k _ hk => isTransmitted_unique (hr i).1 hk))
    have hsome : ∀ h ∈ (official (p j)).truncate m ::ₘ (univ.val.erase j).map r,
        ∃ k, kept (trimmed h) = some k := fun h hh => by
      obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 (hQ ▸ Multiset.mem_map_of_mem _ hh)
      exact ⟨k, hk.symm⟩
    have hex : ∀ i, ∃ k, i ≠ j → ((p j).transmit (p i)).1 = some k := fun i => by
      by_cases hi : i = j
      · exact ⟨p j, fun h => absurd hi h⟩
      · obtain ⟨k, hk⟩ := hsome (r i) (Multiset.mem_cons_of_mem
          (Multiset.mem_map_of_mem r (mem_erase_univ.2 hi)))
        rw [← (hr i).2, Option.map_eq_some_iff] at hk
        exact ⟨hk.choose, fun _ => hk.choose_spec.1⟩
    choose q hq using hex
    have hn : ∀ i ≠ j, (q i).IsNormal := fun i hi =>
      (Pairing.transmit_bounds (hp j).1 (hp i).1 (htop i) (hq i hi)).1
    have hq' : ∀ i ≠ j, kept (trimmed (r i)) = some (official (q i)) ∧ (q i).low ≤ (q i).high :=
      fun i hi => ⟨by rw [← (hr i).2, hq i hi, Option.map_some], official_low_le (hn i hi)⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n - 1 := ⟨(m + 1).toNat, by
      rw [ep] at h5
      dsimp only at h5
      omega⟩
    obtain ⟨h6, i, hi, h7⟩ := (isGreatest_iff hq').1 ⟨h3, h4⟩
    have h8 : n ≤ (p j).top := h7 ▸
      (Pairing.transmit_bounds (hp j).1 (hp i).1 (htop i) (hq i hi)).2.2.2.1.trans (htop i)
    have hcut := cut_eq (official_low_le (hp j).1) h8
    rw [if_neg (by rw [ep] at h5; dsimp only at h5; omega), Option.map_eq_some_iff] at hcut
    obtain ⟨k, hk, hk'⟩ := hcut
    refine ⟨Function.update q j k, j, ⟨hp, htop, hwidth, fun i hi => hm i j hi, fun i hi => ?_,
      n, h8, ?_, fun i hi => ?_, i, hi, ?_⟩, ?_⟩
    · rw [Function.update_of_ne hi, hq i hi]
    · rw [Function.update_self, hk]
    · rw [Function.update_of_ne hi]
      exact h6 i hi
    · rw [Function.update_of_ne hi, h7]
    · refine Multiset.map_injective (Option.some_injective _) ?_
      rw [← hQ, map_univ_eq_cons _ j, Multiset.map_cons, Multiset.map_cons, Function.update_self,
        ← hk', kept_trimmed_official (Pairing.cut_bounds (hp j).1 h8 hk).1, Multiset.map_map,
        Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun i hi => ?_
      have hi := mem_erase_univ.1 hi
      rw [Function.comp_apply, Function.comp_apply, (hq' i hi).1, Function.update_of_ne hi]

end Published3.Links.OrbitCycles
