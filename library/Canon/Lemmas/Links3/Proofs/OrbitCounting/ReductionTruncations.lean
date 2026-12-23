/-
Cutting an interval pairing by a sequence of official truncations.
-/
import Canon.Lemmas.Links3.Proofs.OrbitCounting.ReductionTransmissions
import Canon.Lemmas.NormalSurfaces.OrbitCount.Fold

/-!
# Truncations of a system of pairings

The reduction of a system of interval pairings cuts off the last points if only one pairing meets
them, and folds their weights onto other points.  In the official algorithm this is a sequence of
truncations.

## Main results

* `Published3.Links.ReductionTruncations.exists_truncate`
-/

open Published3.OrbitCounting NormalSurfaces.OrbitCount Relation

namespace Published3.Links.ReductionTruncations

open ReductionTransmissions

variable {M : Type*} [AddCommGroup M] {S : PairingSystem M} {L : Multiset IntervalPairing}

/-- The truncated pairing. -/
theorem truncate_pairing {g : Pairing} (hg : g.IsNormal) {n : ℕ} (hn : g.high ≤ n)
    (hn' : n ≤ g.top) : (pairing g).truncate n =
      .between (if g.rev then g.low + 1 + (g.top - n) else g.low + 1) (g.high + 1) (n - g.high)
        g.rev := by
  have h1 := hg.low_lt_high
  have h2 : min g.width ((n : ℤ) + 1 - (g.high + 1)).toNat = n - g.high := by
    unfold Pairing.top at hn'
    omega
  rw [pairing_eq hg, IntervalPairing.truncate]
  simp only [h2]
  congr 1
  unfold Pairing.top at *
  split_ifs <;> omega

/-- A point that is folded below `k` is folded below `k + 1` first. -/
theorem foldTo_succ {g : Pairing} (hg : g.IsNormal) {k i : ℕ} (hk : g.high ≤ k) (hk' : k < g.top)
    (hi : i < g.top) : (g.foldTo k i).1 =
      if (g.foldTo (k + 1) i).1 = k then (g.foldTo k k).1 else (g.foldTo (k + 1) i).1 := by
  have h1 := hg.low_lt_high
  rcases lt_trichotomy i k with h | rfl | h
  · simp [Pairing.foldTo, h, Nat.lt_succ_of_lt h, h.ne]
  · simp [Pairing.foldTo]
  · have h2 : ¬ i < k + 1 := by omega
    cases hr : g.rev
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt h
      have ht : g.shift ≤ k := by
        unfold Pairing.shift
        omega
      have e1 : k + a + 1 - k = a + 1 := by omega
      have e2 : k + a + 1 - (k + 1) = a := by omega
      have h3 := Nat.div_mul_le_self a g.shift
      simp only [Pairing.foldTo, hr, h.not_gt, h2, if_false, Nat.lt_irrefl, Bool.false_eq_true, e1,
        e2, Nat.succ_div, Nat.sub_self, Nat.zero_div]
      split_ifs with h4 h5 h5
      · have h6 := Nat.div_mul_cancel h4
        rw [Nat.succ_div, if_pos h4] at h6
        simp only [Nat.add_mul] at *
        omega
      · have h6 := Nat.div_mul_cancel h4
        rw [Nat.succ_div, if_pos h4] at h6
        omega
      · refine absurd ⟨a / g.shift + 1, ?_⟩ h4
        rw [Nat.mul_comm]
        simp only [Nat.add_mul] at *
        omega
      · rfl
    · have h3 := hg.low_add_width_le hr
      simp only [Pairing.foldTo, hr, h.not_gt, h2, if_false, if_true, Nat.lt_irrefl]
      rw [if_neg]
      unfold Pairing.top at *
      omega

/-- A pairing whose range ends at `e` is a pairing of numbers from `1` to `e`. -/
theorem fits_of_range_le {N e : ℕ} {h : IntervalPairing} (hh : Fits N h)
    (hr : ∀ x ∈ h.range, x ≤ e) : Fits e h := by
  by_cases hw : h.width = 0
  · exact Or.inl hw
  · have := hr (h.high + h.width - 1) (Finset.mem_Ico.2 (by omega))
    unfold Fits at *
    omega

/-- A pairing truncated at `e` is a pairing of numbers from `1` to `e`. -/
theorem fits_truncate {g : Pairing} (hg : g.IsNormal) {e : ℕ} (he : g.high ≤ e)
    (he' : e ≤ g.top) : Fits e ((pairing g).truncate e) := by
  have h1 := hg.low_lt_high
  rw [truncate_pairing hg he he']
  cases hr : g.rev
  · simp only [Fits, IntervalPairing.between, Bool.false_eq_true, if_false]
    omega
  · have h2 := hg.low_add_width_le hr
    unfold Pairing.top at *
    simp only [Fits, IntervalPairing.between, if_true]
    omega

/-- The number whose partner is removed. -/
theorem truncate_partner {g : Pairing} (hg : g.IsNormal) {e : ℕ} (he : g.high ≤ e)
    (he' : e < g.top) (q : ℕ) : ((q + 1 : ℤ) ∈ ((pairing g).truncate (e + 1 : ℕ)).domain ∧
      e < ((pairing g).truncate (e + 1 : ℕ)).map (q + 1) ↔ q = (g.foldTo e e).1) ∧
    (q = (g.foldTo e e).1 → ((pairing g).truncate (e + 1 : ℕ)).map (q + 1) = e + 1) := by
  have h1 := hg.low_lt_high
  rw [truncate_pairing hg (he.trans e.le_succ) he']
  cases hr : g.rev
  · simp only [IntervalPairing.domain, IntervalPairing.map, IntervalPairing.between, Pairing.foldTo,
      hr, Bool.false_eq_true, if_false, Nat.lt_irrefl, Finset.mem_Ico, Pairing.shift, Nat.sub_self,
      Nat.zero_div]
    omega
  · have h2 := hg.low_add_width_le hr
    unfold Pairing.top at *
    simp only [IntervalPairing.domain, IntervalPairing.map, IntervalPairing.between, Pairing.foldTo,
      hr, if_true, if_false, Nat.lt_irrefl, Finset.mem_Ico, Pairing.top]
    omega

/-- Two truncations one after the other are one. -/
theorem truncate_truncate {g : Pairing} (hg : g.IsNormal) {e : ℕ} (he : g.high ≤ e)
    (he' : e < g.top) :
    ((pairing g).truncate (e + 1 : ℕ)).truncate e = (pairing g).truncate e := by
  have h1 := hg.low_lt_high
  have h2 : min (e + 1 - g.high) ((e : ℤ) + 1 - (g.high + 1)).toNat = e - g.high := by omega
  rw [truncate_pairing hg he he'.le, truncate_pairing hg (he.trans e.le_succ) he']
  cases hr : g.rev
  · have h3 : max ((g.low : ℤ) + 1) (g.high + 1) = g.high + 1 := by omega
    simp only [IntervalPairing.truncate, IntervalPairing.between, Bool.false_eq_true, if_false, h3,
      h2]
    congr 1 <;> omega
  · have h3 := hg.low_add_width_le hr
    unfold Pairing.top at *
    have h4 : max ((g.low : ℤ) + 1 + ((g.high + g.width : ℕ) - (e + 1 : ℕ))) (g.high + 1) =
      g.high + 1 := by omega
    simp only [IntervalPairing.truncate, IntervalPairing.between, if_true, h4, h2]
    congr 1 <;> omega

/-- The range of the truncated pairing ends where it should, and the domain is below it. -/
theorem truncate_intervals {g : Pairing} (hg : g.IsNormal) {e : ℕ} (he : g.high ≤ e)
    (he' : e < g.top) :
    ((pairing g).truncate (e + 1 : ℕ)).range = Finset.Ioc (g.high : ℤ) (e + 1) ∧
      ∀ x ∈ ((pairing g).truncate (e + 1 : ℕ)).domain, x ≤ e := by
  have h1 := hg.low_lt_high
  rw [truncate_pairing hg (he.trans e.le_succ) he', Finset.ext_iff]
  simp only [IntervalPairing.range, IntervalPairing.domain, IntervalPairing.between, Finset.mem_Ico,
    Finset.mem_Ioc]
  cases hr : g.rev
  · simp only [Bool.false_eq_true, if_false]
    constructor <;> intros <;> omega
  · have h2 := hg.low_add_width_le hr
    unfold Pairing.top at *
    simp only [if_true]
    constructor <;> intros <;> omega

/-- The truncations that remove the numbers above `e` one after the other. -/
theorem exists_truncate {g : Pairing} (hg : g.IsNormal) (hS : S.size = g.top)
    (hS' : S.pairings = pairing g ::ₘ L) (d : ℕ) {e : ℕ} (he : g.high ≤ e) (hd : e + d = g.top)
    (hL : ∀ h ∈ L, ∀ x ∈ h.range, x ≤ e) :
    ∃ T : PairingSystem M, T.size = e ∧ T.pairings = (pairing g).truncate e ::ₘ L ∧
      (∀ q < e, T.weight (q + 1) =
        ∑ i ∈ Finset.range g.top with (g.foldTo e i).1 = q, S.weight (i + 1)) ∧
      Reaches S T := by
  have h1 := hg.low_lt_high
  induction d generalizing e with
  | zero =>
    obtain rfl : e = g.top := hd
    refine ⟨S, hS, ?_, fun q hq => ?_, fun R => .refl⟩
    · rw [hS', truncate_pairing hg he le_rfl]
      congr 1
      rw [pairing]
      congr 1
      · simp
      · simp [Pairing.top]
    · rw [Finset.sum_filter, Finset.sum_eq_single q]
      · simp [Pairing.foldTo, hq]
      · intro i hi hiq
        rw [if_neg]
        simpa [Pairing.foldTo, Finset.mem_range.1 hi] using hiq
      · intro h
        exact absurd (Finset.mem_range.2 hq) h
  | succ d ih =>
    obtain ⟨T, hT, hT', hw, hR⟩ := ih (e := e + 1) (by omega) (by omega)
      fun h hh x hx => (hL h hh x hx).trans (by simp)
    have h2 := truncate_pairing hg (n := e + 1) (by omega) (by omega)
    have h3 := truncate_pairing hg (n := e) (by omega) (by omega)
    have h2 := truncate_partner hg he (show e < g.top by omega)
    have h3 := truncate_intervals hg he (show e < g.top by omega)
    have h4 := truncate_truncate hg he (by omega)
    set G := (pairing g).truncate (e + 1 : ℕ) with hG
    have hU : ∀ h ∈ (pairing g).truncate e ::ₘ L, Fits e h := by
      intro h hh
      rcases Multiset.mem_cons.1 hh with rfl | hh
      · exact fits_truncate hg he (by omega)
      · exact fits_of_range_le (fits_of_mem (S := T) (by simp [hT', hh])) (hL h hh)
    let U : PairingSystem M := {
      size := e
      pairings := (pairing g).truncate e ::ₘ L
      weight := fun x => if x ∈ G.domain ∧ e < G.map x then T.weight x + T.weight (G.map x)
        else T.weight x
      domain_subset := fun h hh => (fits_iff.1 (hU h hh)).1
      range_subset := fun h hh => (fits_iff.1 (hU h hh)).2 }
    refine ⟨U, rfl, rfl, fun q hq => ?_, fun R => (hR R).tail
      ⟨.truncation G, 0, ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, rfl⟩, (add_zero R).symm⟩⟩
    · have h5 : U.weight (q + 1) = if q = (g.foldTo e e).1 then
          T.weight (q + 1) + T.weight (e + 1) else T.weight (q + 1) := by
        simp only [U, (h2 q).1]
        split_ifs with h
        · rw [(h2 q).2 h]
        · rfl
      have h6 := fun i hi => foldTo_succ (i := i) hg he (by omega) (Finset.mem_range.1 hi)
      rw [h5, hw q (hq.trans e.lt_succ_self), hw e e.lt_succ_self, Finset.sum_filter,
        Finset.sum_filter, Finset.sum_filter]
      split_ifs with h
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [h6 i hi]
        by_cases h7 : (g.foldTo (e + 1) i).1 = e
        · simp [h7, ← h, hq.ne']
        · simp [h7]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [h6 i hi]
        by_cases h7 : (g.foldTo (e + 1) i).1 = e
        · simp [h7, Ne.symm h, hq.ne']
        · simp [h7]
    · simp [hT']
    · simp [U, hT]
    · rw [h3.1, hT]
      exact Finset.Ioc_subset_Ioc (Int.ofNat_le.2 he) (by simp)
    · exact h3.2
    · simpa [hT'] using hL
    · simp [U, hT', h4]

end Published3.Links.ReductionTruncations
