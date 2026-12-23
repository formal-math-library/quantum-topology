/-
The steps of the reduction of interval pairings are official modifications.
-/
import Canon.Lemmas.Links3.Proofs.OrbitCounting.ReductionTruncations
import Canon.Lemmas.NormalSurfaces.OrbitCount.Sound

/-!
# The steps of the reduction of interval pairings

The orbits of a system of interval pairings are counted by a reduction whose steps are defined on
lists of jumps and carry parities.  Without the parities these steps are official modifications:
a merger of periodic pairings, a contraction, or transmissions followed by truncations.  The
reduction also merges pairings that overlap sufficiently and are not both periodic.

## Main results

* `Published3.Links.ReductionSteps.mergeStep_transforms`
* `Published3.Links.ReductionSteps.staticStep_transforms`
* `Published3.Links.ReductionSteps.leadStep_transforms`
* `Published3.Links.ReductionSteps.step_transforms`
-/

open Published3.OrbitCounting NormalSurfaces.OrbitCount Relation

namespace Published3.Links.ReductionSteps

open ReductionTransmissions ReductionTruncations

variable {M : Type*} [AddCommGroup M]

/-- A pairing of the points below `N` is a pairing of numbers from `1` to `N`. -/
theorem fits_pairing {p : Pairing} (hp : p.IsNormal) {N : ℕ} (h : p.top ≤ N) :
    Fits N (pairing p) := by
  rw [pairing_eq hp]
  unfold Pairing.top at h
  exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- The official system of a valid state: the point `i` is the number `i + 1`. -/
def system (s : State M) (hs : s.IsValid) : PairingSystem M where
  size := s.bound
  pairings := s.pairings.map pairing
  weight x := valueAt s.weight (x - 1).toNat
  domain_subset g hg := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hg)
    exact (fits_iff.1 (fits_pairing (hs.1 p hp).1 (hs.1 p hp).2)).1
  range_subset g hg := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hg)
    exact (fits_iff.1 (fits_pairing (hs.1 p hp).1 (hs.1 p hp).2)).2

/-- The merged pairing is the official one. -/
theorem pairing_merge {p q : Pairing} (hp : p.IsNormal) (hq : q.IsNormal) :
    pairing (p.merge q).1 = (pairing p).merge (pairing q) := by
  have h1 := hp.low_lt_high
  have h2 := hq.low_lt_high
  have h3 : Int.gcd (p.high + 1 - (p.low + 1)) (q.high + 1 - (q.low + 1)) =
      Nat.gcd p.shift q.shift := by
    rw [← Int.gcd_natCast_natCast]
    unfold Pairing.shift
    congr 1 <;> omega
  rw [pairing_eq hp, pairing_eq hq, IntervalPairing.merge]
  simp only [h3, pairing, Pairing.merge, Pairing.top]
  congr 1 <;> omega

/-- **The merger** of two periodic pairings is the official one. -/
theorem mergeStep_transforms {s : State M} (hs : s.IsValid) {p q : Pairing}
    (h : (p, q) ∈ s.mergeable) (hp : (pairing p).IsPeriodic) (hq : (pairing q).IsPeriodic) :
    Modification.Transforms (system s hs)
      (system (s.mergeStep p q) (State.mergeStep_spec hs h).1) 0
      (.merger (pairing p) (pairing q)) := by
  have h' := h
  simp only [State.mergeable, List.mem_flatMap, List.mem_map, List.mem_filter,
    Prod.mk.injEq] at h'
  obtain ⟨p', hp', q', ⟨hq', hm⟩, rfl, rfl⟩ := h'
  obtain ⟨-, -, ho⟩ := Pairing.canMerge_iff.1 hm
  have hpn := (hs.1 p' hp').1
  have hqn := (hs.1 q' (List.mem_of_mem_erase hq')).1
  have hL : (system s hs).pairings = pairing p' ::ₘ pairing q' ::ₘ
      (((s.pairings.erase p').erase q').map pairing : Multiset _) := by
    rw [Multiset.cons_coe, Multiset.cons_coe]
    exact Multiset.coe_eq_coe.2 (((List.perm_cons_erase hp').trans
      ((List.perm_cons_erase hq').cons p')).map pairing)
  have h1 := hpn.low_lt_high
  have h2 := hqn.low_lt_high
  refine ⟨?_, hp, hq, ?_, ?_, ?_, ?_, rfl, fun _ _ => rfl, rfl⟩
  · rw [hL]
    exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.zero_le _))
  · rw [pairing_eq hpn]
    dsimp only
    omega
  · rw [pairing_eq hqn]
    dsimp only
    omega
  · rw [pairing_eq hpn, pairing_eq hqn]
    unfold Pairing.shift Pairing.top at ho
    dsimp only
    omega
  · rw [hL, Multiset.erase_cons_head, Multiset.erase_cons_head, ← pairing_merge hpn hqn]
    rfl

/-- The weights of the finished orbits. -/
def recorded (s : State M) : Multiset M :=
  (expand s.found).map Prod.fst

/-- The values agree where there is no jump between. -/
theorem valueAt_eq_of_clear {A : Type*} [AddCommGroup A] {J : List (ℕ × A)} {b i : ℕ} (hbi : b ≤ i)
    (h : ∀ c ∈ J.map Prod.fst, ¬(b < c ∧ c ≤ i)) : valueAt J i = valueAt J b := by
  unfold valueAt
  congr 2
  exact List.filter_congr fun j hj => decide_eq_decide.2
    ⟨fun h1 => not_lt.1 fun h2 => h _ (List.mem_map_of_mem hj) ⟨h2, h1⟩, fun h1 => h1.trans hbi⟩

/-- **The points above all pairings** are removed by the official contraction. -/
theorem staticStep_transforms {s : State M} (hs : s.IsValid) {e : ℕ}
    (he : ∀ p ∈ s.pairings, p.top ≤ e) (he' : e ≤ s.bound) :
    ∃ R, Modification.Transforms (system s hs)
        (system (s.staticStep e) (State.staticStep_spec hs he he').1) R
        (.contraction e (s.bound - e)) ∧
      recorded (s.staticStep e) = recorded s + R := by
  refine ⟨_, ⟨le_rfl, Nat.add_sub_cancel' he', ?_, ?_, ?_, rfl⟩, ?_⟩
  · intro g hg x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hg)
    have h1 := fits_iff.1 (fits_pairing (hs.1 p hp).1 (he p hp))
    exact Or.inl (Finset.mem_Icc.1 (Finset.union_subset h1.1 h1.2 hx)).2
  · refine (Multiset.map_id' (system s hs).pairings).symm.trans (Multiset.map_congr rfl ?_)
    intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hg)
    have h1 := (hs.1 p hp).1.low_lt_high
    have h2 := (hs.1 p hp).1.1
    have h3 := he p hp
    unfold Pairing.top at h3
    rw [pairing_eq (hs.1 p hp).1]
    dsimp only
    rw [if_pos (by omega), if_pos (by omega)]
    ext1 <;> simp [IntervalPairing.between, h1.le]
  · intro x hx
    have h1 : 1 ≤ x ∧ x ≤ e := Finset.mem_Icc.1 hx
    exact (valueAt_filter_lt s.weight (by omega)).trans (if_pos h1.2).symm
  · have := State.expand_cuts (e := e) (N := s.bound)
      (fun i => (valueAt s.weight i, decide (0 < valueAt s.mark i)))
      (s.weight.map Prod.fst ++ s.mark.map Prod.fst) fun b i hbi hclear => by
        rw [valueAt_eq_of_clear hbi fun c hc => hclear c (List.mem_append_left _ hc),
          valueAt_eq_of_clear hbi fun c hc => hclear c (List.mem_append_right _ hc)]
    have h1 : expand (s.staticStep e).found = expand s.found + (Finset.Ico e s.bound).val.map
        fun i => (valueAt s.weight i, decide (0 < valueAt s.mark i)) := by
      rw [← this, expand, expand, expand, ← List.sum_append, ← List.map_append]
      rfl
    have h2 : Finset.Ioc (e : ℤ) (e + (s.bound - e : ℕ)) =
        (Finset.Ico e s.bound).map (Nat.castEmbedding.trans (addRightEmbedding 1)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_Ico, Function.Embedding.trans_apply,
        Nat.castEmbedding_apply, addRightEmbedding_apply]
      exact ⟨fun h => ⟨(x - 1).toNat, by omega, by omega⟩, by rintro ⟨i, hi, rfl⟩; omega⟩
    rw [recorded, h1, Multiset.map_add, recorded, Multiset.map_map, h2, Finset.map_val,
      Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun i _ => ?_
    simp [system]

/-- A contraction that removes no numbers. -/
theorem contraction_zero {S T : PairingSystem M} (h : T.size = S.size)
    (h' : T.pairings = S.pairings) (hw : ∀ x ∈ Finset.Icc 1 (T.size : ℤ), T.weight x = S.weight x) :
    Modification.Transforms S T 0 (.contraction 0 0) := by
  refine ⟨Nat.zero_le _, h, fun _ _ x _ => ?_, ?_, fun x hx => ?_, by simp⟩
  · simpa using le_or_gt x 0
  · rw [h']
    refine (Multiset.map_id' _).symm.trans (Multiset.map_congr rfl fun g _ => ?_)
    ext1 <;> simp [IntervalPairing.between, g.low_le_high]
  · simp [hw x hx]

/-- The cut pairing is the truncated one. -/
theorem pairing_cut {g q : Pairing} (hg : g.IsNormal) {e : ℕ} (he : g.high ≤ e) (he' : e ≤ g.top)
    (hq : q ∈ g.cut e) : pairing q = (pairing g).truncate e := by
  rw [truncate_pairing hg he he']
  rw [Pairing.cut] at hq
  by_cases h1 : e ≤ g.high
  · simp [h1] at hq
  · rw [if_neg h1] at hq
    obtain rfl := Option.some.inj hq
    rw [pairing]
    dsimp only
    congr 1
    split_ifs <;> omega

/-- **The reduction by a leading pairing** is a sequence of official modifications: the other
pairings are transmitted as often as possible, trimmed and deleted if they move nothing, and the
leading pairing is truncated. -/
theorem leadStep_transforms {s : State M} (hs : s.IsValid) {g : Pairing} (hg : g ∈ s.pairings)
    (hgt : g.top = s.bound) (R : Multiset M) :
    ReflTransGen (fun a b : PairingSystem M × Multiset M =>
        ∃ m R, Modification.Transforms a.1 b.1 R m ∧ b.2 = a.2 + R)
      (system s hs, R) (system (s.leadStep g) (State.leadStep_spec hs hg hgt).1, R) := by
  have hgn := (hs.1 g hg).1
  have hps : ∀ p ∈ s.pairings.erase g, p.IsNormal ∧ p.top ≤ g.top := fun p hp =>
    hgt ▸ hs.1 p (List.mem_of_mem_erase hp)
  obtain ⟨T, hT1, hT2, hT3, hT4⟩ := leads_pull_all (S := system s hs) (L := 0) hgn
    (s.pairings.erase g) hps (by
      rw [add_zero, Multiset.cons_coe]
      exact Multiset.coe_eq_coe.2 ((List.perm_cons_erase hg).map pairing))
  rw [add_zero] at hT3
  set ps := ((s.pairings.erase g).map (Pairing.transmit g)).filterMap Prod.fst with hps'
  set e := max g.high (State.maxTop ps) with he
  have hv : ∀ q ∈ ps, q.IsNormal ∧ q.top ≤ g.top := by
    intro q hq
    simp only [hps', List.mem_filterMap, List.mem_map] at hq
    obtain ⟨_, ⟨p, hp, rfl⟩, hpq⟩ := hq
    exact (Pairing.transmit_spec hgn (hps p hp).1 (hps p hp).2).1 q hpq
  have h1 : g.high ≤ e := le_max_left _ _
  have h2 : e ≤ g.top :=
    max_le (Nat.le_add_right _ _) (State.maxTop_le_iff.2 fun q hq => (hv q hq).2)
  obtain ⟨U, hU1, hU2, hU3, hU4⟩ := exists_truncate (S := T) hgn (hT1.trans hgt.symm) hT3
    (g.top - e) h1 (Nat.add_sub_cancel' h2) (by
      intro h hh x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hh)
      have := (State.maxTop_le_iff.1 (le_refl (State.maxTop ps)) p hp).trans (le_max_right g.high _)
      exact (Finset.mem_Icc.1 ((fits_iff.1 (fits_pairing (hv p hp).1 this)).2 hx)).2)
  have hw : ∀ x ∈ Finset.Icc 1 (e : ℤ), valueAt (fold g e s.weight) (x - 1).toNat = U.weight x := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ : ∃ q < e, (q + 1 : ℤ) = x :=
      ⟨(x - 1).toNat, by have := Finset.mem_Icc.1 hx; omega, by have := Finset.mem_Icc.1 hx; omega⟩
    rw [hU3 q hq, hT2, add_sub_cancel_right, Int.toNat_natCast, valueAt_fold hgn h1 h2 hq]
    simp [system]
  refine ((hT4 R).trans (hU4 R)).tail ?_
  rcases hc : g.cut e with _ | q
  · refine ⟨.deletion ((pairing g).truncate e), 0, ⟨?_, ?_, ?_, hU1.symm, hw, rfl⟩,
      (add_zero R).symm⟩
    · simp [hU2]
    · rw [Pairing.cut] at hc
      have h3 : e ≤ g.high := by
        by_contra h3
        simp [h3] at hc
      intro x hx
      rw [truncate_pairing hgn h1 h2] at hx
      have := Finset.mem_Ico.1 hx
      simp only [IntervalPairing.between] at this
      omega
    · rw [hU2, Multiset.erase_cons_head]
      simp only [system, State.leadStep, ← hps', ← he, hc]
      rfl
  · refine ⟨.contraction 0 0, 0, contraction_zero hU1.symm ?_ hw, (add_zero R).symm⟩
    rw [hU2, ← pairing_cut hgn h1 h2 hc]
    simp only [system, State.leadStep, ← hps', ← he, hc]
    rfl

/-- **A step of the reduction** is a sequence of official modifications that records the weights of
the orbits found, unless it merges two pairings that are not both periodic. -/
theorem step_transforms {s : State M} (hs : s.IsValid)
    (hp : ∀ r ∈ s.mergeable.head?, (pairing r.1).IsPeriodic ∧ (pairing r.2).IsPeriodic) :
    ReflTransGen (fun a b : PairingSystem M × Multiset M =>
        ∃ m R, Modification.Transforms a.1 b.1 R m ∧ b.2 = a.2 + R)
      (system s hs, recorded s) (system s.step (State.step_spec hs).1, recorded s.step) := by
  generalize (State.step_spec hs).1 = hv
  revert hv
  unfold State.step
  split
  · rename_i r hr
    intro
    exact .single ⟨_, 0, mergeStep_transforms hs (List.mem_of_mem_head? hr) (hp r hr).1 (hp r hr).2,
      (add_zero _).symm⟩
  · split
    · rename_i h
      intro
      obtain ⟨R, h1, h2⟩ := staticStep_transforms hs (State.maxTop_le_iff.1 le_rfl) h.le
      exact .single ⟨_, R, h1, h2⟩
    · split
      · rename_i g hg
        intro
        obtain ⟨h1, h2, -⟩ := State.leader_eq_some hg
        exact leadStep_transforms hs h1 h2 _
      · intro
        exact .refl

/-- Pairings that are not both periodic can be merged as well. -/
theorem exists_canMerge_not_isPeriodic :
    ∃ p q : Pairing, p.IsNormal ∧ q.IsNormal ∧ p.canMerge q = true ∧ ¬(pairing p).IsPeriodic :=
  ⟨⟨0, 5, 3, false, false⟩, ⟨0, 2, 6, false, false⟩, by unfold Pairing.IsNormal; decide⟩

end Published3.Links.ReductionSteps
