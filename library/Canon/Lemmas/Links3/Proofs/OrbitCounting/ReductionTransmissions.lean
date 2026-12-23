/-
Moving interval pairings down by a sequence of official transmissions.
-/
import Canon.Lemmas.Links3.Proofs.OrbitCounting.IntervalPairings
import Canon.Lemmas.NormalSurfaces.OrbitCount.Transmission
import Canon.Published3.OrbitCounting.Modification
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ring

/-!
# Transmissions in a system of pairings

The reduction of a system of interval pairings moves all pairings down by one of them.  In the
official algorithm this is a sequence of transmissions, trimmings and deletions.

## Main results

* `Published3.Links.ReductionTransmissions.leads_pull_all`
-/

open Published3.OrbitCounting NormalSurfaces.OrbitCount Relation

namespace Published3.Links.ReductionTransmissions

open IntervalPairings

/-! ### Pairings of the numbers from one on -/

/-- The pairing of the next numbers. -/
def raise (g : IntervalPairing) : IntervalPairing :=
  ⟨g.low + 1, g.high + 1, g.width, g.reversing, add_le_add_left g.low_le_high 1⟩

/-- The pairing of the next numbers for given intervals. -/
theorem raise_between (x y : ℤ) (w : ℕ) (r : Bool) :
    raise (.between x y w r) = .between (x + 1) (y + 1) w r := by
  ext1 <;> simp [raise, IntervalPairing.between, min_add_add_right, max_add_add_right]

/-- Transmission commutes with passing to the next numbers. -/
theorem raise_transmit (g h : IntervalPairing) :
    raise (g.transmit h) = (raise g).transmit (raise h) := by
  rw [IntervalPairing.transmit, raise_between, IntervalPairing.transmit]
  cases h : g.reversing <;>
    simp only [raise, h, if_true, Bool.false_eq_true, if_false] <;> congr 1 <;> ring

/-- Trimming commutes with passing to the next numbers. -/
theorem raise_trim (g : IntervalPairing) : raise g.trim = (raise g).trim := by
  rw [IntervalPairing.trim, raise_between, IntervalPairing.trim]
  have e : g.high + 1 + g.width - (g.low + 1) = g.high + g.width - g.low := by ring
  simp only [raise, e]
  congr 1
  ring

/-- The range of the pairing of the next numbers. -/
theorem mem_range_raise {g : IntervalPairing} {x : ℤ} : x ∈ (raise g).range ↔ x - 1 ∈ g.range := by
  simp only [raise, IntervalPairing.range, Finset.mem_Ico]
  omega

/-- Ranges are contained in one another as before. -/
theorem range_raise_subset {g h : IntervalPairing} :
    (raise h).range ⊆ (raise g).range ↔ h.range ⊆ g.range := by
  refine ⟨fun H x hx => ?_, fun H x hx => mem_range_raise.2 (H (mem_range_raise.1 hx))⟩
  have := mem_range_raise.1 (H (mem_range_raise.2 (by rwa [add_sub_cancel_right] : x + 1 - 1 ∈ _)))
  rwa [add_sub_cancel_right] at this

/-- The official pairing of `p` when the point `i` is the number `i + 1`. -/
def pairing (p : Pairing) : IntervalPairing :=
  .between (p.low + 1) (p.high + 1) p.width p.rev

/-- The pairing from one on is the pairing of the next numbers. -/
theorem raise_official (p : Pairing) : raise (official p) = pairing p :=
  raise_between ..

/-- The official pairing of a pairing in normal form. -/
theorem pairing_eq {p : Pairing} (hp : p.IsNormal) :
    pairing p = ⟨p.low + 1, p.high + 1, p.width, p.rev, by have := hp.low_lt_high; omega⟩ := by
  have := hp.low_lt_high
  ext1 <;> simp [pairing, IntervalPairing.between, this.le]

/-! ### Sequences of modifications -/

variable {M : Type*} [AddCommGroup M] {S : PairingSystem M} {L L' : Multiset IntervalPairing}

/-- A pairing of numbers from `1` to `N`. -/
def Fits (N : ℕ) (g : IntervalPairing) : Prop :=
  g.width = 0 ∨ 1 ≤ g.low ∧ g.high + g.width ≤ N + 1

/-- The pairings that a system of `N` numbers may have. -/
theorem fits_iff {N : ℕ} {g : IntervalPairing} :
    Fits N g ↔ g.domain ⊆ Finset.Icc 1 (N : ℤ) ∧ g.range ⊆ Finset.Icc 1 (N : ℤ) := by
  have h := g.low_le_high
  simp only [Finset.subset_iff, IntervalPairing.domain, IntervalPairing.range, Finset.mem_Ico,
    Finset.mem_Icc, Fits]
  constructor
  · intro h1
    constructor <;> intro x hx <;> omega
  · rintro ⟨h1, h2⟩
    by_cases hw : g.width = 0
    · exact Or.inl hw
    · have h3 := @h1 g.low (by omega)
      have h4 := @h2 (g.high + g.width - 1) (by omega)
      omega

/-- Official modifications without recorded weights lead from `S` to `T`. -/
def Reaches (S T : PairingSystem M) : Prop :=
  ∀ R : Multiset M, ReflTransGen (fun a b : PairingSystem M × Multiset M =>
    ∃ m R, Modification.Transforms a.1 b.1 R m ∧ b.2 = a.2 + R) (S, R) (T, R)

/-- Official modifications lead from `S` to a system with the same numbers and weights and the
pairings `L`. -/
def Leads (S : PairingSystem M) (L : Multiset IntervalPairing) : Prop :=
  ∃ T : PairingSystem M, T.size = S.size ∧ T.weight = S.weight ∧ T.pairings = L ∧
    Reaches S T

/-- No modification at all. -/
theorem Leads.refl (hS : S.pairings = L) : Leads S L :=
  ⟨S, rfl, rfl, hS, fun _ => .refl⟩

/-- Modifications one after the other. -/
theorem Leads.trans (h : Leads S L)
    (h' : ∀ T : PairingSystem M, T.size = S.size → T.pairings = L → Leads T L') : Leads S L' := by
  obtain ⟨T, h1, h2, h3, h4⟩ := h
  obtain ⟨U, h5, h6, h7, h8⟩ := h' T h1 h3
  exact ⟨U, h5.trans h1, h6.trans h2, h7, fun R => (h4 R).trans (h8 R)⟩

/-- One modification. -/
theorem Leads.single (hL : ∀ g ∈ L, Fits S.size g) (m : Modification)
    (hm : ∀ T : PairingSystem M, T.size = S.size → T.weight = S.weight → T.pairings = L →
      Modification.Transforms S T 0 m) : Leads S L :=
  ⟨⟨S.size, L, S.weight, fun g hg => (fits_iff.1 (hL g hg)).1,
    fun g hg => (fits_iff.1 (hL g hg)).2⟩, rfl, rfl, rfl,
    fun R => .single ⟨m, 0, hm _ rfl rfl rfl, (add_zero R).symm⟩⟩

omit [AddCommGroup M] in
/-- The pairings of a system pair its numbers. -/
theorem fits_of_mem {g : IntervalPairing} (hg : g ∈ S.pairings) : Fits S.size g :=
  fits_iff.2 ⟨S.domain_subset g hg, S.range_subset g hg⟩

/-- A transmitted pairing stays inside the numbers. -/
theorem Fits.transmit {N : ℕ} {g h : IntervalPairing} (hg : Fits N g) (hh : Fits N h)
    (hr : h.range ⊆ g.range) : Fits N (g.transmit h) := by
  by_cases hw : h.width = 0
  · exact Or.inl hw
  have h1 := (Finset.Ico_subset_Ico_iff (by omega)).1 hr
  have h2 := g.low_le_high
  have h3 := h.low_le_high
  simp only [Fits, IntervalPairing.transmit, IntervalPairing.between] at *
  split_ifs <;> omega

/-- One transmission. -/
theorem leads_transmit {g h : IntervalPairing} (hS : S.pairings = g ::ₘ h ::ₘ L)
    (hr : h.range ⊆ g.range) : Leads S (g ::ₘ g.transmit h ::ₘ L) := by
  have hg : Fits S.size g := fits_of_mem (by simp [hS])
  have hh : Fits S.size h := fits_of_mem (by simp [hS])
  refine .single (fun k hk => ?_) (.transmission g h) fun T h1 h2 h3 => ⟨?_, hr, ?_, h1, ?_, rfl⟩
  · rw [Multiset.mem_cons, Multiset.mem_cons] at hk
    rcases hk with rfl | rfl | hk
    · exact hg
    · exact hg.transmit hh hr
    · exact fits_of_mem (by simp [hS, hk])
  · rw [hS]
    simp
  · rw [h3, hS, Multiset.cons_swap g h, Multiset.erase_cons_head, Multiset.cons_swap]
  · simp [h2]

/-- Repeated transmissions. -/
theorem leads_iterate {g : IntervalPairing} (n : ℕ) {h : IntervalPairing} {S : PairingSystem M}
    (hS : S.pairings = g ::ₘ h ::ₘ L) (hr : ∀ m < n, (g.transmit^[m] h).range ⊆ g.range) :
    Leads S (g ::ₘ g.transmit^[n] h ::ₘ L) := by
  induction n generalizing h S with
  | zero => exact .refl hS
  | succ n ih =>
    exact (leads_transmit hS (hr 0 n.succ_pos)).trans fun T _ hT =>
      ih hT fun m hm => hr (m + 1) (Nat.succ_lt_succ hm)

/-- The trimming of a pairing that reverses the order and meets itself. -/
theorem leads_trimmed {h : IntervalPairing} (hS : S.pairings = h ::ₘ L) :
    Leads S (trimmed h ::ₘ L) := by
  rw [trimmed]
  split_ifs with h1
  · have hh : Fits S.size h := fits_of_mem (by simp [hS])
    have h2 := h.low_le_high
    refine .single (fun k hk => ?_) (.trimming h) fun T h3 h4 h5 =>
      ⟨by simp [hS], h1.1, ?_, ?_, h3, ?_, rfl⟩
    · rw [Multiset.mem_cons] at hk
      rcases hk with rfl | hk
      · simp only [Fits, IntervalPairing.trim, IntervalPairing.between] at *
        omega
      · exact fits_of_mem (by simp [hS, hk])
    · rw [Finset.not_disjoint_iff]
      exact ⟨h.high, Finset.mem_Ico.2 ⟨h2, h1.2⟩, Finset.mem_Ico.2 (by omega)⟩
    · rw [h5, hS, Multiset.erase_cons_head]
    · simp [h4]
  · exact .refl hS

/-- A trimmed pairing that reverses the order does not meet itself. -/
theorem low_add_width_trimmed {h : IntervalPairing} (hr : (trimmed h).reversing = true) :
    (trimmed h).low + (trimmed h).width ≤ (trimmed h).high := by
  have := h.low_le_high
  revert hr
  rw [trimmed]
  split_ifs with h1
  · intro
    simp only [IntervalPairing.trim, IntervalPairing.between]
    omega
  · intro hr
    exact not_lt.1 fun h2 => h1 ⟨hr, h2⟩

/-- The deletion of a trimmed pairing that moves nothing. -/
theorem leads_kept {h : IntervalPairing} (hS : S.pairings = trimmed h ::ₘ L) :
    Leads S (((kept (trimmed h)).toList : Multiset IntervalPairing) + L) := by
  rw [kept]
  split_ifs with h1
  · refine .single (fun k hk => ?_) (.deletion (trimmed h)) fun T h3 h4 h5 =>
      ⟨by simp [hS], ?_, ?_, h3, ?_, rfl⟩
    · exact fits_of_mem (by simpa [hS] using Or.inr hk)
    · intro x hx
      have h6 := Finset.mem_Ico.1 hx
      have h7 := low_add_width_trimmed (h := h)
      rw [IntervalPairing.map]
      split_ifs with h8
      · have := h7 h8
        omega
      · omega
    · rw [h5, hS, Multiset.erase_cons_head]
      simp
    · simp [h4]
  · exact .refl (by simpa using hS)

/-- Trimming where it is possible commutes with passing to the next numbers. -/
theorem trimmed_raise (h : IntervalPairing) : trimmed (raise h) = raise (trimmed h) := by
  rw [trimmed, trimmed]
  have e : (raise h).reversing = true ∧ (raise h).high < (raise h).low + (raise h).width ↔
      h.reversing = true ∧ h.high < h.low + h.width :=
    and_congr_right' (by simp only [raise]; omega)
  split_ifs with h1 h2 h2
  · exact (raise_trim h).symm
  · exact absurd (e.1 h1) h2
  · exact absurd (e.2 h2) h1
  · rfl

/-- Leaving out pairings that move nothing commutes with passing to the next numbers. -/
theorem kept_raise (h : IntervalPairing) : kept (raise h) = (kept h).map raise := by
  rw [kept, kept]
  have e : (raise h).low = (raise h).high ∨ (raise h).width = 0 ↔ h.low = h.high ∨ h.width = 0 :=
    or_congr_left (by simp only [raise]; omega)
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (e.1 h1) h2
  · exact absurd (e.2 h2) h1
  · rfl

/-- Repeated transmission commutes with passing to the next numbers. -/
theorem iterate_raise (g h : IntervalPairing) (n : ℕ) :
    (raise g).transmit^[n] (raise h) = raise (g.transmit^[n] h) :=
  (Function.Semiconj.iterate_right (fun h => raise_transmit g h) n h).symm

/-- A pairing is moved down. -/
theorem leads_pull {g p : Pairing} (hg : g.IsNormal) (hp : p.IsNormal) (ht : p.top ≤ g.top)
    (hS : S.pairings = pairing g ::ₘ pairing p ::ₘ L) :
    Leads S (pairing g ::ₘ (((g.transmit p).1.toList.map pairing : Multiset _) + L)) := by
  by_cases hr : (official p).range ⊆ (official g).range
  · obtain ⟨n, hn, e⟩ := exists_transmit_eq hg hp hr
    have h1 := leads_iterate (L := L) n (h := pairing p) hS fun m hm => by
      rw [← raise_official, ← raise_official, iterate_raise, range_raise_subset]
      exact (hn m hm.le).2 hm
    refine h1.trans fun T _ hT => ?_
    rw [Multiset.cons_swap] at hT
    refine (leads_trimmed hT).trans fun U _ hU => ?_
    refine (leads_kept hU).trans fun V _ hV => .refl ?_
    rw [hV, Multiset.add_cons, ← raise_official g, ← raise_official p, iterate_raise, trimmed_raise,
      kept_raise, ← e]
    cases (g.transmit p).1 with
    | none => simp
    | some q => simp [raise_official]
  · rw [Pairing.transmit, if_neg]
    · exact .refl (by simpa using hS)
    · intro h1
      refine hr (Finset.Ico_subset_Ico ?_ ?_)
      · rw [official_eq hg.low_lt_high.le, official_eq hp.low_lt_high.le]
        exact Int.ofNat_le.2 h1
      · rw [official_eq hg.low_lt_high.le, official_eq hp.low_lt_high.le]
        exact Int.ofNat_le.2 ht

/-- All other pairings are moved down. -/
theorem leads_pull_all {g : Pairing} (hg : g.IsNormal) (ps : List Pairing)
    (hp : ∀ p ∈ ps, p.IsNormal ∧ p.top ≤ g.top) {S : PairingSystem M}
    {L : Multiset IntervalPairing}
    (hS : S.pairings = pairing g ::ₘ ((ps.map pairing : Multiset _) + L)) :
    Leads S (pairing g ::ₘ
      ((((ps.map g.transmit).filterMap Prod.fst).map pairing : Multiset _) + L)) := by
  induction ps generalizing S L with
  | nil => exact .refl hS
  | cons p ps ih =>
    obtain ⟨hp1, hp⟩ := List.forall_mem_cons.1 hp
    refine (leads_pull (L := (ps.map pairing : Multiset _) + L) hg hp1.1 hp1.2
      (by rw [hS, List.map_cons, ← Multiset.cons_coe, Multiset.cons_add])).trans fun T _ hT => ?_
    have := ih hp (S := T) (L := ((g.transmit p).1.toList.map pairing : Multiset _) + L)
      (by rw [hT, add_left_comm])
    convert this using 2
    rw [← add_assoc, List.map_cons, List.filterMap_cons]
    cases (g.transmit p).1 with
    | none => simp
    | some q =>
      dsimp only [Option.toList_some]
      rw [List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, add_comm {pairing q}]
      rfl

end Published3.Links.ReductionTransmissions
