import Canon.Lemmas.NormalSurfaces.OrbitCount.Basic
import Canon.Published3.OrbitCounting.IntervalPairing

/-!
# Pairings of intervals with a parity

The orbits of a system of interval pairings are counted with pairings of natural numbers that carry
a parity.  Without the parity they are the official pairings, a transmission repeats the official
one as long as it can be made, and a cut is an official truncation.

## Main results

* `Published3.Links.IntervalPairings.existsUnique_pairing`, `edge_iff`: the pairings.
* `Published3.Links.IntervalPairings.exists_transmit_eq`: the transmissions.
* `Published3.Links.IntervalPairings.cut_eq`: the truncations.
-/

open Published3.OrbitCounting NormalSurfaces.OrbitCount

namespace Published3.Links.IntervalPairings

/-- The official pairing of the two intervals of `p`. -/
def official (p : Pairing) : IntervalPairing :=
  .between p.low p.high p.width p.rev

/-- The official pairing of two intervals that are in order. -/
theorem official_eq {p : Pairing} (hp : p.low ≤ p.high) :
    official p = ⟨p.low, p.high, p.width, p.rev, Int.ofNat_le.2 hp⟩ := by
  ext1 <;> simp [official, IntervalPairing.between, hp]

/-- An official pairing of natural numbers with a parity is the same as a pairing whose intervals
are in order. -/
theorem existsUnique_pairing (g : IntervalPairing) (hg : 0 ≤ g.low) (b : Bool) :
    ∃! p : Pairing, p.low ≤ p.high ∧ official p = g ∧ p.odd = b := by
  have h := g.low_le_high
  refine ⟨⟨g.low.toNat, g.high.toNat, g.width, g.reversing, b⟩, ⟨?_, ?_, rfl⟩, ?_⟩
  · exact Int.toNat_le_toNat h
  · rw [official_eq (Int.toNat_le_toNat h)]
    ext1 <;> simp [hg, hg.trans h]
  · rintro p ⟨hp, rfl, rfl⟩
    rw [official_eq hp]
    simp

/-- The edges of a pairing are those of the official pairing, and they carry its parity. -/
theorem edge_iff {p : Pairing} (hp : p.low ≤ p.high) (u v : ℕ × Bool) :
    p.Edge u v ↔ (u.1 : ℤ) ∈ (official p).domain ∧ (v.1 : ℤ) = (official p).map u.1 ∧
      v.2 = Bool.xor u.2 p.odd := by
  rw [official_eq hp]
  simp only [Pairing.Edge, Pairing.image, IntervalPairing.domain, IntervalPairing.map,
    Finset.mem_Ico]
  constructor
  · rintro ⟨x, hx, h1, h2, h3⟩
    refine ⟨by omega, ?_, h3⟩
    split_ifs at h2 ⊢ <;> omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨u.1 - p.low, by omega, by omega, ?_, h3⟩
    split_ifs at h2 ⊢ <;> omega

/-- A cut is the official truncation, and nothing is left if that is empty. -/
theorem cut_eq {p : Pairing} (hp : p.low ≤ p.high) {e : ℕ} (he : e ≤ p.top) :
    (p.cut e).map official =
      if e ≤ p.high then none else some ((official p).truncate (e - 1)) := by
  rw [official_eq hp, Pairing.cut]
  rcases p with ⟨a, c, w, r, o⟩
  by_cases h : e ≤ c
  · simp [h]
  · have h1 : min w ((e : ℤ) - 1 + 1 - c).toNat = e - c := by
      simp only [Pairing.top] at he
      omega
    simp only [h, if_false, Option.map_some, Option.some_inj, official, IntervalPairing.truncate,
      h1]
    simp only [Pairing.top] at *
    cases r
    · rfl
    · simp only [if_true]
      congr 1
      omega

/-- The official pairing `h`, trimmed if it reverses the order and its intervals meet. -/
def trimmed (h : IntervalPairing) : IntervalPairing :=
  if h.reversing ∧ h.high < h.low + h.width then h.trim else h

/-- The official pairing `h`, left out if its two intervals are equal or empty. Once `h` is trimmed,
this means that it moves nothing; an untrimmed reversal of an interval moves points all the same. -/
def kept (h : IntervalPairing) : Option IntervalPairing :=
  if h.low = h.high ∨ h.width = 0 then none else some h

theorem kept_official {p : Pairing} (hp : p.low ≤ p.high) :
    kept (official p) = if p.low = p.high ∨ p.width = 0 then none else some (official p) := by
  rw [kept, official_eq hp]
  simp only [Int.ofNat_inj]

theorem trimmed_official {a c : ℕ} (h : a ≤ c) (w : ℕ) (r o : Bool) :
    trimmed (official ⟨a, c, w, r, o⟩) = if r = true ∧ c < a + w then
        official ⟨a, c + w - (c + w - a) / 2, (c + w - a) / 2, r, o⟩
      else official ⟨a, c, w, r, o⟩ := by
  have e : official ⟨a, c, w, r, o⟩ = ⟨a, c, w, r, Int.ofNat_le.2 h⟩ := official_eq (by exact h)
  have h3 : (((c : ℤ) + w - a) / 2).toNat = (c + w - a) / 2 := by omega
  rw [trimmed, e]
  refine if_ctx_congr (and_congr_right' (by dsimp only; omega)) (fun _ => ?_) fun _ => rfl
  simp only [IntervalPairing.trim, official, h3]
  congr 1
  omega

theorem map_normalise_of_le {a c : ℕ} (h : a ≤ c) (w : ℕ) (r o : Bool) :
    (Pairing.normalise ⟨a, c, w, r, o⟩).1.map official =
      kept (trimmed (official ⟨a, c, w, r, o⟩)) := by
  rw [trimmed_official h, Pairing.normalise]
  simp only [min_eq_left h, max_eq_right h]
  cases r
  · simp only [Bool.false_eq_true, false_and, if_false]
    rw [kept_official (by exact h)]
    by_cases h1 : a = c
    · simp [h1]
    · by_cases h2 : w = 0 <;> simp [h1, h2]
  · simp only [true_and, if_true]
    by_cases h1 : a + w ≤ c
    · rw [if_pos h1, if_neg h1.not_gt, kept_official (by exact h)]
      by_cases h3 : w = 0
      · simp [h3]
      · have h4 : a ≠ c := by omega
        simp [h3, h4]
    · rw [if_neg h1, if_pos (not_le.1 h1), kept_official (by dsimp only; omega)]
      by_cases h6 : (c + w - a) / 2 = 0
      · simp [h6]
      · rw [if_neg h6, Option.map_some, if_neg]
        dsimp only
        omega

/-- The normal form of a pairing is that of its official pairing. -/
theorem map_normalise (p : Pairing) :
    p.normalise.1.map official = kept (trimmed (official p)) := by
  obtain ⟨x, y, w, r, o⟩ := p
  rcases le_total x y with h | h
  · exact map_normalise_of_le h w r o
  · have h1 := map_normalise_of_le h w r o
    simp only [Pairing.normalise, official, IntervalPairing.between] at h1 ⊢
    rw [min_comm x, max_comm x, h1]
    congr 1
    simp [min_comm, max_comm]

section Slides

variable {G : IntervalPairing} {x y : ℤ} {w : ℕ} {r : Bool}

theorem range_between_subset (hw : 0 < w) : (IntervalPairing.between x y w r).range ⊆ G.range ↔
    G.high ≤ max x y ∧ max x y + w ≤ G.high + G.width :=
  Finset.Ico_subset_Ico_iff (by dsimp only [IntervalPairing.between]; omega)

theorem transmit_between (h : x ≤ y) : G.transmit (.between x y w r) = .between x
    (if G.reversing then G.low + G.high + G.width - w - y else y - (G.high - G.low)) w
    (G.reversing ^^ r) := by
  simp only [IntervalPairing.transmit, IntervalPairing.between, min_eq_left h, max_eq_right h]

theorem between_comm : IntervalPairing.between x y w r = .between y x w r := by
  simp only [IntervalPairing.between, min_comm, max_comm]

/-- The number below the range of the translation `G` to which it moves the number `x` down. -/
def lowered (G : IntervalPairing) (x : ℤ) : ℤ :=
  if x < G.high then x else G.low + (x - G.low) % (G.high - G.low)

theorem lowered_sub (hx : G.high ≤ x) :
    lowered G (x - (G.high - G.low)) = lowered G x := by
  rw [lowered, lowered, if_neg (not_lt.2 hx)]
  have e : x - G.low = x - (G.high - G.low) - G.low + (G.high - G.low) := by omega
  rw [e, Int.add_emod_right]
  split_ifs with h1
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · rfl

/-- One more transmission in front of a sequence of transmissions. -/
theorem iterate_succ {P : IntervalPairing} (hP : P.range ⊆ G.range) {n : ℕ} {Q : IntervalPairing}
    (h : (∀ m ≤ n, (G.transmit^[m] (G.transmit P)).range ⊆ G.range ↔ m < n) ∧
      G.transmit^[n] (G.transmit P) = Q) :
    (∀ m ≤ n + 1, (G.transmit^[m] P).range ⊆ G.range ↔ m < n + 1) ∧ G.transmit^[n + 1] P = Q := by
  refine ⟨fun m hm => ?_, h.2⟩
  cases m with
  | zero => exact iff_of_true hP (Nat.succ_pos n)
  | succ m => exact (h.1 m (Nat.le_of_succ_le_succ hm)).trans Nat.succ_lt_succ_iff.symm

theorem iterate_zero {P : IntervalPairing} (hP : ¬ P.range ⊆ G.range) :
    (∀ m ≤ 0, (G.transmit^[m] P).range ⊆ G.range ↔ m < 0) ∧ G.transmit^[0] P = P :=
  ⟨fun m hm => by obtain rfl := Nat.le_zero.1 hm; exact iff_of_false hP (Nat.lt_irrefl 0), rfl⟩

/-- The translation `G` moves both intervals of a pairing down below its range. -/
theorem exists_iterate_translation (hG : G.reversing = false) (h : G.low < G.high) (hw : 0 < w)
    (N : ℕ) : ∀ x y : ℤ, max (x - G.high + 1) 0 + max (y - G.high + 1) 0 ≤ N →
      x + w ≤ G.high + G.width → y + w ≤ G.high + G.width →
      ∃ n, (∀ m ≤ n, (G.transmit^[m] (.between x y w r)).range ⊆ G.range ↔ m < n) ∧
        G.transmit^[n] (.between x y w r) = .between (lowered G x) (lowered G y) w r := by
  induction N with
  | zero =>
    intro x y hN hx hy
    rw [lowered, lowered, if_pos (by omega), if_pos (by omega)]
    exact ⟨0, iterate_zero fun h' => by have := (range_between_subset hw).1 h'; omega⟩
  | succ N ih =>
    have key : ∀ x y : ℤ, x ≤ y → max (x - G.high + 1) 0 + max (y - G.high + 1) 0 ≤ ↑(N + 1) →
        x + w ≤ G.high + G.width → y + w ≤ G.high + G.width →
        ∃ n, (∀ m ≤ n, (G.transmit^[m] (.between x y w r)).range ⊆ G.range ↔ m < n) ∧
          G.transmit^[n] (.between x y w r) = .between (lowered G x) (lowered G y) w r := by
      intro x y hxy hN hx hy
      by_cases h1 : y < G.high
      · exact ih x y (by omega) hx hy
      · obtain ⟨n, hn⟩ := ih x (y - (G.high - G.low)) (by omega) hx (by omega)
        have e : G.transmit (.between x y w r) = .between x (y - (G.high - G.low)) w r := by
          rw [transmit_between hxy, hG]
          simp
        rw [lowered_sub (not_lt.1 h1), ← e] at hn
        exact ⟨n + 1, iterate_succ ((range_between_subset hw).2 (by omega)) hn⟩
    intro x y hN hx hy
    rcases le_total x y with hxy | hxy
    · exact key x y hxy hN hx hy
    · rw [between_comm, between_comm (x := lowered G x)]
      exact key y x hxy (by omega) hy hx

/-- The reversal `G` of disjoint intervals moves the intervals of a pairing that it meets down. -/
theorem exists_iterate_reversal (hG : G.reversing = true) (h : G.low + G.width ≤ G.high)
    (hw : 0 < w) (hxy : x ≤ y) (hy : G.high ≤ y) (hy' : y + w ≤ G.high + G.width) :
    ∃ n, (∀ m ≤ n, (G.transmit^[m] (.between x y w r)).range ⊆ G.range ↔ m < n) ∧
      G.transmit^[n] (.between x y w r) = if G.high ≤ x then
        .between (G.low + G.high + G.width - w - x) (G.low + G.high + G.width - w - y) w r
      else .between x (G.low + G.high + G.width - w - y) w !r := by
  have e : ∀ {x y : ℤ} {r : Bool}, x ≤ y → G.transmit (.between x y w r) =
      .between x (G.low + G.high + G.width - w - y) w !r := fun h' => by
    rw [transmit_between h', hG, if_pos rfl, Bool.true_xor]
  have e1 := e (r := r) hxy
  have hr : (IntervalPairing.between x y w r).range ⊆ G.range :=
    (range_between_subset hw).2 (by omega)
  split_ifs with hx
  · have e2 : G.transmit (G.transmit (.between x y w r)) = .between
        (G.low + G.high + G.width - w - x) (G.low + G.high + G.width - w - y) w r := by
      rw [e1, between_comm, e (by omega), Bool.not_not, between_comm]
    refine ⟨2, iterate_succ hr (iterate_succ ?_ ?_)⟩
    · rw [e1]
      exact (range_between_subset hw).2 (by omega)
    · rw [← e2]
      exact iterate_zero fun h' => by
        rw [e2] at h'
        have := (range_between_subset hw).1 h'
        omega
  · rw [← e1]
    refine ⟨1, iterate_succ hr (iterate_zero fun h' => ?_)⟩
    rw [e1] at h'
    have := (range_between_subset hw).1 h'
    omega

end Slides

/-- The number to which a translation moves a number of its range down. -/
theorem pull_translation {g : Pairing} (hr : g.rev = false) (h : g.low < g.high) {a : ℕ}
    (ha : g.high ≤ a) (w : ℕ) :
    ((g.pull a w).1 : ℤ) = lowered (official g) a ∧ (g.pull a w).2.1 = false := by
  rw [official_eq h.le, lowered, if_neg (by dsimp only; omega), Pairing.pull, hr]
  refine ⟨?_, rfl⟩
  have e1 : (a : ℤ) - g.low = (a - g.low : ℕ) := by omega
  have e2 : (g.high : ℤ) - g.low = (g.high - g.low : ℕ) := by omega
  simp only [Bool.false_eq_true, if_false, e1, e2, ← Int.natCast_mod, Pairing.shift]
  have e3 := Nat.mod_add_div' (a - g.low) (g.high - g.low)
  omega

/-- Moving a pairing down repeats the official transmission as long as the range is contained in
that of `g`.  The result is trimmed if it reverses the order and its intervals meet, and it is left
out if it moves nothing. -/
theorem exists_transmit_eq {g p : Pairing} (hg : g.IsNormal) (hp : p.IsNormal)
    (h : (official p).range ⊆ (official g).range) :
    ∃ n, (∀ m ≤ n, ((official g).transmit^[m] (official p)).range ⊆ (official g).range ↔ m < n) ∧
      (g.transmit p).1.map official = kept (trimmed ((official g).transmit^[n] (official p))) := by
  have hgle : g.low ≤ g.high := by
    have := hg.2
    split_ifs at this <;> omega
  have hple : p.low ≤ p.high := by
    have := hp.2
    split_ifs at this <;> omega
  have hr := (range_between_subset hp.1).1 h
  have hG := official_eq hgle
  rw [hG] at hr
  dsimp only at hr
  have hgp : g.high ≤ p.high := by omega
  rw [Pairing.transmit, if_pos hgp]
  dsimp only
  rw [map_normalise]
  obtain ⟨-, hg2⟩ := hg
  cases hgr : g.rev
  · rw [hgr, if_neg Bool.false_ne_true] at hg2
    have hu := pull_translation hgr hg2 hgp p.width
    have hv : ((if g.high ≤ p.low then g.pull p.low p.width else (p.low, false, false)).1 : ℤ) =
          lowered (official g) p.low ∧
        (if g.high ≤ p.low then g.pull p.low p.width else (p.low, false, false)).2.1 = false := by
      split_ifs with h1
      · exact pull_translation hgr hg2 h1 p.width
      · exact ⟨by rw [lowered, hG, if_pos (by dsimp only; omega)], rfl⟩
    obtain ⟨n, hn, hn'⟩ := exists_iterate_translation (G := official g) (r := p.rev)
      (by rw [hG]; exact hgr) (by rw [hG]; dsimp only; omega) hp.1 _ p.low p.high
      (Int.self_le_toNat _) (by rw [hG]; dsimp only; omega) (by rw [hG]; dsimp only; omega)
    refine ⟨n, hn, congrArg (fun q => kept (trimmed q)) (Eq.trans ?_ hn'.symm)⟩
    rw [official, hu.1, hu.2, hv.1, hv.2, Bool.xor_false, Bool.xor_false]
  · rw [hgr, if_pos rfl] at hg2
    obtain ⟨n, hn, hn'⟩ := exists_iterate_reversal (G := official g) (r := p.rev)
      (x := p.low) (y := p.high) (by rw [hG]; exact hgr) (by rw [hG]; dsimp only; omega) hp.1
      (by omega) (by rw [hG]; dsimp only; omega) (by rw [hG]; dsimp only; omega)
    refine ⟨n, hn, congrArg (fun q => kept (trimmed q)) (Eq.trans ?_ hn'.symm)⟩
    rw [hG]
    simp only [official, Pairing.pull, hgr, if_true, Int.ofNat_le]
    split_ifs with h1
    · simp only [Bool.xor_self, Bool.xor_false]
      congr 1 <;> omega
    · simp only [Bool.xor_false, Bool.xor_true]
      congr 1
      omega

end Published3.Links.IntervalPairings
