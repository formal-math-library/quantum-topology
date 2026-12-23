import Canon.Lemmas.RibbonDiagram.Sweep.Sound

/-!
# Arcs have two ends

In the pictures drawn by events that fit every arc has two ends with opposite marks, the arcs
at the open strands and at the crossings are numbered, and no coupon was met.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

/-- A list with more than `p` entries is cut at its entry number `p`. -/
theorem exists_eq_append_cons_of_lt {α : Type*} {l : List α} {p : ℕ} (h : p < l.length) :
    ∃ pre a post, l = pre ++ a :: post ∧ pre.length = p :=
  ⟨l.take p, l[p], l.drop (p + 1), by rw [← List.drop_eq_getElem_cons h, List.take_append_drop],
    List.length_take_of_le h.le⟩

/-- A list with more than `p + 1` entries is cut at its entries number `p` and `p + 1`. -/
theorem exists_eq_append_cons_cons_of_lt {α : Type*} {l : List α} {p : ℕ}
    (h : p + 1 < l.length) : ∃ pre a b post, l = pre ++ a :: b :: post ∧ pre.length = p := by
  obtain ⟨pre, a, post, rfl, rfl⟩ := exists_eq_append_cons_of_lt (Nat.lt_of_succ_lt h)
  cases post with
  | nil => simp at h
  | cons b post => exact ⟨pre, a, b, post, rfl, rfl⟩

/-- A list with at least `p` entries is cut after its first `p` entries. -/
theorem exists_eq_append_of_le {α : Type*} {l : List α} {p : ℕ} (h : p ≤ l.length) :
    ∃ pre post, l = pre ++ post ∧ pre.length = p :=
  ⟨l.take p, l.drop p, (List.take_append_drop p l).symm, List.length_take_of_le h⟩

/-- A row on which a cap fits is cut at the two strands that the cap joins: the first is
directed downwards and the second upwards. -/
theorem exists_eq_append_of_fits_cap {l : List (LinkStrand C)} {p : ℕ}
    (h : (SweepEvent.cap p : SweepEvent C).Fits l) :
    ∃ pre a b post, l = pre ++ a :: b :: post ∧ pre.length = p ∧ a.2.2 = false ∧
      b.2.2 = true := by
  obtain ⟨a, b, ha, hb, ha2, hb2⟩ := h
  obtain ⟨hp, -⟩ := List.getElem?_eq_some_iff.1 hb
  obtain ⟨pre, a', b', post, rfl, rfl⟩ := exists_eq_append_cons_cons_of_lt hp
  have ha' : a' = a := by simpa using ha
  have hb' : b' = b := by simpa using hb
  subst ha' hb'
  exact ⟨pre, a', b', post, rfl, rfl, ha2, hb2⟩

/-- A row cut at two neighbouring strands, as a multiset. -/
theorem coe_append_cons_cons (pre : List (LinkStrand C)) (a b : LinkStrand C)
    (post : List (LinkStrand C)) :
    ((pre ++ a :: b :: post : List (LinkStrand C)) : Multiset (LinkStrand C)) =
      a ::ₘ b ::ₘ ((pre : Multiset (LinkStrand C)) + (post : Multiset (LinkStrand C))) := by
  rw [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.add_cons,
    Multiset.add_cons]

/-- A row cut at a strand, as a multiset. -/
theorem coe_append_cons (pre : List (LinkStrand C)) (a : LinkStrand C)
    (post : List (LinkStrand C)) :
    ((pre ++ a :: post : List (LinkStrand C)) : Multiset (LinkStrand C)) =
      a ::ₘ ((pre : Multiset (LinkStrand C)) + (post : Multiset (LinkStrand C))) := by
  rw [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.add_cons]

/-- The ends of arcs with one more open strand. -/
theorem ends_cons (s : LinkState C) (a : LinkStrand C) (F : Multiset (LinkStrand C)) :
    ends s (a ::ₘ F) = endOf s.name a ::ₘ ends s F := by
  simp [ends]

/-- An entry of a quadruple of numbers below a bound is below the bound. -/
theorem quad_lt {n : ℕ} {t : ℕ × ℕ × ℕ × ℕ} (h1 : t.1 < n) (h2 : t.2.1 < n) (h3 : t.2.2.1 < n)
    (h4 : t.2.2.2 < n) (i : ZMod 4) : quad t i < n := by
  unfold quad
  split_ifs <;> assumption

/-- The invariants of this file, proved together: every arc has two ends with opposite marks,
no coupon was met, the arcs at the open strands are numbered, a numbered arc is known under
the number of a numbered arc, and the arcs at the crossings are numbered. -/
theorem Reach.pairing_aux {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) :
    Paired x.2 (x.1 : Multiset (LinkStrand C)) ∧ x.2.ok = true ∧
      (∀ b ∈ x.1, b.1 < x.2.fresh) ∧ (∀ a < x.2.fresh, x.2.name a < x.2.fresh) ∧
      ∀ k ∈ x.2.crossings, ∀ i : ZMod 4,
        quad (k.1.1, k.2.1.1, k.2.2.1, k.2.2.2.1) i < x.2.fresh := by
  induction h with
  | init =>
    refine ⟨⟨fun x _ => rfl, ?_, ?_, ?_⟩, rfl, ?_, ?_, ?_⟩ <;> simp [ends, LinkState.crossings,
      LinkState.fresh]
  | @step x r e hr hfit ih =>
    obtain ⟨l, s⟩ := x
    obtain ⟨hP, hok, hrow, hname, hcr⟩ := ih
    replace hP : Paired s (l : Multiset (LinkStrand C)) := hP
    replace hok : s.ok = true := hok
    replace hrow : ∀ b ∈ l, b.1 < s.fresh := hrow
    replace hname : ∀ a < s.fresh, s.name a < s.fresh := hname
    replace hcr : ∀ k ∈ s.crossings, ∀ i : ZMod 4,
        quad (k.1.1, k.2.1.1, k.2.2.1, k.2.2.2.1) i < s.fresh := hcr
    cases e with
    | cross p o =>
      obtain ⟨pre, a, b, post, rfl, rfl⟩ :=
        exists_eq_append_cons_cons_of_lt (show p + 1 < l.length from hfit)
      rw [draw_cross_append]
      have ha : a.1 < s.fresh := hrow a (by simp)
      have hb : b.1 < s.fresh := hrow b (by simp)
      refine ⟨?_, hok, ?_, ?_, ?_⟩
      · rw [coe_append_cons_cons]
        exact Paired.cross o a b s _ (by rwa [coe_append_cons_cons] at hP)
      · intro c hc
        show c.1 < s.fresh + 2
        simp only [List.mem_append, List.mem_cons] at hc
        rcases hc with hc | rfl | rfl | hc
        · exact lt_trans (hrow c (by simp [hc])) (by omega)
        · show s.fresh + 1 < s.fresh + 2
          omega
        · show s.fresh < s.fresh + 2
          omega
        · exact lt_trans (hrow c (by simp [hc])) (by omega)
      · intro n hn
        show s.name n < s.fresh + 2
        rcases lt_or_ge n s.fresh with h1 | h1
        · exact lt_trans (hname n h1) (by omega)
        · rw [hP.1 n h1]
          exact hn
      · intro k hk i
        show _ < s.fresh + 2
        have hk' : k ∈ s.crossings ++ [(a, b, s.fresh, s.fresh + 1, o)] := hk
        simp only [List.mem_append, List.mem_singleton] at hk'
        rcases hk' with hk' | rfl
        · exact lt_trans (hcr k hk' i) (by omega)
        · exact quad_lt (by show a.1 < _; omega) (by show b.1 < _; omega)
            (by show s.fresh < _; omega) (by show s.fresh + 1 < _; omega) i
    | curl p o =>
      obtain ⟨pre, a, post, rfl, rfl⟩ :=
        exists_eq_append_cons_of_lt (show p < l.length from hfit)
      rw [draw_curl_append]
      have ha : a.1 < s.fresh := hrow a (by simp)
      refine ⟨?_, hok, ?_, ?_, ?_⟩
      · rw [coe_append_cons]
        exact Paired.curl o a s _ (by rwa [coe_append_cons] at hP)
      · intro c hc
        show c.1 < s.fresh + 2
        simp only [List.mem_append, List.mem_cons] at hc
        rcases hc with hc | rfl | hc
        · exact lt_trans (hrow c (by simp [hc])) (by omega)
        · show s.fresh + 1 < s.fresh + 2
          omega
        · exact lt_trans (hrow c (by simp [hc])) (by omega)
      · intro n hn
        show s.name n < s.fresh + 2
        rcases lt_or_ge n s.fresh with h1 | h1
        · exact lt_trans (hname n h1) (by omega)
        · rw [hP.1 n h1]
          exact hn
      · intro k hk i
        show _ < s.fresh + 2
        have hk' : k ∈ s.crossings ++ [(a, (s.fresh, a.2), s.fresh, s.fresh + 1, o)] := hk
        simp only [List.mem_append, List.mem_singleton] at hk'
        rcases hk' with hk' | rfl
        · exact lt_trans (hcr k hk' i) (by omega)
        · exact quad_lt (by show a.1 < _; omega) (by show s.fresh < _; omega)
            (by show s.fresh < _; omega) (by show s.fresh + 1 < _; omega) i
    | cup p V =>
      obtain ⟨pre, post, rfl, rfl⟩ := exists_eq_append_of_le (show p ≤ l.length from hfit)
      rw [draw_cup_append]
      refine ⟨⟨fun n hn => hP.1 n (le_trans (Nat.le_succ _) hn), ?_⟩, hok, ?_, ?_, ?_⟩
      · show Good (s.fresh + 1) (ends (s.fresh + 1, s.crossings, s.name, s.circles, s.ok) _)
        have e : ends (s.fresh + 1, s.crossings, s.name, s.circles, s.ok)
            ((pre ++ (s.fresh, V, true) :: (s.fresh, V, false) :: post : List (LinkStrand C)) :
              Multiset (LinkStrand C)) =
            (s.name s.fresh, false) ::ₘ (s.name s.fresh, !false) ::ₘ
              ends s ((pre ++ post : List (LinkStrand C)) : Multiset (LinkStrand C)) := by
          rw [coe_append_cons_cons, ends_cons, ends_cons, ← Multiset.coe_add]
          rfl
        rw [e, hP.1 _ le_rfl]
        exact hP.2.add_pair false
      · intro c hc
        show c.1 < s.fresh + 1
        simp only [List.mem_append, List.mem_cons] at hc
        rcases hc with hc | rfl | rfl | hc
        · exact lt_trans (hrow c (by simp [hc])) (by omega)
        · show s.fresh < s.fresh + 1
          omega
        · show s.fresh < s.fresh + 1
          omega
        · exact lt_trans (hrow c (by simp [hc])) (by omega)
      · intro n hn
        show s.name n < s.fresh + 1
        rcases lt_or_ge n s.fresh with h1 | h1
        · exact lt_trans (hname n h1) (by omega)
        · rw [hP.1 n h1]
          exact hn
      · intro k hk i
        exact lt_trans (hcr k hk i) (Nat.lt_succ_self _)
    | cap p =>
      obtain ⟨pre, a, b, post, rfl, rfl, ha2, hb2⟩ := exists_eq_append_of_fits_cap hfit
      rw [draw_cap_append]
      have ha : a.1 < s.fresh := hrow a (by simp)
      have hrow' : ∀ c ∈ pre ++ post, c.1 < s.fresh := fun c hc =>
        hrow c (by
          simp only [List.mem_append, List.mem_cons] at hc ⊢
          tauto)
      obtain ⟨h1, hG⟩ := hP
      have e : ends s ((pre ++ a :: b :: post : List (LinkStrand C)) : Multiset _) =
          (s.name a.1, true) ::ₘ (s.name b.1, false) ::ₘ
            ends s ((pre ++ post : List (LinkStrand C)) : Multiset (LinkStrand C)) := by
        rw [coe_append_cons_cons, ends_cons, ends_cons, ← Multiset.coe_add]
        simp [endOf, ha2, hb2]
      rw [e] at hG
      by_cases hn : s.name a.1 = s.name b.1
      · rw [if_pos hn]
        rw [hn] at hG
        exact ⟨⟨h1, hG.remove_pair⟩, hok, hrow', hname, hcr⟩
      · rw [if_neg hn]
        have hb_lt : s.name b.1 < s.fresh := hG.1 (s.name b.1, false) (by simp)
        refine ⟨⟨fun n hn' => ?_, ?_⟩, hok, hrow', ?_, hcr⟩
        · show (if s.name n = s.name b.1 then s.name a.1 else s.name n) = n
          have hn'' : s.fresh ≤ n := hn'
          rw [h1 n hn'', if_neg (by omega)]
        · show Good s.fresh (ends (s.fresh, s.crossings,
            fun y => if s.name y = s.name b.1 then s.name a.1 else s.name y, s.circles, s.ok)
            _)
          rw [ends_rename]
          exact hG.merge hn
        · intro n hn'
          show (if s.name n = s.name b.1 then s.name a.1 else s.name n) < s.fresh
          split_ifs
          · exact hname a.1 ha
          · exact hname n hn'

/-- Every arc has two ends with opposite marks (the invariant of
`LinkPicture.draw_paired`). -/
theorem Reach.paired {x : List (LinkStrand C) × LinkState C} {r : RegionState} (h : Reach x r) :
    Paired x.2 (x.1 : Multiset (LinkStrand C)) :=
  h.pairing_aux.1

/-- A numbered arc is known under the number of a numbered arc. -/
theorem Reach.name_lt {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) {a : ℕ} (ha : a < x.2.fresh) : x.2.name a < x.2.fresh :=
  h.pairing_aux.2.2.2.1 a ha

/-- The arcs at the open strands are numbered. -/
theorem Reach.strand_lt {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) {b : LinkStrand C} (hb : b ∈ x.1) : b.1 < x.2.fresh :=
  h.pairing_aux.2.2.1 b hb

/-- The arcs at the darts are numbered. -/
theorem Reach.rawArc_lt {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) (d : Fin x.2.crossings.length × ZMod 4) : x.2.rawArc d < x.2.fresh :=
  h.pairing_aux.2.2.2.2 _ (List.get_mem _ _) d.2

end RibbonDiagramB
