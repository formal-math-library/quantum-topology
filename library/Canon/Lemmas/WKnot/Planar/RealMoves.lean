/-
The real moves of planar diagrams of long virtual knots and their Gauss diagrams.
-/
import Canon.Lemmas.WKnot.Planar.Existence
import Canon.Lemmas.WKnot.Planar.RealReadings
import Canon.WKnot.FramedLongWKnot

/-!
# The real moves

The moves R1ˢ, R2, R3 and OC of planar diagrams are these moves of their Gauss diagrams.

## Main results

* `WKnot.PlanarDiagram.HasGaussDiagram.exists_vMove`: the moves R1ˢ, R2 and R3.
* `WKnot.PlanarDiagram.HasGaussDiagram.exists_ocMove`: overcrossings commute.
-/

namespace WKnot

open PlanarSlice

/-! ### Places in a word -/

section Places

variable {ι : Type*} [DecidableEq ι] {g : List (ι ⊕ ι)} {s t : ℕ} {l m : ι ⊕ ι} {u : Bool}

omit [DecidableEq ι] in
/-- Letters at consecutive places are consecutive. -/
theorem pair_infix_of_getElem? (hs : g[s]? = some l) (ht : g[s + 1]? = some m) : [l, m] <:+: g := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hs
  obtain ⟨h', rfl⟩ := List.getElem?_eq_some_iff.1 ht
  exact ⟨g.take s, g.drop (s + 2), by simp⟩

/-- Letters at consecutive places of a strand are consecutive. -/
theorem adjacent_of_above_eq (h : above s u = below t u) (hs : g[s]? = some l)
    (ht : g[t]? = some m) : Adjacent g l m := by
  rw [above_eq_below] at h
  cases u
  · obtain rfl : s = t + 1 := by simpa using h
    exact .inr (pair_infix_of_getElem? ht hs)
  · obtain rfl : t = s + 1 := by simpa using h
    exact .inl (pair_infix_of_getElem? hs ht)

/-- The order of the letters at consecutive places of a strand. -/
theorem orderSign_of_above_eq (hg : g.Nodup) (h : above s u = below t u) (hs : g[s]? = some l)
    (ht : g[t]? = some m) : orderSign g l m = (if u then 1 else -1) ∧
      orderSign g m l = if u then -1 else 1 := by
  rw [above_eq_below] at h
  cases u
  · obtain rfl : s = t + 1 := by simpa using h
    have h1 := pair_infix_of_getElem? ht hs
    exact ⟨if_neg (not_pair_infix_symm hg h1), if_pos h1⟩
  · obtain rfl : t = s + 1 := by simpa using h
    have h1 := pair_infix_of_getElem? hs ht
    exact ⟨if_pos h1, if_neg (not_pair_infix_symm hg h1)⟩

/-- The number of letters that are kept among the first `s` letters. -/
def keptBefore {α : Type*} (P : α → Bool) (g : List α) (s : ℕ) : ℕ :=
  ((g.take s).filter P).length

theorem keptBefore_zero {α : Type*} (P : α → Bool) (g : List α) : keptBefore P g 0 = 0 := by
  simp [keptBefore]

theorem keptBefore_length {α : Type*} (P : α → Bool) (g : List α) :
    keptBefore P g g.length = (g.filter P).length := by
  simp [keptBefore]

/-- A letter that is removed does not count. -/
theorem keptBefore_succ_of_neg {α : Type*} {P : α → Bool} {g : List α} {s : ℕ} {l : α}
    (hs : g[s]? = some l) (hl : P l = false) : keptBefore P g (s + 1) = keptBefore P g s := by
  simp [keptBefore, List.take_add_one, hs, hl]

/-- The place of a letter that is kept. -/
theorem keptBefore_succ_of_pos {α : Type*} {P : α → Bool} {g : List α} {s : ℕ} {l : α}
    (hs : g[s]? = some l) (hl : P l = true) : keptBefore P g (s + 1) = keptBefore P g s + 1 ∧
      (g.filter P)[keptBefore P g s]? = some l := by
  refine ⟨by simp [keptBefore, List.take_add_one, hs, hl], ?_⟩
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hs
  have e : g = g.take s ++ g[s] :: g.drop (s + 1) := by simp
  conv_lhs => rw [e]
  rw [List.filter_append, List.filter_cons_of_pos hl]
  simp [keptBefore]

/-- Two letters at consecutive places of a strand are removed. -/
theorem map_below_eq_map_above {φ : ℕ → ℕ} (h : above s u = below t u) (hs : φ (s + 1) = φ s)
    (ht : φ (t + 1) = φ t) : Prod.map φ id (below s u) = Prod.map φ id (above t u) := by
  rw [above_eq_below] at h
  cases u
  · obtain rfl : s = t + 1 := by simpa using h
    simp [above, below, hs, ht]
  · obtain rfl : t = s + 1 := by simpa using h
    simp [above, below, hs, ht]

/-- The entries of a list without repetitions outside its middle part. -/
theorem notMem_of_nodup {α : Type*} {c₁ c₂ c₃ : List α} (hn : (c₁ ++ c₂ ++ c₃).Nodup) {a : α}
    (ha : a ∈ c₁ ++ c₃) : a ∉ c₂ := fun h => by
  simp only [List.nodup_append, List.mem_append] at hn ha
  rcases ha with ha | ha
  · exact hn.1.2.2 a ha a h rfl
  · exact hn.2.2 a (.inr h) a ha rfl

end Places

/-! ### The Gauss diagram after a move -/

variable {ι : Type*} [DecidableEq ι] {g g' : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} {D D' : PlanarDiagram}
  {G : LongGaussDiagram} {u v l l' : List PlanarSlice} {R S : List (ℕ × Bool)}
  {c₁ c₂ c₃ c cs : List (ι × ℤˣ)} {φ : ℕ → ℕ}

/-- If a part `l` of a diagram, which is read as the arrows `c₂` of `g`, is replaced by `l'`, and
`g'` arises from `g` by a change of these arrows alone, then `g'` is read along the new diagram. -/
theorem PlanarDiagram.hasGaussDiagram_of_replace (hv : Valid g') (hD : D'.slices = u ++ l' ++ v)
    (h1 : Reads g u [(0, true)] R c₁) (h3 : Reads g v S [(g.length, true)] c₃)
    (hφ : φ 0 = 0) (hl : φ g.length = g'.length)
    (h : ∀ a ∈ c₁ ++ c₃, ∀ s l, g[s]? = some l → arrowOf l = a →
      φ (s + 1) = φ s + 1 ∧ g'[φ s]? = some l)
    (h2 : Reads g' l' (R.map (Prod.map φ id)) (S.map (Prod.map φ id)) c)
    (hc : (c₁ ++ c ++ c₃).Perm (tails g')) : D'.HasGaussDiagram (LongGaussDiagram.ofWord g') := by
  refine hasGaussDiagram_ofWord (cs := c₁ ++ c ++ c₃) hv ?_ hc
  have h1' := h1.map (g' := g') (φ := φ) (f := id) (fun _ _ => rfl) fun a ha s l hs hl => by
    simpa using h a (by simp [ha]) s l hs hl
  have h3' := h3.map (g' := g') (φ := φ) (f := id) (fun _ _ => rfl) fun a ha s l hs hl => by
    simpa using h a (by simp [ha]) s l hs hl
  simp only [List.map_cons, List.map_nil, Prod.map_apply, hφ, hl, id, List.map_id] at h1' h3'
  rw [hD, reads_append]
  refine ⟨_, c₁ ++ c, c₃, rfl, ?_, h3'⟩
  rw [reads_append]
  exact ⟨_, c₁, c, rfl, h1', h2⟩

/-- The same, if `g'` arises from `g` by a permutation of the letters of the arrows `c₂`. -/
theorem PlanarDiagram.hasGaussDiagram_of_perm {σ : Equiv.Perm ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid g)
    (hg : (g.map σ).Perm g) (hσ : ∀ l, arrowOf l ∉ c₂ → σ l = l) (hD : D'.slices = u ++ l' ++ v)
    (h1 : Reads g u [(0, true)] R c₁) (h3 : Reads g v S [(g.length, true)] c₃)
    (h2 : Reads (g.map σ) l' R S c) (hc : c.Perm c₂) (hp : (c₁ ++ c₂ ++ c₃).Perm (tails g)) :
    D'.HasGaussDiagram (LongGaussDiagram.ofWord (g.map σ)) := by
  have hn : (c₁ ++ c₂ ++ c₃).Nodup := hp.nodup_iff.2 hv.nodup_tails
  refine hasGaussDiagram_of_replace (φ := id) (hv.perm hg.symm) hD h1 h3 rfl (by simp)
    (fun a ha s l hs hl => ⟨rfl, ?_⟩) (by simpa using h2)
    (((hc.append_left c₁).append_right c₃).trans (hp.trans (Perm.tails hg).symm))
  simp [hs, hσ l (hl ▸ notMem_of_nodup hn ha)]

/-- The letters of the three arrows after a third Reidemeister move. -/
theorem exists_perm_triangleSwap {a b c : ι × ℤˣ} (hn : [a, b, c].Nodup) :
    ∃ σ : Equiv.Perm ((ι × ℤˣ) ⊕ (ι × ℤˣ)), (∀ g, triangleSwap a b c g = g.map σ) ∧
      (∀ l, arrowOf l ∉ [a, b, c] → σ l = l) ∧ σ (.inl a) = .inl b ∧ σ (.inl b) = .inl a ∧
        σ (.inr a) = .inl c ∧ σ (.inl c) = .inr a ∧ σ (.inr b) = .inr c ∧ σ (.inr c) = .inr b := by
  refine ⟨(Equiv.swap (.inr b) (.inr c)).trans ((Equiv.swap (.inr a) (.inl c)).trans
    (Equiv.swap (.inl a) (.inl b))), by simp [triangleSwap, swapLetters, Function.comp_def],
    fun l hl => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
    rcases l with l | l <;> simp_all [Equiv.swap_apply_def]
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := hn
    simp [Equiv.swap_apply_def, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]

namespace PlanarDiagram

/-- **A curl is spun** to the other side of its strand. -/
theorem hasGaussDiagram_spin {p : ℕ} {b : Bool} (hv : Valid g)
    (hD' : D'.slices = u ++ [.min p, cross (p + 1) (some b), .max p] ++ v)
    (h1 : Reads g u [(0, true)] R c₁)
    (h2 : Reads g [.min (p + 1), cross p (some b), .max (p + 1)] R S c₂)
    (h3 : Reads g v S [(g.length, true)] c₃) (hp : (c₁ ++ c₂ ++ c₃).Perm (tails g)) :
    ∃ a, c₂ = [a] ∧ Adjacent g (.inl a) (.inr a) ∧
      D'.HasGaussDiagram (.ofWord (swapLetters (.inl a) (.inr a) g)) := by
  obtain ⟨A, x, B, hA, rfl⟩ := exists_row_one (p := p) (R := R)
    (by have := h2.fits; simp only [Fits, pos, inp, out] at this; omega)
  obtain ⟨s, t, a, hx, rfl, hs, ht, key⟩ := reads_spin hA h2
  have ha : Sum.inl a ∈ g := by
    cases b
    exacts [List.mem_of_getElem? ht, List.mem_of_getElem? hs]
  have h4 := adjacent_of_above_eq hx hs ht
  refine ⟨a, rfl, by cases b; exacts [h4.symm, h4], hasGaussDiagram_of_perm
    (σ := Equiv.swap (.inl a) (.inr a)) hv (swapLetters_perm ha (hv.inr_mem_iff.2 ha) hv.nodup)
      (fun l hl => ?_) hD' h1 h3 (key _ ?_ ?_) (.refl _) hp⟩
  · simp only [List.mem_singleton] at hl
    exact Equiv.swap_apply_of_ne_of_ne (fun e => hl (by rw [e]; rfl))
      fun e => hl (by rw [e]; rfl)
  · cases b <;> simp_all
  · cases b <;> simp_all

/-- **Two strands**, one of which crosses the other twice from above, are separated. -/
theorem hasGaussDiagram_cancel {p : ℕ} {b : Bool} (hv : Valid g) (hD' : D'.slices = u ++ [] ++ v)
    (h1 : Reads g u [(0, true)] R c₁)
    (h2 : Reads g [cross p (some b), cross p (some !b)] R S c₂)
    (h3 : Reads g v S [(g.length, true)] c₃) (hp : (c₁ ++ c₂ ++ c₃).Perm (tails g)) :
    ∃ a a', c₂ = [a, a'] ∧ a'.2 = -a.2 ∧ Adjacent g (.inl a) (.inl a') ∧
      Adjacent g (.inr a) (.inr a') ∧
        D'.HasGaussDiagram (.ofWord (deleteArrow a' (deleteArrow a g))) := by
  obtain ⟨A, x, y, B, hA, rfl⟩ := exists_row_two (p := p) (R := R)
    (by have := h2.fits; simp only [Fits, pos, inp, out] at this; omega)
  obtain ⟨s, s', t, t', a, a', rfl, haa, hx, hy, hs', ht', h4, h5, h6, h7, rfl⟩ :=
    reads_cancel_real hA h2
  have h8 := adjacent_of_above_eq hs' h4 h5
  have h9 := adjacent_of_above_eq ht' h6 h7
  refine ⟨a, a', rfl, haa, by cases b; exacts [h9, h8], by cases b; exacts [h8, h9], ?_⟩
  set P : (ι × ℤˣ) ⊕ (ι × ℤˣ) → Bool := fun l => arrowOf l ≠ a' ∧ arrowOf l ≠ a with hP
  have hg : deleteArrow a' (deleteArrow a g) = g.filter P := by
    simp [deleteArrow, List.filter_filter, hP]
  have hv' := (hv.deleteArrow a).deleteArrow a'
  have hn := hp.nodup_iff.2 hv.nodup_tails
  rw [hg] at hv' ⊢
  refine hasGaussDiagram_of_replace (φ := keptBefore P g) hv' hD' h1 h3 (keptBefore_zero _ _)
    (keptBefore_length _ _) (fun a'' ha s l hs hl => ?_) (c := []) ⟨?_, rfl⟩ ?_
  · have h12 := notMem_of_nodup hn ha
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h12
    exact keptBefore_succ_of_pos hs (by simp [hP, hl, h12])
  · have h12 : ∀ {s : ℕ} {l}, g[s]? = some l → arrowOf l = a ∨ arrowOf l = a' →
        keptBefore P g (s + 1) = keptBefore P g s := fun hs hl =>
      keptBefore_succ_of_neg hs (by rcases hl with hl | hl <;> simp [hP, hl])
    have e1 := map_below_eq_map_above hs' (h12 h4 (.inl (by cases b <;> rfl)))
      (h12 h5 (.inr (by cases b <;> rfl)))
    have e2 := map_below_eq_map_above ht' (h12 h6 (.inl (by cases b <;> rfl)))
      (h12 h7 (.inr (by cases b <;> rfl)))
    rw [← hx] at e1
    rw [← hy] at e2
    simp only [List.map_append, List.map_cons, e1, e2]
  · have h13 : ∀ a'' ∈ c₁ ++ c₃, a'' ≠ a' ∧ a'' ≠ a := fun a'' h => by
      simpa [and_comm] using notMem_of_nodup hn h
    have h14 := (hp.filter fun b => decide (b ≠ a)).filter fun b => decide (b ≠ a')
    rw [← tails_deleteArrow, ← tails_deleteArrow, hg] at h14
    refine List.Perm.trans (.of_eq ?_) h14
    rw [List.filter_filter, List.filter_append, List.filter_append,
      (List.filter_eq_self (l := c₁)).2 fun b hb => by simpa using h13 b (by simp [hb]),
      (List.filter_eq_self (l := c₃)).2 fun b hb => by simpa using h13 b (by simp [hb])]
    simp

/-- **Overcrossings commute.** -/
theorem hasGaussDiagram_over {p : ℕ} (hv : Valid g)
    (hD' : D'.slices =
      u ++ [cross (p + 1) none, cross p (some true), cross (p + 1) (some true)] ++ v)
    (h1 : Reads g u [(0, true)] R c₁)
    (h2 : Reads g [cross p (some true), cross (p + 1) (some true), cross p none] R S c₂)
    (h3 : Reads g v S [(g.length, true)] c₃) (hp : (c₁ ++ c₂ ++ c₃).Perm (tails g)) :
    ∃ a a', c₂ = [a, a'] ∧ Adjacent g (.inl a) (.inl a') ∧
      D'.HasGaussDiagram (.ofWord (swapLetters (.inl a) (.inl a') g)) := by
  obtain ⟨A, x, y, z, B, hA, rfl⟩ := exists_row_three (p := p) (R := R)
    (by have := h2.fits; simp only [Fits, pos, inp, out] at this; omega)
  obtain ⟨s, s', t, r, a, a', rfl, hx, hs, hs', ht, hr, key⟩ := reads_over hA h2
  have haa : a ≠ a' := by
    simpa using (hp.nodup_iff.2 hv.nodup_tails).of_append_left.of_append_right
  refine ⟨a, a', rfl, adjacent_of_above_eq hx hs hs', hasGaussDiagram_of_perm
    (σ := Equiv.swap (.inl a) (.inl a')) hv (swapLetters_perm (List.mem_of_getElem? hs)
      (List.mem_of_getElem? hs') hv.nodup) (fun l hl => ?_) hD' h1 h3 (key _ ?_ ?_ ?_ ?_)
        (.swap a a' []) hp⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
    exact Equiv.swap_apply_of_ne_of_ne (fun e => hl.1 (by rw [e]; rfl))
      fun e => hl.2 (by rw [e]; rfl)
  · simp [hs, hs']
  · simp [hs, hs']
  · simp [ht, Equiv.swap_apply_of_ne_of_ne]
  · simp [hr, Equiv.swap_apply_of_ne_of_ne]

/-- **The third Reidemeister move** for the crossings `a` (top over middle), `b` (top over bottom),
`c` (middle over bottom). -/
theorem hasGaussDiagram_triangleSwap {a b c : ι × ℤˣ} {c' : List (ι × ℤˣ)} (hv : Valid g)
    (hp : (c₁ ++ c₂ ++ c₃).Perm (tails g)) (habc : [a, b, c].Perm c₂)
    (hD' : D'.slices = u ++ l' ++ v) (h1 : Reads g u [(0, true)] R c₁)
    (h3 : Reads g v S [(g.length, true)] c₃) (hc : c'.Perm c₂)
    (h2 : ∀ σ : Equiv.Perm ((ι × ℤˣ) ⊕ (ι × ℤˣ)), σ (.inl a) = .inl b → σ (.inl b) = .inl a →
      σ (.inr a) = .inl c → σ (.inl c) = .inr a → σ (.inr b) = .inr c → σ (.inr c) = .inr b →
        Reads (g.map σ) l' R S c') : D'.HasGaussDiagram (.ofWord (triangleSwap a b c g)) := by
  have hn : [a, b, c].Nodup := habc.nodup_iff.2
    (hp.nodup_iff.2 hv.nodup_tails).of_append_left.of_append_right
  have hm : ∀ d ∈ [a, b, c], d ∈ tails g := fun d hd => hp.subset (by simp [habc.subset hd])
  obtain ⟨σ, hσ, h4, h5, h6, h7, h8, h9, h10⟩ := exists_perm_triangleSwap hn
  rw [hσ]
  refine hasGaussDiagram_of_perm hv ?_ (fun l hl => h4 l fun h => hl (habc.subset h)) hD' h1 h3
    (h2 σ h5 h6 h7 h8 h9 h10) hc hp
  rw [← hσ]
  exact triangleSwap_perm hv (hm a (by simp)) (hm b (by simp)) (hm c (by simp))

end PlanarDiagram

namespace PlanarDiagram.HasGaussDiagram

/-- **Overcrossings commute** in a planar diagram as in its Gauss diagram. -/
theorem exists_ocMove (h : D.HasGaussDiagram G) (hD : D.Step OverMove D') :
    ∃ G', D'.HasGaussDiagram G' ∧ OCMove G G' := by
  obtain ⟨cs, hr, hp⟩ := h
  obtain ⟨u, v, l, l', hM, h0, hD'⟩ := hD
  rw [h0, reads_append] at hr
  obtain ⟨S, _, c₃, rfl, hr, h3⟩ := hr
  rw [reads_append] at hr
  obtain ⟨R, c₁, c₂, rfl, h1, h2⟩ := hr
  cases hM with
  | over p =>
    obtain ⟨a, a', -, hadj, h4⟩ := hasGaussDiagram_over G.valid_word hD' h1 h2 h3 hp
    refine ⟨_, h4, ?_⟩
    rcases hadj with h | h
    · exact ⟨a, mem_tails.2 (h.subset (by simp)), a', mem_tails.2 (h.subset (by simp)), h, rfl⟩
    · exact ⟨a', mem_tails.2 (h.subset (by simp)), a, mem_tails.2 (h.subset (by simp)), h,
        by rw [swapLetters_comm]⟩

/-- The third Reidemeister move for the crossings `a` (top over middle), `b` (top over bottom), `c`
(middle over bottom). -/
theorem exists_r3Move {a b c : ℕ × ℤˣ} {c₁ c₂ c₃ c' : List (ℕ × ℤˣ)}
    (hp : (c₁ ++ c₂ ++ c₃).Perm (tails G.word)) (habc : [a, b, c].Perm c₂)
    (hD' : D'.slices = u ++ l' ++ v) (h1 : Reads G.word u [(0, true)] R c₁)
    (h3 : Reads G.word v S [(G.word.length, true)] c₃) (hc : c'.Perm c₂)
    (h2 : ∀ σ : Equiv.Perm ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)), σ (.inl a) = .inl b → σ (.inl b) = .inl a →
      σ (.inr a) = .inl c → σ (.inl c) = .inr a → σ (.inr b) = .inr c → σ (.inr c) = .inr b →
        Reads (G.word.map σ) l' R S c')
    (k1 : Adjacent G.word (.inl a) (.inl b)) (k2 : Adjacent G.word (.inr a) (.inl c))
    (k3 : Adjacent G.word (.inr b) (.inr c))
    (s1 : a.2 * b.2 =
      orderSign G.word (.inr a) (.inl c) * orderSign G.word (.inr b) (.inr c))
    (s2 : b.2 * c.2 =
      orderSign G.word (.inl a) (.inl b) * orderSign G.word (.inr a) (.inl c)) :
    ∃ G', D'.HasGaussDiagram G' ∧ VMove G G' := by
  have hn : [a, b, c].Nodup := habc.nodup_iff.2
    (hp.nodup_iff.2 G.valid_word.nodup_tails).of_append_left.of_append_right
  have h11 := r3Move_ofWord G.valid_word (by simp at hn; exact hn.1.2) k1 k2 k3 s1 s2
  rw [LongGaussDiagram.ofWord_word] at h11
  exact ⟨_, hasGaussDiagram_triangleSwap G.valid_word hp habc hD' h1 h3 hc h2, .inr (.inr h11)⟩

/-- **The real moves** R1ˢ, R2 and R3 of a planar diagram are these moves of its Gauss diagram. -/
theorem exists_vMove (h : D.HasGaussDiagram G) (hD : D.Step RealMove D') :
    ∃ G', D'.HasGaussDiagram G' ∧ VMove G G' := by
  obtain ⟨cs, hr, hp⟩ := h
  obtain ⟨u, v, l, l', hM, h0, hD'⟩ := hD
  rw [h0, reads_append] at hr
  obtain ⟨S, _, c₃, rfl, hr, h3⟩ := hr
  rw [reads_append] at hr
  obtain ⟨R, c₁, c₂, rfl, h1, h2⟩ := hr
  have hn : c₂.Nodup :=
    (hp.nodup_iff.2 G.valid_word.nodup_tails).of_append_left.of_append_right
  cases hM with
  | spin p b =>
    obtain ⟨a, -, h4, h5⟩ := hasGaussDiagram_spin G.valid_word hD' h1 h2 h3 hp
    have h6 := r1sMove_ofWord G.valid_word h4
    rw [LongGaussDiagram.ofWord_word] at h6
    exact ⟨_, h5, .inl h6⟩
  | cancel p b =>
    obtain ⟨a, a', -, h4, h5, h6, h7⟩ := hasGaussDiagram_cancel G.valid_word hD' h1 h2 h3 hp
    have h8 := r2Move_ofWord G.valid_word h4 h5 h6
    rw [LongGaussDiagram.ofWord_word] at h8
    exact ⟨_, h7, .inr (.inl h8)⟩
  | pass p b₁ b₂ b₃ h =>
    obtain ⟨A, x, y, z, B, hA, rfl⟩ := exists_row_three (p := p) (R := R)
      (by have := h2.fits; simp only [Fits, pos, inp, out] at this; omega)
    obtain ⟨s, s', t, t', r, r', a₁, a₂, a₃, rfl, hx, hy, hz, h4, h5, h6, h7, h8, h9, k1, k2, k3,
      key⟩ := reads_pass_real hA h2
    have hg := G.valid_word.nodup
    have e1 := adjacent_of_above_eq hx h4 h5
    have e2 := adjacent_of_above_eq hy h6 h7
    have e3 := adjacent_of_above_eq hz h8 h9
    have o1 := orderSign_of_above_eq hg hx h4 h5
    have o2 := orderSign_of_above_eq hg hy h6 h7
    have o3 := orderSign_of_above_eq hg hz h8 h9
    have hc : [a₃, a₂, a₁].Perm [a₁, a₂, a₃] := List.reverse_perm [a₁, a₂, a₃]
    have hkey : ∀ σ : Equiv.Perm ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)), (G.word[s]?).map σ = G.word[s']? →
        (G.word[s']?).map σ = G.word[s]? → (G.word[t]?).map σ = G.word[t']? →
        (G.word[t']?).map σ = G.word[t]? → (G.word[r]?).map σ = G.word[r']? →
        (G.word[r']?).map σ = G.word[r]? → _ := fun σ q1 q2 q3 q4 q5 q6 =>
      key (G.word.map σ) (List.getElem?_map.trans q1) (List.getElem?_map.trans q2)
        (List.getElem?_map.trans q3) (List.getElem?_map.trans q4) (List.getElem?_map.trans q5)
        (List.getElem?_map.trans q6)
    clear key
    rw [h4, h5, h6, h7, h8, h9] at hkey
    cases b₁ <;> cases b₂ <;> cases b₃ <;> simp only [Bool.false_eq_true, if_true, if_false,
      Option.map_some, Option.some.injEq] at e1 e2 e3 o1 o2 o3 k1 k2 k3 hkey h
    · exact exists_r3Move (a := a₃) (b := a₂) (c := a₁) hp hc hD' h1 h3 hc
        (fun σ _ _ _ _ _ _ => hkey σ ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) e3.symm e2.symm e1.symm
        (by rw [k3, k2, o2.2, o1.2]; cases x.2 <;> cases y.2 <;> cases z.2 <;> rfl)
        (by rw [k2, k1, o3.2, o2.2]; cases x.2 <;> cases y.2 <;> cases z.2 <;> rfl)
    · exact exists_r3Move (a := a₃) (b := a₁) (c := a₂) hp
        (List.perm_append_comm (l₁ := [a₃])) hD' h1 h3 hc
        (fun σ _ _ _ _ _ _ => hkey σ ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) e2.symm e3.symm e1
        (by rw [k3, k1, o3.2, o1.1]; cases x.2 <;> cases y.2 <;> cases z.2 <;> rfl)
        (by rw [k1, k2, o2.2, o3.2]; cases x.2 <;> cases y.2 <;> cases z.2 <;> rfl)
    · simp at h
    · exact exists_r3Move (a := a₁) (b := a₃) (c := a₂) hp (.cons _ (.swap _ _ _)) hD' h1 h3 hc
        (fun σ _ _ _ _ _ _ => hkey σ ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) e2 e1 e3.symm
        (by rw [k1, k3, o1.1, o3.2]; cases x.2 <;> cases y.2 <;> cases z.2 <;> rfl)
        (by rw [k3, k2, o2.1, o1.1]; cases x.2 <;> cases y.2 <;> cases z.2 <;> rfl)
    · exact exists_r3Move (a := a₂) (b := a₃) (c := a₁) hp
        (List.perm_append_comm (l₁ := [a₂, a₃])) hD' h1 h3 hc
        (fun σ _ _ _ _ _ _ => hkey σ ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) e3 e1.symm e2.symm
        (by rw [k2, k3, o1.2, o2.2]; cases x.2 <;> cases y.2 <;> cases z.2 <;> rfl)
        (by rw [k3, k1, o3.1, o1.2]; cases x.2 <;> cases y.2 <;> cases z.2 <;> rfl)
    · simp at h
    · exact exists_r3Move (a := a₂) (b := a₁) (c := a₃) hp (.swap _ _ _) hD' h1 h3 hc
        (fun σ _ _ _ _ _ _ => hkey σ ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) e1.symm e3 e2
        (by rw [k2, k1, o3.1, o2.1]; cases x.2 <;> cases y.2 <;> cases z.2 <;> rfl)
        (by rw [k1, k3, o1.2, o3.1]; cases x.2 <;> cases y.2 <;> cases z.2 <;> rfl)
    · exact exists_r3Move (a := a₁) (b := a₂) (c := a₃) hp (.refl _) hD' h1 h3 hc
        (fun σ _ _ _ _ _ _ => hkey σ ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) e1 e2 e3
        (by rw [k1, k2, o2.1, o3.1]; cases x.2 <;> cases y.2 <;> cases z.2 <;> rfl)
        (by rw [k2, k3, o1.1, o2.1]; cases x.2 <;> cases y.2 <;> cases z.2 <;> rfl)

end PlanarDiagram.HasGaussDiagram

end WKnot
