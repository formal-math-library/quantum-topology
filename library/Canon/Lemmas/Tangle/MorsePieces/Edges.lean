/-
The cut of the arcs of a Morse tangle into edges at the interior critical points of the height.
-/
import Canon.Lemmas.Tangle.MorsePieces.Levels
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

/-!
# The edges of a Morse tangle

The critical points of the height in the interior of the arcs of a Morse tangle cut every arc
into finitely many edges, on the interior of which the height has no critical point.  The edges
are numbered arc after arc, and along each arc in the order of the parameter, so that the edge
after the edge `e` on its arc is the edge `e + 1`.

## Main definitions

* `TangleB.IsEdgeCut T strand a b`: the edges `e : Fin c`, the edge `e` being the part of the
  arc `strand e` between the parameters `a e < b e`, form such a cut of the arcs of `T`.

## Main results

* `TangleB.IsMorse.exists_isEdgeCut`: a Morse tangle has a cut into edges.
-/

open Set

namespace TangleB

variable {m : ℕ}

/-- The edges `e : Fin c`, the edge `e` being the part of the arc `strand e` of the tangle `T`
between the parameters `a e < b e`, cut the arcs of `T` at the critical points of the height in
their interior: the edges are numbered arc after arc and every arc has an edge; the first edge of
an arc starts at the parameter `0` and its last edge ends at the parameter `1`; the edge after
`e` on its arc is the edge `e + 1`, it starts where `e` ends and the height is critical there;
the height has no critical point inside an edge; and the edges of one arc follow each other. -/
structure IsEdgeCut (T : TangleB m 0) {c : ℕ} (strand : Fin c → Fin m) (a b : Fin c → ℝ) :
    Prop where
  /-- The edges are numbered arc after arc. -/
  strand_mono : Monotone strand
  /-- Every arc has an edge. -/
  strand_surj : Function.Surjective strand
  /-- The parameters of an edge. -/
  mem : ∀ e, 0 ≤ a e ∧ a e < b e ∧ b e ≤ 1
  /-- The first edge of an arc starts at the parameter `0`. -/
  first : ∀ e : Fin c, (∀ f : Fin c, (f : ℕ) + 1 = (e : ℕ) → strand f ≠ strand e) → a e = 0
  /-- The last edge of an arc ends at the parameter `1`. -/
  last : ∀ e : Fin c, (¬ ∃ h : (e : ℕ) + 1 < c, strand ⟨(e : ℕ) + 1, h⟩ = strand e) → b e = 1
  /-- The next edge of the arc starts at the end of the edge, a critical point of the height. -/
  tip : ∀ (e : Fin c) (h : (e : ℕ) + 1 < c), strand ⟨(e : ℕ) + 1, h⟩ = strand e →
    a ⟨(e : ℕ) + 1, h⟩ = b e ∧ deriv (T.arcHeight (strand e)) (b e) = 0
  /-- The height has no critical point inside an edge. -/
  regular : ∀ e, ∀ x ∈ Ioo (a e) (b e), deriv (T.arcHeight (strand e)) x ≠ 0
  /-- The edges of one arc follow each other. -/
  disjoint : ∀ e f, e < f → strand e = strand f → b e ≤ a f

/-- **The edges of a Morse tangle.**  The arcs of a Morse tangle are cut into finitely many edges
by the critical points of the height in their interior. -/
theorem IsMorse.exists_isEdgeCut {T : TangleB m 0} (hT : T.IsMorse) :
    ∃ (c : ℕ) (strand : Fin c → Fin m) (a b : Fin c → ℝ), T.IsEdgeCut strand a b := by
  classical
  -- the starts of the edges, in the lexicographic order
  set S : Set (Fin m ×ₗ ℝ) := {x | (ofLex x).2 = 0 ∨
    ((ofLex x).2 ∈ Ioo (0 : ℝ) 1 ∧ deriv (T.arcHeight (ofLex x).1) (ofLex x).2 = 0)} with hS
  have hfin : S.Finite := by
    refine (Set.finite_iUnion fun i : Fin m => ((Set.finite_singleton (0 : ℝ)).union
      (hT.finite_critical_arc i)).image fun s => toLex (i, s)).subset fun x hx => ?_
    refine mem_iUnion.2 ⟨(ofLex x).1, (ofLex x).2, ?_, rfl⟩
    rcases hx with h0 | ⟨h1, h2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨Ioo_subset_Icc_self h1, h2⟩
  set o := hfin.toFinset.orderIsoOfFin rfl with ho
  set c := hfin.toFinset.card with hc
  set strand : Fin c → Fin m := fun e => (ofLex (o e : Fin m ×ₗ ℝ)).1 with hstrand
  set a : Fin c → ℝ := fun e => (ofLex (o e : Fin m ×ₗ ℝ)).2 with ha
  have hmemS : ∀ e, a e = 0 ∨ (a e ∈ Ioo (0 : ℝ) 1 ∧ deriv (T.arcHeight (strand e)) (a e) = 0) :=
    fun e => hfin.mem_toFinset.1 (o e).2
  have hlt : ∀ e f, e < f → strand e < strand f ∨ (strand e = strand f ∧ a e < a f) :=
    fun e f h => Prod.Lex.lt_iff.1 (o.strictMono h)
  have hle : ∀ e f, e ≤ f → strand e ≤ strand f := fun e f h =>
    Prod.Lex.monotone_fst _ _ (o.monotone h)
  have hsurj : ∀ i s, (s = 0 ∨ (s ∈ Ioo (0 : ℝ) 1 ∧ deriv (T.arcHeight i) s = 0)) →
      ∃ e, strand e = i ∧ a e = s := by
    intro i s hs
    have hx : toLex (i, s) ∈ hfin.toFinset := hfin.mem_toFinset.2 hs
    refine ⟨o.symm ⟨toLex (i, s), hx⟩, ?_, ?_⟩
    · simp [hstrand]
    · simp [ha]
  have ha0 : ∀ e, 0 ≤ a e := fun e => by
    rcases hmemS e with h | h
    · exact h.ge
    · exact h.1.1.le
  have ha1 : ∀ e, a e < 1 := fun e => by
    rcases hmemS e with h | h
    · rw [h]; exact one_pos
    · exact h.1.2
  -- the end of an edge
  set b : Fin c → ℝ := fun e =>
    if h : ∃ h : (e : ℕ) + 1 < c, strand ⟨(e : ℕ) + 1, h⟩ = strand e then
      a ⟨(e : ℕ) + 1, h.choose⟩ else 1 with hb
  have hbtip : ∀ (e : Fin c) (h : (e : ℕ) + 1 < c), strand ⟨(e : ℕ) + 1, h⟩ = strand e →
      b e = a ⟨(e : ℕ) + 1, h⟩ := fun e h hs => by
    simp only [hb]
    rw [dif_pos ⟨h, hs⟩]
  have hblast : ∀ e : Fin c, (¬ ∃ h : (e : ℕ) + 1 < c, strand ⟨(e : ℕ) + 1, h⟩ = strand e) →
      b e = 1 := fun e h => by
    simp only [hb]
    rw [dif_neg h]
  have hsucc : ∀ (e : Fin c) (h : (e : ℕ) + 1 < c), e < ⟨(e : ℕ) + 1, h⟩ := fun e h =>
    Fin.lt_def.2 (Nat.lt_succ_self _)
  have hatip : ∀ (e : Fin c) (h : (e : ℕ) + 1 < c), strand ⟨(e : ℕ) + 1, h⟩ = strand e →
      a e < a ⟨(e : ℕ) + 1, h⟩ := fun e h hs => by
    rcases hlt e _ (hsucc e h) with h1 | h1
    · exact absurd hs.symm h1.ne
    · exact h1.2
  -- between two edges of one arc the edges lie on that arc
  have hsqueeze : ∀ (e f : Fin c), e < f → strand e = strand f →
      ∃ h : (e : ℕ) + 1 < c, strand ⟨(e : ℕ) + 1, h⟩ = strand e ∧
        (⟨(e : ℕ) + 1, h⟩ : Fin c) ≤ f := by
    intro e f hef hs
    have h : (e : ℕ) + 1 < c := lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.lt_def.1 hef)) f.2
    have h1 : (⟨(e : ℕ) + 1, h⟩ : Fin c) ≤ f := Fin.le_def.2 (Nat.succ_le_of_lt (Fin.lt_def.1 hef))
    exact ⟨h, le_antisymm (hs ▸ hle _ _ h1) (hle _ _ (hsucc e h).le), h1⟩
  refine ⟨c, strand, a, b, ⟨hle, fun i => ?_, fun e => ⟨ha0 e, ?_, ?_⟩, fun e hfirst => ?_,
    hblast, fun e h hs => ⟨(hbtip e h hs).symm, ?_⟩, fun e x hx hcrit => ?_,
    fun e f hef hs => ?_⟩⟩
  · obtain ⟨e, he, -⟩ := hsurj i 0 (Or.inl rfl)
    exact ⟨e, he⟩
  · by_cases h : ∃ h : (e : ℕ) + 1 < c, strand ⟨(e : ℕ) + 1, h⟩ = strand e
    · obtain ⟨h, hs⟩ := h
      rw [hbtip e h hs]
      exact hatip e h hs
    · rw [hblast e h]
      exact ha1 e
  · by_cases h : ∃ h : (e : ℕ) + 1 < c, strand ⟨(e : ℕ) + 1, h⟩ = strand e
    · obtain ⟨h, hs⟩ := h
      rw [hbtip e h hs]
      exact (ha1 _).le
    · rw [hblast e h]
  · by_contra h0
    obtain ⟨e₀, hs₀, ha₀⟩ := hsurj (strand e) 0 (Or.inl rfl)
    have hne : e₀ ≠ e := fun h => h0 (h ▸ ha₀)
    have hlt' : e₀ < e := by
      refine lt_of_le_of_ne (not_lt.1 fun h => ?_) hne
      rcases hlt e e₀ h with h1 | h1
      · exact h1.ne hs₀.symm
      · rw [ha₀] at h1
        exact not_lt.2 (ha0 e) h1.2
    obtain ⟨h, hs, hle'⟩ := hsqueeze e₀ e hlt' hs₀
    have hpos : 0 < (e : ℕ) := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.1 hlt')
    have hf : (e : ℕ) - 1 < c := lt_of_le_of_lt (Nat.sub_le _ _) e.2
    have hfe : (⟨(e : ℕ) - 1, hf⟩ : Fin c) < e := Fin.lt_def.2 (Nat.sub_lt hpos one_pos)
    have he₀f : e₀ ≤ ⟨(e : ℕ) - 1, hf⟩ := Fin.le_def.2 (Nat.le_sub_one_of_lt (Fin.lt_def.1 hlt'))
    refine hfirst ⟨(e : ℕ) - 1, hf⟩ (Nat.sub_add_cancel hpos) ?_
    exact le_antisymm (hle _ _ hfe.le) (hs₀ ▸ hle _ _ he₀f)
  · have h1 := hatip e h hs
    rcases hmemS ⟨(e : ℕ) + 1, h⟩ with h2 | h2
    · rw [h2] at h1
      exact absurd h1 (not_lt.2 (ha0 e))
    · rw [hbtip e h hs, ← hs]
      exact h2.2
  · have hb1 : b e ≤ 1 := by
      by_cases h : ∃ h : (e : ℕ) + 1 < c, strand ⟨(e : ℕ) + 1, h⟩ = strand e
      · obtain ⟨h, hs⟩ := h
        rw [hbtip e h hs]
        exact (ha1 _).le
      · rw [hblast e h]
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt (ha0 e) hx.1, lt_of_lt_of_le hx.2 hb1⟩
    obtain ⟨e₁, hs₁, ha₁⟩ := hsurj (strand e) x (Or.inr ⟨hx01, hcrit⟩)
    have hlt' : e < e₁ := by
      have hne : e ≠ e₁ := fun h => by
        rw [← h] at ha₁
        exact hx.1.ne ha₁
      refine lt_of_le_of_ne (not_lt.1 fun h => ?_) hne
      rcases hlt e₁ e h with h1 | h1
      · exact h1.ne hs₁
      · rw [ha₁] at h1
        exact not_lt.2 hx.1.le h1.2
    obtain ⟨h, hs, hle'⟩ := hsqueeze e e₁ hlt' hs₁.symm
    have h2 : a ⟨(e : ℕ) + 1, h⟩ ≤ x := by
      rcases eq_or_lt_of_le hle' with h3 | h3
      · rw [h3, ha₁]
      · rcases hlt _ _ h3 with h4 | h4
        · exact absurd (hs.trans hs₁.symm) h4.ne
        · rw [ha₁] at h4
          exact h4.2.le
    rw [hbtip e h hs] at hx
    exact not_lt.2 h2 hx.2
  · obtain ⟨h, hs', hle'⟩ := hsqueeze e f hef hs
    rw [hbtip e h hs']
    rcases eq_or_lt_of_le hle' with h3 | h3
    · rw [h3]
    · rcases hlt _ _ h3 with h4 | h4
      · exact absurd (hs'.trans hs) h4.ne
      · exact h4.2.le

namespace IsEdgeCut

variable {T : TangleB m 0} {c : ℕ} {strand : Fin c → Fin m} {a b : Fin c → ℝ}

/-- The end of an edge that is followed by another edge of its arc is an interior parameter of
the arc. -/
theorem tip_mem_Ioo (hE : T.IsEdgeCut strand a b) (e : Fin c) (h : (e : ℕ) + 1 < c)
    (hs : strand ⟨(e : ℕ) + 1, h⟩ = strand e) : b e ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨lt_of_le_of_lt (hE.mem e).1 (hE.mem e).2.1, ?_⟩
  rw [← (hE.tip e h hs).1]
  exact lt_of_lt_of_le (hE.mem _).2.1 (hE.mem _).2.2

/-- The parameters inside an edge are interior parameters of the arc. -/
theorem Ioo_subset (hE : T.IsEdgeCut strand a b) (e : Fin c) : Ioo (a e) (b e) ⊆ Ioo (0 : ℝ) 1 :=
  fun _ hx => ⟨lt_of_le_of_lt (hE.mem e).1 hx.1, lt_of_lt_of_le hx.2 (hE.mem e).2.2⟩

/-- Two different edges of one arc have no parameter in common, also not their ends as far as
the closed edge `[a e, b e]` and the open edge `(a f, b f)` are concerned. -/
theorem eq_of_mem_of_mem (hE : T.IsEdgeCut strand a b) {e f : Fin c} (hs : strand e = strand f)
    {x : ℝ} (hx : x ∈ Ioo (a e) (b e)) (hx' : x ∈ Icc (a f) (b f)) : e = f := by
  rcases lt_trichotomy e f with h | h | h
  · exact absurd (lt_of_lt_of_le hx.2 ((hE.disjoint e f h hs).trans hx'.1)) (lt_irrefl _)
  · exact h
  · exact absurd (lt_of_le_of_lt (hx'.2.trans (hE.disjoint f e h hs.symm)) hx.1) (lt_irrefl _)

/-- An edge is determined by its arc and its end. -/
theorem eq_of_end_eq (hE : T.IsEdgeCut strand a b) {e f : Fin c} (hs : strand e = strand f)
    (hb : b e = b f) : e = f := by
  rcases lt_trichotomy e f with h | h | h
  · have := (hE.disjoint e f h hs).trans_lt (hE.mem f).2.1
    exact absurd (hb ▸ this) (lt_irrefl _)
  · exact h
  · have := (hE.disjoint f e h hs.symm).trans_lt (hE.mem e).2.1
    exact absurd (hb ▸ this) (lt_irrefl _)

end IsEdgeCut

end TangleB
