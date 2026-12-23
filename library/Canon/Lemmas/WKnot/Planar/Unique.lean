/-
A planar diagram of a long virtual knot has only one Gauss diagram.
-/
import Canon.Lemmas.WKnot.Planar.Colourings

/-!
# The Gauss diagram of a planar diagram is unique

Two readings of the same diagram give a colouring of its strands: one colour where the labels agree,
the other one elsewhere.  There is only one colouring, so all labels agree.
-/

namespace WKnot

namespace PlanarSlice

variable {ι κ : Type*} {g : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} {g' : List ((κ × ℤˣ) ⊕ (κ × ℤˣ))}
  {w : List PlanarSlice} {R R' S S' : List (ℕ × Bool)} {cs : List (ι × ℤˣ)} {cs' : List (κ × ℤˣ)}
  {A B : List Bool} {p : ℕ}

/-- The colours of two rows: `false` where their labels agree. -/
def compareRows (R R' : List (ℕ × Bool)) : List Bool :=
  List.zipWith (fun x y => !decide (x = y)) R R'

theorem compareRows_append {A A' B B' : List (ℕ × Bool)} (h : A.length = A'.length) :
    compareRows (A ++ B) (A' ++ B') = compareRows A A' ++ compareRows B B' :=
  List.zipWith_append h

theorem compareRows_cons (x y : ℕ × Bool) (R R' : List (ℕ × Bool)) :
    compareRows (x :: R) (y :: R') = (!decide (x = y)) :: compareRows R R' := rfl

theorem length_compareRows {A A' : List (ℕ × Bool)} (h : A.length = A'.length) :
    (compareRows A A').length = A.length := by
  simp [compareRows, h]

theorem compareRows_self (R : List (ℕ × Bool)) : compareRows R R = R.map fun _ => false := by
  induction R with
  | nil => rfl
  | cons x R ih => rw [compareRows_cons, ih]; simp

theorem below_inj {s t : ℕ} {u v : Bool} : below s u = below t v ↔ s = t ∧ u = v := by
  cases u <;> cases v <;> simp [below]

theorem above_inj {s t : ℕ} {u v : Bool} : above s u = above t v ↔ s = t ∧ u = v := by
  cases u <;> cases v <;> simp [above]

/-- Two readings of a diagram give a colouring. -/
theorem colourings_compareRows_pos (hr : Reads g w R S cs) (hr' : Reads g' w R' S' cs')
    (h : R.length = R'.length) : 0 < colourings w (compareRows R R') := by
  induction w generalizing R R' cs cs' with
  | nil => exact one_pos
  | cons s w ih =>
    cases s with
    | min p =>
      obtain ⟨A, B, t, u, hA, rfl, hr⟩ := hr
      obtain ⟨A', B', t', u', hA', rfl, hr'⟩ := hr'
      have hAA := hA.trans hA'.symm
      have h1 := ih hr hr' (by simp at h ⊢; omega)
      rw [compareRows_append hAA, compareRows_cons, compareRows_cons] at h1
      rw [compareRows_append hAA, colourings_min ((length_compareRows hAA).trans hA)]
      have e : (!decide ((t, !u) = (t', !u'))) = !decide ((t, u) = (t', u')) := by
        simp [Prod.ext_iff]
      rw [e] at h1
      cases hc : !decide ((t, u) = (t', u')) <;> rw [hc] at h1 <;> omega
    | max p =>
      obtain ⟨A, B, t, u, hA, rfl, hr⟩ := hr
      obtain ⟨A', B', t', u', hA', rfl, hr'⟩ := hr'
      have hAA := hA.trans hA'.symm
      have h1 := ih hr hr' (by simp at h ⊢; omega)
      rw [compareRows_append hAA] at h1
      rw [compareRows_append hAA, compareRows_cons, compareRows_cons,
        colourings_max ((length_compareRows hAA).trans hA), if_pos (by simp [Prod.ext_iff])]
      exact h1
    | cross p o =>
      cases o with
      | none =>
        obtain ⟨A, B, x, y, hA, rfl, hr⟩ := hr
        obtain ⟨A', B', x', y', hA', rfl, hr'⟩ := hr'
        have hAA := hA.trans hA'.symm
        have h1 := ih hr hr' (by simp at h ⊢; omega)
        rw [compareRows_append hAA, compareRows_cons, compareRows_cons] at h1 ⊢
        rwa [colourings_cross ((length_compareRows hAA).trans hA)]
      | some b =>
        obtain ⟨A, B, s, t, u, v, a, cs, hA, rfl, rfl, -, -, -, hr⟩ := hr
        obtain ⟨A', B', s', t', u', v', a', cs', hA', rfl, rfl, -, -, -, hr'⟩ := hr'
        have hAA := hA.trans hA'.symm
        have h1 := ih hr hr' (by simp at h ⊢; omega)
        rw [compareRows_append hAA, compareRows_cons, compareRows_cons] at h1 ⊢
        rw [colourings_cross ((length_compareRows hAA).trans hA)]
        simpa only [below_inj, above_inj] using h1

/-- The arrow `a` of `g` and the arrow `a'` of `g'` have the same sign and the same two places. -/
def SamePlaces (g : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) (g' : List ((κ × ℤˣ) ⊕ (κ × ℤˣ))) (a : ι × ℤˣ)
    (a' : κ × ℤˣ) : Prop :=
  a.2 = a'.2 ∧ ∃ s t : ℕ, g[s]? = some (.inl a) ∧ g[t]? = some (.inr a) ∧
    g'[s]? = some (.inl a') ∧ g'[t]? = some (.inr a')

/-- Two readings of a diagram agree, if the strands have only one colouring. -/
theorem Reads.eq_of_colourings (hr : Reads g w R S cs) (hr' : Reads g' w R S' cs')
    (h : colourings w (R.map fun _ => false) = 1) :
    S = S' ∧ List.Forall₂ (SamePlaces g g') cs cs' := by
  induction w generalizing R cs cs' with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact ⟨rfl, .nil⟩
  | cons s w ih =>
    cases s with
    | min p =>
      obtain ⟨A, B, t, u, hA, rfl, hr⟩ := hr
      obtain ⟨A', B', t', u', hA', hR, hr'⟩ := hr'
      obtain ⟨rfl, rfl⟩ := List.append_inj hR (hA.trans hA'.symm)
      rw [List.map_append, colourings_min (by simpa using hA)] at h
      have h1 := colourings_compareRows_pos hr hr rfl
      have h2 := colourings_compareRows_pos hr hr' (by simp)
      rw [compareRows_self, List.map_append, List.map_cons, List.map_cons] at h1
      rw [compareRows_append rfl, compareRows_cons, compareRows_cons, compareRows_self,
        compareRows_self] at h2
      by_cases e : (t, u) = (t', u')
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ih hr hr' (by simp only [List.map_append, List.map_cons]; omega)
      · have e' : (t, !u) ≠ (t', !u') := fun h => e (by simpa [Prod.ext_iff] using h)
        rw [decide_eq_false e, decide_eq_false e', Bool.not_false] at h2
        omega
    | max p =>
      obtain ⟨A, B, t, u, hA, rfl, hr⟩ := hr
      obtain ⟨A', B', t', u', hA', hR, hr'⟩ := hr'
      obtain ⟨rfl, hB⟩ := List.append_inj hR (hA.trans hA'.symm)
      obtain ⟨-, -, rfl⟩ : (t, u) = (t', u') ∧ (t, !u) = (t', !u') ∧ B = B' := by simpa using hB
      rw [List.map_append, List.map_cons, List.map_cons, colourings_max (by simpa using hA),
        if_pos rfl, ← List.map_append] at h
      exact ih hr hr' h
    | cross p o =>
      cases o with
      | none =>
        obtain ⟨A, B, x, y, hA, rfl, hr⟩ := hr
        obtain ⟨A', B', x', y', hA', hR, hr'⟩ := hr'
        obtain ⟨rfl, hB⟩ := List.append_inj hR (hA.trans hA'.symm)
        obtain ⟨rfl, rfl, rfl⟩ : x = x' ∧ y = y' ∧ B = B' := by simpa using hB
        rw [List.map_append, List.map_cons, List.map_cons,
          colourings_cross (by simpa using hA)] at h
        exact ih hr hr' (by simpa using h)
      | some b =>
        obtain ⟨A, B, s, t, u, v, a, cs, hA, rfl, rfl, h1, h2, h3, hr⟩ := hr
        obtain ⟨A', B', s', t', u', v', a', cs', hA', hR, rfl, h1', h2', h3', hr'⟩ := hr'
        obtain ⟨rfl, hB⟩ := List.append_inj hR (hA.trans hA'.symm)
        simp only [List.cons.injEq, below_inj] at hB
        obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := hB
        rw [List.map_append, List.map_cons, List.map_cons,
          colourings_cross (by simpa using hA)] at h
        obtain ⟨h4, h5⟩ := ih hr hr' (by simpa using h)
        refine ⟨h4, .cons ⟨h3.trans h3'.symm, ?_⟩ h5⟩
        cases b
        · exact ⟨t, s, h2, h1, h2', h1'⟩
        · exact ⟨s, t, h1, h2, h1', h2'⟩

end PlanarSlice

open PlanarSlice

/-- In related lists each entry of the first has a related entry in the second. -/
theorem exists_mem_of_forall₂ {α β : Type*} {r : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ r l l') {a : α} (ha : a ∈ l) : ∃ b ∈ l', r a b := by
  induction h with
  | nil => simp at ha
  | cons h _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, by simp, h⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- A Gauss diagram is determined by the places and the signs of its arrows. -/
theorem LongGaussDiagram.eq_of_samePlaces {G G' : LongGaussDiagram}
    (hl : G.word.length = G'.word.length)
    (h : ∀ a ∈ tails G.word, ∃ a', SamePlaces G.word G'.word a a') : G = G' := by
  classical
  set f : ℕ × ℤˣ → ℕ × ℤˣ := fun a =>
    if h : ∃ a', SamePlaces G.word G'.word a a' then h.choose else a with hf
  have h1 : ∀ a ∈ tails G.word, SamePlaces G.word G'.word a (f a) := fun a ha => by
    rw [hf]
    simp only [dif_pos (h a ha)]
    exact (h a ha).choose_spec
  have h2 : ∀ a, (f a).2 = a.2 := fun a => by
    rw [hf]
    simp only
    split_ifs with h3
    · exact h3.choose_spec.1.symm
    · rfl
  have inj : ∀ {w : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))}, Valid w → ∀ {s t : ℕ} {l}, w[s]? = some l →
      w[t]? = some l → s = t := by
    intro w hw s t l hs ht
    obtain ⟨hs', hs⟩ := List.getElem?_eq_some_iff.1 hs
    obtain ⟨ht', ht⟩ := List.getElem?_eq_some_iff.1 ht
    exact (hw.nodup.getElem_inj_iff).1 (hs.trans ht.symm)
  have h3 : G'.word = G.word.map (Sum.map f f) := by
    refine List.ext_getElem? fun n => ?_
    rw [List.getElem?_map]
    cases hn : G.word[n]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hn
      exact List.getElem?_eq_none_iff.2 (hl ▸ hn)
    | some l =>
      have hm := List.mem_of_getElem? hn
      rcases l with a | a
      · obtain ⟨-, s, t, hs, ht, hs', ht'⟩ := h1 a (mem_tails.2 hm)
        rw [inj G.valid_word hn hs, hs']
        rfl
      · obtain ⟨-, s, t, hs, ht, hs', ht'⟩ := h1 a (mem_tails.2 (G.valid_word.inr_mem_iff.1 hm))
        rw [inj G.valid_word hn ht, ht']
        rfl
  have h4 : Set.InjOn f (arrows G.word) := fun a ha b hb e => by
    obtain ⟨-, s, -, hs, -, hs', -⟩ := h1 a (G.valid_word.mem_arrows_iff.1 ha)
    obtain ⟨-, t, -, ht, -, ht', -⟩ := h1 b (G.valid_word.mem_arrows_iff.1 hb)
    rw [← e] at ht'
    obtain rfl := inj G'.valid_word hs' ht'
    rw [ht] at hs
    simpa using hs.symm
  rw [← ofWord_word G, ← ofWord_word G', h3, ofWord_map f h2 _ h4]

/-- **A planar diagram has only one Gauss diagram.** -/
theorem PlanarDiagram.HasGaussDiagram.eq {D : PlanarDiagram} {G G' : LongGaussDiagram}
    (h : D.HasGaussDiagram G) (h' : D.HasGaussDiagram G') : G = G' := by
  obtain ⟨cs, hr, hp⟩ := h
  obtain ⟨cs', hr', hp'⟩ := h'
  obtain ⟨h1, h2⟩ := hr.eq_of_colourings hr' D.colourings_eq
  refine LongGaussDiagram.eq_of_samePlaces (by simpa using h1) fun a ha => ?_
  obtain ⟨a', -, h3⟩ := exists_mem_of_forall₂ h2 (hp.mem_iff.2 ha)
  exact ⟨a', h3⟩

end WKnot
