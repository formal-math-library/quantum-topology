/-
The order of the ends of disjoint chords of a periodic band with glued slits.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Chords of a band with glued slits

On either edge of a periodic band the gaps are `(G + 3/4, G + 5/4)` and the slits
`(G + 1/4, G + 3/4)`, and the slits of the two edges are glued by the height. Disjoint chords
across keep their order, and those back to their edge are nested and enclose no end of one
across. A piece is a chord across, with one back at either end that is on a slit, or one back, or
two that meet on the slits, and then its ends are in neighbouring holes.

Read the place of an end in its gap upwards on the left edge and downwards on the right: the
starts of the pieces across and of those round a slit come before the ends, in either the pieces
across are in the order of their heights, and those round a slit are nested.

## Main definitions

* `Manifold3.SeifertIsotopy.IsBandChords`: the chords.
* `Manifold3.SeifertIsotopy.IsBandStart`: an end of a piece across, with its hole and place.
* `Manifold3.SeifertIsotopy.IsBandLoop`: a piece round a slit, with its places.

## Main results

* `Manifold3.SeifertIsotopy.IsBandChords.start_lt`
* `Manifold3.SeifertIsotopy.IsBandChords.start_mem`
* `Manifold3.SeifertIsotopy.IsBandChords.loop_mem`
* `Manifold3.SeifertIsotopy.IsBandChords.loop_nested`

This file contains lemmas and auxiliary definitions only.
-/

open Set

namespace Manifold3.SeifertIsotopy

/-- The heights of the ends of disjoint chords of a periodic band: `A` of those across, `C r`, the
lower first, of those back to the edge `r`. -/
structure IsBandChords (A : Set (ℝ × ℝ)) (C : Bool → Set (ℝ × ℝ)) : Prop where
  /-- The translates of chords across are among them. -/
  across_add : ∀ p ∈ A, ∀ n : ℤ, (p.1 + n, p.2 + n) ∈ A
  /-- The translates of chords back are among them. -/
  chord_add : ∀ r, ∀ p ∈ C r, ∀ n : ℤ, (p.1 + n, p.2 + n) ∈ C r
  /-- Chords across keep their order. -/
  across_mono : ∀ p ∈ A, ∀ q ∈ A, p.1 < q.1 → p.2 < q.2
  /-- Chords across from one point are one. -/
  across_eq : ∀ p ∈ A, ∀ q ∈ A, p.1 = q.1 → p.2 = q.2
  /-- A chord back encloses no end of one across. -/
  across_out : ∀ r, ∀ p ∈ C r, ∀ q ∈ A, (bif r then q.2 else q.1) ∉ Icc p.1 p.2
  /-- Chords back are nested. -/
  chord_nest : ∀ r, ∀ p ∈ C r, ∀ q ∈ C r, p.1 < q.1 → q.1 ≤ p.2 → q.2 < p.2
  /-- Chords back from one point are one. -/
  chord_eq : ∀ r, ∀ p ∈ C r, ∀ q ∈ C r, p.1 = q.1 → p.2 = q.2

/-- A piece across has at the height `y` of its chord an end in the hole `G` with the place `σ`:
the point `y` of a gap, or the other end of the chord back to the edge `r` from the slit. -/
def IsBandStart (C : Bool → Set (ℝ × ℝ)) (r : Bool) (y : ℝ) (G : ℤ) (σ : ℝ) : Prop :=
  (y - G ∈ Ioo (3 / 4 : ℝ) (5 / 4) ∧ σ = y - G - 3 / 4) ∨
    ∃ g : ℝ, g - G ∈ Ioo (3 / 4 : ℝ) (5 / 4) ∧
      ((y - G ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ (y, g) ∈ C r ∧ σ = -(g - G - 3 / 4)) ∨
        (y - (G + 1) ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ (g, y) ∈ C r ∧ σ = 1 - (g - G - 3 / 4)))

/-- A piece round a slit from the hole below, at the place `μ`, to the one above, at `μ'`: one
chord back, or two from the two edges that meet on the slit. -/
def IsBandLoop (C : Bool → Set (ℝ × ℝ)) (μ μ' : ℝ) : Prop :=
  ∃ (r r' : Bool) (g g' : ℝ), g' ∈ Ioo (-1 / 4 : ℝ) (1 / 4) ∧ g ∈ Ioo (3 / 4 : ℝ) (5 / 4) ∧
    μ = (bif r then 1 - (g' + 1 / 4) else g' + 1 / 4) ∧
    μ' = (bif r' then 1 - (g - 3 / 4) else 1 + (g - 3 / 4)) ∧
    ((r' = r ∧ (g', g) ∈ C r) ∨
      r' = !r ∧ ∃ h ∈ Ioo (1 / 4 : ℝ) (3 / 4), (g', h) ∈ C r ∧ (h, g) ∈ C r')

private theorem eq_or_add_one_le {m n : ℤ} : m = n ∨ (m : ℝ) + 1 ≤ n ∨ (n : ℝ) + 1 ≤ m := by
  rcases lt_trichotomy m n with h | h | h
  exacts [.inr (.inl (by exact_mod_cast h)), .inl h, .inr (.inr (by exact_mod_cast h))]

namespace IsBandChords

variable {A : Set (ℝ × ℝ)} {C : Bool → Set (ℝ × ℝ)} {r : Bool} {G G' : ℤ}
  {y y' z σ σ' μ μ' ν ν' : ℝ}

/-- The mirror of the band. -/
theorem mirror (h : IsBandChords A C) :
    IsBandChords (Prod.swap ⁻¹' A) fun r => C !r where
  across_add p hp n := h.across_add _ hp n
  chord_add r := h.chord_add !r
  across_mono p hp q hq hlt := by
    rcases lt_trichotomy p.2 q.2 with g | g | g
    · exact g
    · exact absurd (h.across_eq _ hp _ hq g) hlt.ne
    · exact absurd (h.across_mono _ hq _ hp g) hlt.le.not_gt
  across_eq p hp q hq he := by
    rcases lt_trichotomy p.2 q.2 with g | g | g
    · exact absurd he (h.across_mono _ hp _ hq g).ne
    · exact g
    · exact absurd he.symm (h.across_mono _ hq _ hp g).ne
  across_out r p hp q hq := by
    have := h.across_out (!r) p hp q.swap hq
    cases r <;> simpa using this
  chord_nest r := h.chord_nest !r
  chord_eq r := h.chord_eq !r

/-- A piece round a slit in the mirror. -/
theorem loop_mirror (hl : IsBandLoop C μ μ') :
    IsBandLoop (fun r => C !r) (1 - μ) (2 - μ') := by
  obtain ⟨r, r', g, g', h₁, h₂, rfl, rfl, h⟩ := hl
  refine ⟨!r, !r', g, g', h₁, h₂, ?_, ?_, ?_⟩
  · cases r <;> simp
  · cases r' <;> simp <;> ring
  · rcases h with ⟨rfl, h⟩ | ⟨rfl, h₀, hh₀, ha, hb⟩
    · exact .inl ⟨rfl, by simpa using h⟩
    · exact .inr ⟨by simp, h₀, hh₀, by simpa using ha, by simpa using hb⟩

/-- In a gap the ends of chords from below are below those of chords from above. -/
private theorem low_lt_high (h : IsBandChords A C) {P g g' Q : ℝ} (hg : (P, g) ∈ C r)
    (hg' : (g', Q) ∈ C r) (hP : P ≤ G + 3 / 4) (hgG : g - G ∈ Ioo (3 / 4 : ℝ) (5 / 4))
    (hgG' : g' - G' ∈ Ioo (3 / 4 : ℝ) (5 / 4)) (hQ : G' + 5 / 4 ≤ Q) : g - G < g' - G' := by
  by_contra hle
  have := h.chord_nest r _ hg _ (h.chord_add r _ hg' (G - G'))
    (by push_cast; linarith [hgG'.1]) (by push_cast; linarith)
  push_cast at this
  linarith [hgG.2]

/-- In a gap the ends of chords across are above those of chords from below. -/
private theorem low_lt_across (h : IsBandChords A C) {p : ℝ × ℝ} (hp : p ∈ A) {P g x : ℝ}
    (hx : x = bif r then p.2 else p.1) (hg : (P, g) ∈ C r) (hP : P ≤ G + 3 / 4)
    (hxG : x - G' ∈ Ioo (3 / 4 : ℝ) (5 / 4)) : g - G < x - G' := by
  by_contra hle
  refine h.across_out r _ hg _ (h.across_add _ hp (G - G')) ?_
  subst hx
  cases r <;> simp at hxG hle ⊢ <;> constructor <;> linarith [hxG.1]

/-- In a gap the ends of chords across are below those of chords from above. -/
private theorem across_lt_high (h : IsBandChords A C) {p : ℝ × ℝ} (hp : p ∈ A) {g' Q x : ℝ}
    (hx : x = bif r then p.2 else p.1) (hg : (g', Q) ∈ C r) (hQ : G + 5 / 4 ≤ Q)
    (hxG : x - G' ∈ Ioo (3 / 4 : ℝ) (5 / 4)) : x - G' < g' - G := by
  by_contra hle
  refine h.across_out r _ hg _ (h.across_add _ hp (G - G')) ?_
  subst hx
  cases r <;> simp at hxG hle ⊢ <;> constructor <;> linarith [hxG.2]

/-- **The ends are in the order of their heights.** -/
theorem start_lt (h : IsBandChords A C) (hy : IsBandStart C r y G σ)
    (hy' : IsBandStart C r y' G' σ') (hlt : y < y') : (G : ℝ) + σ < G' + σ' := by
  rcases hy with ⟨⟨a₁, a₂⟩, rfl⟩ |
      ⟨g, ⟨b₁, b₂⟩, ⟨⟨a₁, a₂⟩, hg, rfl⟩ | ⟨⟨a₁, a₂⟩, hg, rfl⟩⟩ <;>
    rcases hy' with ⟨⟨c₁, c₂⟩, rfl⟩ |
      ⟨g', ⟨d₁, d₂⟩, ⟨⟨c₁, c₂⟩, hg', rfl⟩ | ⟨⟨c₁, c₂⟩, hg', rfl⟩⟩
  · rcases eq_or_add_one_le (m := G) (n := G') with rfl | e | e <;> linarith
  · rcases eq_or_add_one_le (m := G) (n := G') with rfl | e | e <;> linarith
  · rcases eq_or_add_one_le (m := G) (n := G') with rfl | e | e <;> linarith
  · rcases eq_or_add_one_le (m := G) (n := G') with rfl | e | e <;> linarith
  · rcases eq_or_add_one_le (m := G) (n := G') with rfl | e | e <;> try linarith
    have := h.chord_nest r _ hg _ hg' hlt (by linarith)
    linarith
  · rcases eq_or_add_one_le (m := G) (n := G' + 1) with rfl | e | e
    · have := h.chord_nest r _ hg' _ hg (by push_cast at *; linarith) hlt.le
      push_cast at *
      linarith
    · rcases eq_or_add_one_le (m := G) (n := G') with rfl | e' | e' <;> push_cast at * <;> linarith
    · push_cast at e; linarith
  · rcases eq_or_add_one_le (m := G) (n := G') with rfl | e | e <;> linarith
  · rcases eq_or_add_one_le (m := G + 1) (n := G') with e₀ | e | e
    · subst e₀
      push_cast at *
      by_contra hle
      have := h.chord_nest r _ hg' _ (h.chord_add r _ hg 1) (by push_cast; linarith)
        (by push_cast; linarith)
      push_cast at this
      linarith
    · push_cast at e; linarith
    · push_cast at e
      rcases eq_or_add_one_le (m := G) (n := G') with rfl | e' | e' <;> linarith
  · rcases eq_or_add_one_le (m := G) (n := G') with rfl | e | e <;> try linarith
    by_contra hle
    rcases (show g ≤ g' by linarith).eq_or_lt with f | f
    · exact hlt.ne (h.chord_eq r _ hg _ hg' f)
    · have := h.chord_nest r _ hg _ hg' f (by linarith)
      linarith

/-- The places of the ends on one edge lie in less than a period. -/
theorem start_sub_lt (h : IsBandChords A C) (hy : IsBandStart C r y G σ)
    (hy' : IsBandStart C r y' G' σ') : σ - σ' < 1 := by
  rcases hy with ⟨⟨a₁, a₂⟩, rfl⟩ |
      ⟨g, ⟨b₁, b₂⟩, ⟨⟨a₁, a₂⟩, hg, rfl⟩ | ⟨⟨a₁, a₂⟩, hg, rfl⟩⟩ <;>
    rcases hy' with ⟨⟨c₁, c₂⟩, rfl⟩ |
      ⟨g', ⟨d₁, d₂⟩, ⟨⟨c₁, c₂⟩, hg', rfl⟩ | ⟨⟨c₁, c₂⟩, hg', rfl⟩⟩ <;> try linarith
  have := h.low_lt_high hg' hg (G := G') (G' := G) (by linarith) ⟨d₁, d₂⟩ ⟨b₁, b₂⟩ (by linarith)
  linarith

/-- **Starts before ends**: with the ends of the pieces across read in the mirror, the two places
add up to more than nothing and less than one. -/
theorem start_mem (h : IsBandChords A C) {p q : ℝ × ℝ} (hp : p ∈ A) (hq : q ∈ A)
    (hy : IsBandStart C true p.1 G σ) (hz : IsBandStart C false q.2 G' σ') :
    σ + σ' ∈ Ioo (0 : ℝ) 1 := by
  rcases hy with ⟨⟨a₁, a₂⟩, rfl⟩ |
      ⟨g, ⟨b₁, b₂⟩, ⟨⟨a₁, a₂⟩, hg, rfl⟩ | ⟨⟨a₁, a₂⟩, hg, rfl⟩⟩ <;>
    rcases hz with ⟨⟨c₁, c₂⟩, rfl⟩ |
      ⟨g', ⟨d₁, d₂⟩, ⟨⟨c₁, c₂⟩, hg', rfl⟩ | ⟨⟨c₁, c₂⟩, hg', rfl⟩⟩
  · constructor <;> linarith
  · have := h.low_lt_across hp (x := p.1) (r := false) rfl hg' (G := G') (G' := G) (by linarith)
      ⟨a₁, a₂⟩
    constructor <;> linarith
  · have := h.across_lt_high hp (x := p.1) (r := false) rfl hg' (G := G') (G' := G)
      (by linarith) ⟨a₁, a₂⟩
    constructor <;> linarith
  · have := h.low_lt_across hq (x := q.2) (r := true) rfl hg (G := G) (G' := G') (by linarith)
      ⟨c₁, c₂⟩
    constructor <;> linarith
  · exfalso
    have o₁ := h.across_out false _ hg' _ (h.across_add _ hp (G' - G))
    have o₂ := h.across_out true _ hg _ (h.across_add _ hq (G - G'))
    simp at o₁ o₂
    rcases le_or_gt (p.1 - G) (q.2 - G') with f | f
    · linarith [o₂ (by linarith)]
    · linarith [o₁ (by linarith)]
  · constructor <;> linarith
  · have := h.across_lt_high hq (x := q.2) (r := true) rfl hg (G := G) (G' := G') (by linarith)
      ⟨c₁, c₂⟩
    constructor <;> linarith
  · constructor <;> linarith
  · exfalso
    have o₁ := h.across_out false _ hg' _ (h.across_add _ hp (G' - G))
    have o₂ := h.across_out true _ hg _ (h.across_add _ hq (G - G'))
    simp at o₁ o₂
    rcases le_or_gt (p.1 - G) (q.2 - G') with f | f
    · linarith [o₁ (by linarith)]
    · linarith [o₂ (by linarith)]

/-- A start and a piece round a slit: the start is first, and less than a period before. -/
theorem start_lt_loop (h : IsBandChords A C) {p : ℝ × ℝ} (hp : p ∈ A)
    (hy : IsBandStart C true p.1 G σ) (hl : IsBandLoop C μ μ') :
    (σ < μ ∧ μ < σ + 1) ∧ σ < μ' ∧ μ' < σ + 1 := by
  obtain ⟨r, r', g, g', ⟨e₁, e₂⟩, ⟨f₁, f₂⟩, rfl, rfl, hchord⟩ := hl
  obtain ⟨E, E', hlow, hE', hhigh, hE⟩ : ∃ E E', (E', g) ∈ C r' ∧ E' ≤ 3 / 4 ∧ (g', E) ∈ C r ∧
      1 / 4 ≤ E := by
    rcases hchord with ⟨rfl, hc⟩ | ⟨-, e, ⟨q₁, q₂⟩, hc, hc'⟩
    exacts [⟨g, g', hc, by linarith, hc, by linarith⟩, ⟨e, e, hc', q₂.le, hc, q₁.le⟩]
  rcases hy with ⟨⟨a₁, a₂⟩, rfl⟩ |
      ⟨gS, ⟨b₁, b₂⟩, ⟨⟨a₁, a₂⟩, hS, rfl⟩ | ⟨⟨a₁, a₂⟩, hS, rfl⟩⟩
  · cases r <;> cases r' <;> simp only [cond_true, cond_false] <;>
      refine ⟨⟨?_, by linarith⟩, by linarith, ?_⟩ <;> try linarith
    all_goals first
      | (have := h.low_lt_across hp (x := p.1) (r := false) rfl hlow (G := 0) (G' := G)
          (by push_cast; linarith) ⟨a₁, a₂⟩
         push_cast at this; linarith)
      | (have := h.across_lt_high hp (x := p.1) (r := false) rfl hhigh (G := -1) (G' := G)
          (by push_cast; linarith) ⟨a₁, a₂⟩
         push_cast at this; linarith)
  · -- a chord from the slit up to the gap
    have hS' := h.chord_add true _ hS (-G)
    have hp' := h.across_add _ hp (-G)
    push_cast at hS' hp'
    rcases hchord with ⟨rfl, hc⟩ | ⟨rfl, e, ⟨q₁, q₂⟩, hc, hc'⟩
    · cases r'
      · exact absurd ⟨show g' ≤ p.1 + -G by linarith, show p.1 + -G ≤ g by linarith⟩
          (h.across_out false _ hc _ hp')
      · simp only [cond_true]
        have := h.chord_nest true _ hc _ hS' (by simp; linarith) (by simp; linarith)
        simp at this
        refine ⟨⟨by linarith, ?_⟩, by linarith, by linarith⟩
        have := h.low_lt_high hS hhigh (G := G) (G' := -1) (by linarith) ⟨b₁, b₂⟩
          (by constructor <;> push_cast <;> linarith) (by push_cast; linarith)
        push_cast at this
        linarith
    · cases r <;> simp only [Bool.not_false, Bool.not_true, cond_true, cond_false] at hlow hc' ⊢
      · -- the chord below is on the edge without the start
        have o := h.across_out false _ hc _ hp'
        simp only [cond_false, mem_Icc, not_and, not_le] at o
        have hlt : e < p.1 + -G := by linarith [o (by linarith)]
        have := h.chord_nest true _ hc' _ hS' (by simpa using hlt) (by simp; linarith)
        simp at this
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · have o := h.across_out false _ hc' _ hp'
        simp only [cond_false, mem_Icc, not_and, not_le] at o
        have hlt : p.1 + -G < e := by
          rcases lt_or_ge (p.1 + -(G : ℝ)) e with k | k
          · exact k
          · linarith [o k]
        have := h.chord_nest true _ hc _ hS' (by simp; linarith) (by simpa using hlt.le)
        simp at this
        linarith
  · -- a chord from the gap up to the slit
    have hS' := h.chord_add true _ hS (-(G + 1))
    have hp' := h.across_add _ hp (-(G + 1))
    push_cast at hS' hp'
    have hlt' : ∀ {a b : ℝ}, (a, b) ∈ C true → gS + -(G + 1) ≤ a → a ≤ p.1 + -(G + 1) →
        p.1 + -(G + 1) < b → False := fun {a b} hab h₁ h₂ h₃ => by
      rcases h₁.eq_or_lt with k | k
      · have := h.chord_eq true _ hS' _ hab k
        simp at this
        linarith
      · have := h.chord_nest true _ hS' _ hab k h₂
        simp at this
        linarith
    rcases hchord with ⟨rfl, hc⟩ | ⟨rfl, e, ⟨q₁, q₂⟩, hc, hc'⟩
    · cases r'
      · exact absurd ⟨show g' ≤ p.1 + -(G + 1) by linarith, show p.1 + -(G + 1) ≤ g by linarith⟩
          (h.across_out false _ hc _ hp')
      · simp only [cond_true]
        have h1 : g' < gS + -(G + 1) := by
          by_contra hle
          exact hlt' hc (not_lt.1 hle) (by linarith) (by linarith)
        have := h.low_lt_high hlow hS (G := 0) (G' := G) (by push_cast; linarith)
          (by constructor <;> push_cast <;> linarith) ⟨b₁, b₂⟩ (by linarith)
        push_cast at this
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · cases r <;> simp only [Bool.not_false, Bool.not_true, cond_true, cond_false] at hlow hc' ⊢
      · have o := h.across_out false _ hc _ hp'
        simp only [cond_false, mem_Icc, not_and, not_le] at o
        have hlt : e < p.1 + -(G + 1) := by linarith [o (by linarith)]
        have := h.chord_nest true _ hS' _ hc' (by simp; linarith) (by simpa using hlt.le)
        simp at this
        linarith
      · have o := h.across_out false _ hc' _ hp'
        simp only [cond_false, mem_Icc, not_and, not_le] at o
        have hlt : p.1 + -(G + 1) < e := by
          rcases lt_or_ge (p.1 + -((G : ℝ) + 1)) e with k | k
          · exact k
          · linarith [o k]
        have h1 : g' < gS + -(G + 1) := by
          by_contra hle
          exact hlt' hc (not_lt.1 hle) (by linarith) hlt
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Two pieces round a slit: the ends below are first, and less than a period before. -/
theorem loop_mem (h : IsBandChords A C) (hl : IsBandLoop C μ μ') (hl' : IsBandLoop C ν ν') :
    μ < ν' ∧ ν' < μ + 1 ∧ μ - ν < 1 ∧ μ' - ν' < 1 := by
  obtain ⟨r, r', g, g', ⟨a₁, a₂⟩, ⟨b₁, b₂⟩, rfl, rfl, hc⟩ := hl
  obtain ⟨s, s', k, k', ⟨c₁, c₂⟩, ⟨d₁, d₂⟩, rfl, rfl, hd⟩ := hl'
  obtain ⟨E, hhigh, hE⟩ : ∃ E, (g', E) ∈ C r ∧ 1 / 4 ≤ E := by
    rcases hc with ⟨-, hc⟩ | ⟨-, e, ⟨q₁, -⟩, hc, -⟩
    exacts [⟨g, hc, by linarith⟩, ⟨e, hc, q₁.le⟩]
  obtain ⟨E', hlow, hE'⟩ : ∃ E', (E', k) ∈ C s' ∧ E' ≤ 3 / 4 := by
    rcases hd with ⟨e, hd⟩ | ⟨-, e, ⟨-, q₂⟩, -, hd⟩
    exacts [⟨k', by subst e; exact hd, by linarith⟩, ⟨e, hd, q₂.le⟩]
  have key : r = s' → k - 3 / 4 < g' + 1 / 4 := fun e => by
    subst e
    have := h.low_lt_high hlow hhigh (G := 0) (G' := -1) (by push_cast; linarith)
      (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
      (by push_cast; linarith)
    push_cast at this
    linarith
  cases r <;> cases r' <;> cases s <;> cases s' <;> simp only [cond_true, cond_false] at key ⊢ <;>
    first
    | exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    | exact ⟨by linarith [key (by simp)], by linarith [key (by simp)], by linarith, by linarith⟩

/-- **The pieces round a slit are nested.** -/
theorem loop_nested (h : IsBandChords A C) (hl : IsBandLoop C μ μ') (hl' : IsBandLoop C ν ν')
    (hlt : μ < ν) : ν' < μ' := by
  obtain ⟨r, r', g, g', ⟨a₁, a₂⟩, ⟨b₁, b₂⟩, rfl, rfl, hc⟩ := hl
  obtain ⟨s, s', k, k', ⟨c₁, c₂⟩, ⟨d₁, d₂⟩, rfl, rfl, hd⟩ := hl'
  have key : ∀ {r : Bool} {a b a' b' : ℝ}, (a, b) ∈ C r → (a', b') ∈ C r →
      (a < a' → a' ≤ b → b' < b) ∧ (a' < a → a ≤ b' → b < b') :=
    fun hab hab' => ⟨h.chord_nest _ _ hab _ hab', h.chord_nest _ _ hab' _ hab⟩
  rcases hc with ⟨rfl, hc⟩ | ⟨rfl, e, ⟨p₁, p₂⟩, hc, hc'⟩ <;>
    rcases hd with ⟨rfl, hd⟩ | ⟨rfl, f, ⟨q₁, q₂⟩, hd, hd'⟩
  · cases r' <;> cases s' <;> simp only [cond_true, cond_false] at hlt ⊢ <;> try linarith
    · linarith [(key hc hd).1 (by linarith) (by linarith)]
    · linarith [(key hc hd).2 (by linarith) (by linarith)]
  · cases r' <;> cases s <;>
      simp only [Bool.not_false, Bool.not_true, cond_true, cond_false] at hlt hd' ⊢ <;> try linarith
    · linarith [(key hc hd').1 (by linarith) (by linarith)]
    · linarith [(key hc hd).2 (by linarith) (by linarith)]
  · cases r <;> cases s' <;>
      simp only [Bool.not_false, Bool.not_true, cond_true, cond_false] at hlt hc' ⊢ <;> try linarith
    · linarith [(key hc hd).1 (by linarith) (by linarith)]
    · linarith [(key hd hc').1 (by linarith) (by linarith)]
  · cases r <;> cases s <;>
      simp only [Bool.not_false, Bool.not_true, cond_true, cond_false] at hlt hc' hd' ⊢ <;>
      try linarith
    · have h1 := (key hc hd).1 (by linarith) (by linarith)
      linarith [(key hc' hd').2 h1 (by linarith)]
    · rcases le_or_gt e f with l | l
      · linarith [(key hd hc').1 (by linarith) l]
      · linarith [(key hc hd').1 (by linarith) l.le]
    · have h1 := (key hc hd).2 (by linarith) (by linarith)
      linarith [(key hc' hd').1 h1 (by linarith)]

end IsBandChords

end Manifold3.SeifertIsotopy
