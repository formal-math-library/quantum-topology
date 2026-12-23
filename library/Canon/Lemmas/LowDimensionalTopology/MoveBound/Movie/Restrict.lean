/-
Deleting points of a movie.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Merge

/-!
# Deleting points of a movie

The chords at a set of points are erased from the pages and the points are taken out of the line.
An event that does not touch the points stays and a birth or death that touches them becomes idle.

## Main definitions

* `LowDimensionalTopology.Movie.erasePage`.

## Main results

* `LowDimensionalTopology.Movie.exists_restrict`: pages that fix a set of points make a movie on the others.
-/

open Finset Function

namespace LowDimensionalTopology.Movie

variable {M M' : ℕ} {f g : Fin M → Fin M} {S : Finset (Fin M)}

/-- The page with the chords at a set of points erased. -/
def erasePage (S : Finset (Fin M)) (f : Fin M → Fin M) (q : Fin M) : Fin M :=
  if q ∈ S ∨ f q ∈ S then q else f q

/-- The erased points are inactive. -/
theorem erasePage_of_mem {q : Fin M} (h : q ∈ S) : erasePage S f q = q := by
  simp [erasePage, h]

/-- A chord at an erased point is gone. -/
theorem erasePage_of_apply_mem {q : Fin M} (h : f q ∈ S) : erasePage S f q = q := by
  simp [erasePage, h]

/-- Another chord stays. -/
theorem erasePage_of_notMem {q : Fin M} (h : q ∉ S) (h' : f q ∉ S) : erasePage S f q = f q := by
  simp [erasePage, h, h']

/-- Erasing keeps the pairing symmetric. -/
theorem involutive_erasePage (hf : Involutive f) : Involutive (erasePage S f) := fun q => by
  by_cases h : q ∈ S ∨ f q ∈ S
  · simp [erasePage, h]
  · have h' : ¬(f q ∈ S ∨ f (f q) ∈ S) := by
      rw [hf q]
      tauto
    have e : erasePage S f q = f q := if_neg h
    rw [e, erasePage, if_neg h', hf q]

/-- Erasing makes no crossings. -/
theorem isNoncrossing_erasePage (hf : IsNoncrossing f) : IsNoncrossing (erasePage S f) := by
  intro a b h₁ h₂
  by_cases ha : a ∈ S ∨ f a ∈ S
  · simp only [erasePage, if_pos ha] at h₂
    exact absurd (h₁.trans h₂) (lt_irrefl a)
  · simp only [erasePage, if_neg ha] at h₂ ⊢
    by_cases hb : b ∈ S ∨ f b ∈ S
    · simp [hb, h₁, h₂]
    · simpa [hb] using hf a b h₁ h₂

/-- An event away from the erased points keeps its points and their chords. -/
theorem changed_erasePage_of_eq (hf : Involutive f) (hg : Involutive g)
    (h : ∀ a ∈ S, f a = g a) :
    changed (erasePage S f) (erasePage S g) = changed f g ∧
      ∀ q ∈ changed f g, erasePage S f q = f q ∧ erasePage S g q = g q := by
  have key : ∀ q, f q ≠ g q → erasePage S f q = f q ∧ erasePage S g q = g q := fun q hq => by
    have h₁ : q ∉ S := fun e => hq (h q e)
    refine ⟨erasePage_of_notMem h₁ fun e => hq ?_, erasePage_of_notMem h₁ fun e => hq ?_⟩
    · have := h _ e
      rw [hf] at this
      conv_rhs => rw [this]
      rw [hg]
    · have := h _ e
      rw [hg] at this
      conv_lhs => rw [← this]
      rw [hf]
  refine ⟨?_, fun q hq => key q (mem_changed.1 hq)⟩
  ext q
  simp only [mem_changed]
  refine ⟨fun hne e => hne ?_, fun hne => ?_⟩
  · simp [erasePage, e]
  · rw [(key q hne).1, (key q hne).2]
    exact hne

/-- An event away from the erased points keeps its kind. -/
theorem event_erasePage_of_eq (hf : Involutive f) (hg : Involutive g) (h : ∀ a ∈ S, f a = g a) :
    (IsBirth (erasePage S f) (erasePage S g) ↔ IsBirth f g) ∧
      (IsDeath (erasePage S f) (erasePage S g) ↔ IsDeath f g) ∧
      (IsSaddle (erasePage S f) (erasePage S g) ↔ IsSaddle f g) := by
  obtain ⟨hc, hv⟩ := changed_erasePage_of_eq hf hg h
  simp only [IsBirth, IsDeath, IsSaddle, hc]
  refine ⟨and_congr_right fun _ => forall₂_congr fun q hq => by rw [(hv q hq).1],
    and_congr_right fun _ => forall₂_congr fun q hq => by rw [(hv q hq).2],
    and_congr_right fun _ => forall₂_congr fun q hq => by rw [(hv q hq).1, (hv q hq).2]⟩

/-- A birth at an erased point becomes idle. -/
theorem changed_erasePage_of_isBirth (hf : Involutive f) (hg : Involutive g) (h : IsBirth f g)
    {a : Fin M} (ha : a ∈ S) (hac : a ∈ changed f g) :
    changed (erasePage S f) (erasePage S g) = ∅ := by
  obtain ⟨hset, -⟩ := h.changed_eq hf hg hac
  refine eq_empty_of_forall_notMem fun q hq => mem_changed.1 hq ?_
  by_cases hqc : q ∈ changed f g
  · have hfq := h.2 q hqc
    rw [hset, mem_insert, mem_singleton] at hqc
    rcases hqc with rfl | rfl
    · rw [erasePage_of_mem ha, erasePage_of_mem ha]
    · rw [erasePage_of_apply_mem (f := g) (by rwa [hg]), erasePage, hfq, ite_self]
  · rw [mem_changed, not_not] at hqc
    simp [erasePage, hqc]

/-- A death at an erased point becomes idle. -/
theorem changed_erasePage_of_isDeath (hf : Involutive f) (hg : Involutive g) (h : IsDeath f g)
    {a : Fin M} (ha : a ∈ S) (hac : a ∈ changed f g) :
    changed (erasePage S f) (erasePage S g) = ∅ := by
  rw [← changed_comm]
  exact changed_erasePage_of_isBirth hg hf (isBirth_swap_iff.2 h) ha (by rwa [changed_comm])

/-! ### Pages on fewer points -/

variable {T : ℕ}

/-- **Pages that fix a set of points make a movie on the other points.** -/
theorem exists_restrict (P : ZMod T → Fin M → Fin M) (S : Finset (Fin M))
    (hinv : ∀ k, Involutive (P k)) (hnc : ∀ k, IsNoncrossing (P k))
    (hfix : ∀ k, ∀ q ∈ S, P k q = q) (hstep : ∀ k, IsStep (P k) (P (k + 1)))
    (hact : ∀ q ∉ S, ∃ k, P k q ≠ q)
    (hstop : ∀ q ∉ S, ∀ k k', P k q ≠ q → P (k + 1) q = q → P k' q ≠ q → P (k' + 1) q = q →
      k = k') :
    ∃ (M' : ℕ) (m : Movie M' T) (e : Fin M' → Fin M), M' + S.card = M ∧ StrictMono e ∧
      (∀ q, (∃ r, e r = q) ↔ q ∉ S) ∧ ∀ k r, e (m.mate k r) = P k (e r) := by
  set e := Sᶜ.orderEmbOfFin rfl with he
  have hrange : ∀ q, (∃ r, e r = q) ↔ q ∉ S := fun q => by
    rw [← Set.mem_range, he, range_orderEmbOfFin]
    simp
  have hmem : ∀ k r, ∃ r', e r' = P k (e r) := fun k r => (hrange _).2 fun hS => by
    refine (hrange _).1 ⟨r, rfl⟩ ?_
    have := hfix k _ hS
    rw [hinv k] at this
    rwa [this]
  choose mate hmate using hmem
  have hout : ∀ k, ∀ y ∈ changed (P k) (P (k + 1)), ∃ r, e r = y := fun k y hy =>
    (hrange y).2 fun hS => mem_changed.1 hy (by rw [hfix k y hS, hfix _ y hS])
  have hne : ∀ r, e r ∉ S := fun r => (hrange _).1 ⟨r, rfl⟩
  let m : Movie Sᶜ.card T :=
    { mate := mate
      involutive := fun k r => e.injective (by rw [hmate, hmate, hinv k])
      noncrossing := fun k a b h₁ h₂ => by
        have := hnc k (e a) (e b) (e.strictMono h₁) (hmate k a ▸ e.strictMono h₂)
        rwa [← hmate, ← hmate, e.strictMono.lt_iff_lt, e.strictMono.lt_iff_lt] at this
      step := fun k => by
        obtain ⟨h₀, h₁, h₂, h₃⟩ := events_iff e.injective (hmate k) (hmate (k + 1)) (hout k)
        rcases hstep k with g | g | g | g
        · exact Or.inl (h₀.2 g)
        · exact Or.inr (Or.inl (h₁.2 g))
        · exact Or.inr (Or.inr (Or.inl (h₂.2 g)))
        · exact Or.inr (Or.inr (Or.inr (h₃.2 g)))
      exists_active := fun r => (hact _ (hne r)).imp fun k hk h => hk (by rw [← hmate, h])
      stop_unique := fun r k k' h₁ h₂ h₃ h₄ => hstop (e r) (hne r) k k'
        (hmate k r ▸ e.injective.ne h₁) (by rw [← hmate, h₂]) (hmate k' r ▸ e.injective.ne h₃)
        (by rw [← hmate, h₄]) }
  refine ⟨Sᶜ.card, m, e, ?_, e.strictMono, hrange, hmate⟩
  rw [card_compl, Fintype.card_fin]
  exact Nat.sub_add_cancel ((card_le_univ S).trans_eq (Fintype.card_fin M))

end LowDimensionalTopology.Movie
