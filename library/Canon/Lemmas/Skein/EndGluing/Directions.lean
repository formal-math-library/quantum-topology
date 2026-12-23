/-
Coherent directions of pieces joined at their ends.
-/
import Canon.Lemmas.Skein.EndGluing.Itinerary
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Basic

/-!
# Directions of pieces joined at their ends

Finitely many pieces, each with two ends, some of whose ends are mated in pairs, can be given
directions such that mated ends are run through one after the other: at two mated ends one piece
comes in and the other goes out.  In signs: two pieces mated at their first ends, or at their
second ends, have opposite signs, and two pieces mated at a first and a second end have the same
sign.  This is the hypothesis of `Skein.RibbonSurgery.IsPieceSystem.exists_isPieceGluing`.  The
pieces are directed along the walks and the cycles of `Skein.EndGluing.exists_isItinerary`.

## Main result

* `Skein.EndGluing.exists_signs`: the signs.
-/

open Function

namespace Skein

namespace EndGluing

variable {P : Type*} {mate : P × Bool → Option (P × Bool)}

/-- In a walk or a cycle, an end mated with the end at which a run stops begins a run. -/
theorem mem_of_mate_flip {l : List (P × Bool)} (h : IsWalk mate l ∨ IsCycle mate l)
    {a b : P × Bool} (ha : a ∈ l) (hab : mate (flip a) = some b) : b ∈ l := by
  have key : ∀ {t : List (P × Bool)}, List.IsChain (fun a b => mate (flip a) = some b) t →
      a ∈ t → b ∈ t ∨ t.getLast? = some a := by
    intro t hc hat
    induction t with
    | nil => simp at hat
    | cons x t ih =>
      cases t with
      | nil =>
        obtain rfl : a = x := by simpa using hat
        exact Or.inr rfl
      | cons y t =>
        rw [List.isChain_cons_cons] at hc
        rcases List.mem_cons.1 hat with rfl | hat
        · obtain rfl : y = b := Option.some_injective _ (hc.1.symm.trans hab)
          exact Or.inl (by simp)
        · rcases ih hc.2 hat with h' | h'
          · exact Or.inl (List.mem_cons_of_mem _ h')
          · exact Or.inr (by simpa using h')
  rcases h with ⟨-, hc, -, hlast⟩ | ⟨hne, hc, hcl⟩
  · rcases key hc ha with h' | h'
    · exact h'
    · rw [hlast a h'] at hab
      exact absurd hab (by simp)
  · rcases key hc ha with h' | h'
    · exact h'
    · obtain ⟨x, hx⟩ : ∃ x, l.head? = some x := ⟨l.head hne, List.head?_eq_some_head hne⟩
      obtain rfl : x = b := Option.some_injective _ ((hcl a h' x hx).symm.trans hab)
      exact List.mem_of_mem_head? hx

/-- **Directions.**  Finitely many pieces whose ends are mated in pairs by a symmetric map
without fixed points can be given signs such that two pieces mated at their first ends, or at
their second ends, have opposite signs, and two pieces mated at a first and a second end have
the same sign. -/
theorem exists_signs [Finite P] (mate : P × Bool → Option (P × Bool))
    (hsymm : ∀ h h', mate h = some h' → mate h' = some h) (hirr : ∀ h, mate h ≠ some h) :
    ∃ η : P → ℝ, (∀ p, |η p| = 1) ∧
      ∀ p β q γ, mate (p, β) = some (q, γ) → η q = if β = γ then -η p else η p := by
  classical
  obtain ⟨W, C, hit⟩ := exists_isItinerary mate hsymm hirr
  have hxor : ∀ e : P × Bool, e ∈ W.flatten ++ C.flatten ↔ flip e ∉ W.flatten ++ C.flatten := by
    intro e
    constructor
    · intro he hf
      have h1 := List.inj_on_of_nodup_map hit.2.2.1 he hf rfl
      have h2 : e.2 = !e.2 := congrArg Prod.snd h1
      revert h2
      cases e.2 <;> simp
    · intro hf
      obtain ⟨a, ha, hae⟩ := List.mem_map.1 (hit.2.2.2 e.1)
      rcases eq_or_eq_flip_of_fst_eq hae with rfl | rfl
      · exact ha
      · exact absurd ha hf
  have hlists : ∀ x, x ∈ W.flatten ++ C.flatten ↔
      ∃ l, (IsWalk mate l ∨ IsCycle mate l) ∧ (l ∈ W ∨ l ∈ C) ∧ x ∈ l := by
    intro x
    simp only [List.mem_append, List.mem_flatten]
    constructor
    · rintro (⟨l, hl, hx⟩ | ⟨l, hl, hx⟩)
      · exact ⟨l, Or.inl (hit.1 l hl), Or.inl hl, hx⟩
      · exact ⟨l, Or.inr (hit.2.1 l hl), Or.inr hl, hx⟩
    · rintro ⟨l, -, hl | hl, hx⟩
      · exact Or.inl ⟨l, hl, hx⟩
      · exact Or.inr ⟨l, hl, hx⟩
  -- of two mated ends exactly one begins a run
  have hmate : ∀ e e', mate e = some e' →
      (e ∈ W.flatten ++ C.flatten ↔ e' ∉ W.flatten ++ C.flatten) := by
    intro e e' hee'
    constructor
    · intro he
      -- run through the other way, `e` stops a run, so `e'` begins one
      obtain ⟨l, hl, hlWC, hel⟩ := (hlists e).1 he
      have hl' : IsWalk mate (retrace l) ∨ IsCycle mate (retrace l) :=
        hl.imp (isWalk_retrace hsymm) (isCycle_retrace hsymm)
      have h1 : e' ∈ retrace l := mem_of_mate_flip hl' (a := flip e)
        (mem_retrace.2 (by rwa [flip_flip])) (by rwa [flip_flip])
      intro he'
      exact (hxor e').1 he' ((hlists _).2 ⟨l, hl, hlWC, mem_retrace.1 h1⟩)
    · intro he'
      by_contra he
      obtain ⟨l, hl, hlWC, hel⟩ :=
        (hlists (flip e)).1 (by_contra fun hf => he ((hxor e).2 hf))
      exact he' ((hlists e').2 ⟨l, hl, hlWC, mem_of_mate_flip hl hel (by rwa [flip_flip])⟩)
  refine ⟨fun p => if (p, false) ∈ W.flatten ++ C.flatten then 1 else -1,
    fun p => by beta_reduce; split <;> norm_num, fun p β q γ hm => ?_⟩
  have h1 := hmate _ _ hm
  have hp := hxor (p, false)
  have hq := hxor (q, false)
  simp only [flip, Bool.not_false] at hp hq
  beta_reduce
  cases β <;> cases γ <;> simp only [reduceIte, reduceCtorEq] <;>
    by_cases hA : (p, false) ∈ W.flatten ++ C.flatten <;>
    by_cases hB : (q, false) ∈ W.flatten ++ C.flatten <;>
    simp only [if_pos, if_neg, hA, hB, not_false_iff, neg_neg] <;>
    (exfalso; tauto)

end EndGluing

end Skein
