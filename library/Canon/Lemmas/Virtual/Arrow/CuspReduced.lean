/-
The reduction of cusps is a maximal cancellation.
-/
import Canon.Virtual.CuspReduction
import Canon.Lemmas.Virtual.CuspWord

/-!
# The reduction of a word of cusps

The reduction that always deletes the first pair of equal neighbours is a maximal chain of
cancellations.

## Main results

* `Virtual.reduceCusps_spec`: the reduction is a maximal chain of cancellations.
-/

namespace Virtual

open CuspWord

/-- A rotation that starts with two equal letters is a cancellation. -/
theorem cancels_rotate_drop {l : List Bool} {k : ℕ} (hk : k < l.length)
    (h : ((l.rotate k)[0]? == (l.rotate k)[1]?) = true) : Cancels l ((l.rotate k).drop 2) := by
  have hrot : l ~r l.rotate k := ⟨k, rfl⟩
  have hlen : (l.rotate k).length = l.length := List.length_rotate l k
  match hm : l.rotate k, h, hlen with
  | [], _, hlen => simp at hlen; omega
  | [a], h, _ => simp at h
  | a :: b :: u, h, _ =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, beq_iff_eq, Option.some.injEq] at h
    subst h
    exact ⟨a, u, hm ▸ hrot, List.IsRotated.refl _⟩

/-- A word that can be shortened has a rotation, by less than its length, that starts with two equal
letters. -/
theorem exists_rotate_of_cancels {l l' : List Bool} (h : Cancels l l') :
    ∃ k ∈ List.range l.length, ((l.rotate k)[0]? == (l.rotate k)[1]?) = true := by
  obtain ⟨s, u, ⟨n, hn⟩, -⟩ := h
  have hpos : 0 < l.length := by
    have := congrArg List.length hn
    simp at this
    omega
  refine ⟨n % l.length, List.mem_range.2 (Nat.mod_lt _ hpos), ?_⟩
  rw [List.rotate_mod, hn]
  simp

/-- One step of the reduction is a cancellation, or does nothing to a reduced word. -/
theorem cancelCusps_spec (l : List Bool) :
    Cancels l (cancelCusps l) ∨ (cancelCusps l = l ∧ IsReduced l) := by
  unfold cancelCusps
  cases hf : (List.range l.length).find? fun k => (l.rotate k)[0]? == (l.rotate k)[1]? with
  | some k =>
    refine Or.inl (cancels_rotate_drop (List.mem_range.1 (List.mem_of_find?_eq_some hf)) ?_)
    exact List.find?_some (p := fun k => (l.rotate k)[0]? == (l.rotate k)[1]?) hf
  | none =>
    refine Or.inr ⟨rfl, fun l' hl' => ?_⟩
    obtain ⟨k, hk, h⟩ := exists_rotate_of_cancels hl'
    rw [List.find?_eq_none] at hf
    exact hf k hk h

/-- The repeated reduction is a maximal chain of cancellations. -/
theorem reduceCusps_spec (l : List Bool) :
    Relation.ReflTransGen Cancels l (reduceCusps l) ∧ IsReduced (reduceCusps l) := by
  suffices ∀ n (m : List Bool), m.length ≤ n →
      Relation.ReflTransGen Cancels m (cancelCusps^[n] m) ∧ IsReduced (cancelCusps^[n] m) from
    this l.length l le_rfl
  intro n
  induction n with
  | zero =>
    intro m hm
    refine ⟨.refl, fun l' hl' => ?_⟩
    have h2 : m.length = l'.length + 2 := length_of_cancels hl'
    omega
  | succ n ih =>
    intro m hm
    rw [Function.iterate_succ_apply]
    rcases cancelCusps_spec m with h | ⟨he, hr⟩
    · have := length_of_cancels h
      exact ⟨(ih _ (by omega)).1.head h, (ih _ (by omega)).2⟩
    · rw [he, Function.iterate_fixed he]
      exact ⟨.refl, hr⟩

end Virtual
