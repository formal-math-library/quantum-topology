import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Induction over finitely many event times

A one-parameter family of objects (for instance the diagrams of a moving polygonal link) is
described by a relation `D t d`: "`d` is an object read off at time `t`".  If, for an equivalence
relation `r`, the objects read off at two times of an event-free interval are related, and the
objects read off shortly before and shortly after each of finitely many events are related, then
the objects read off at the two ends of the whole interval are related.
-/

namespace Reidemeister

/-- Induction over finitely many event times.  Let `r` be an equivalence relation, `D t d` a
relation between times and objects, and `E` a finite set of event times.  Assume that between the
times `a ≤ b`, neither of which is an event:

* at every time that is not an event some object is read off;
* objects read off at the two ends of an interval without events are related;
* for every event `e` there is `δ > 0` such that objects read off at a time in `(e - δ, e)` and at
  a time in `(e, e + δ)` are related.

Then the objects read off at `a` and at `b` are related. -/
theorem rel_of_finite_events {α : Type*} {r : α → α → Prop} (hr : Equivalence r)
    (D : ℝ → α → Prop) {E : Set ℝ} (hE : E.Finite) {a b : ℝ}
    (hex : ∀ t, a ≤ t → t ≤ b → t ∉ E → ∃ d, D t d)
    (hstable : ∀ s t, a ≤ s → s ≤ t → t ≤ b → (∀ u, s ≤ u → u ≤ t → u ∉ E) →
      ∀ d d', D s d → D t d' → r d d')
    (hevent : ∀ e ∈ E, a < e → e < b → ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
      ∀ d d', D s d → D t d' → r d d')
    (hab : a ≤ b) (ha : a ∉ E) (hb : b ∉ E) :
    ∀ d d', D a d → D b d' → r d d' := by
  classical
  -- the events strictly between `s` and `b`
  let ev : ℝ → Finset ℝ := fun s => hE.toFinset.filter fun e => s < e ∧ e < b
  have hev : ∀ s e, e ∈ ev s ↔ e ∈ E ∧ s < e ∧ e < b := by
    intro s e
    simp [ev]
  suffices key : ∀ n : ℕ, ∀ s, a ≤ s → s ≤ b → s ∉ E → (ev s).card = n →
      ∀ d d', D s d → D b d' → r d d' from key _ a le_rfl hab ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s has hsb hs hn d d' hd hd'
  by_cases hempty : ev s = ∅
  · -- no event in `(s, b)`
    refine hstable s b has hsb le_rfl (fun u hu1 hu2 huE => ?_) d d' hd hd'
    rcases hu1.eq_or_lt with rfl | hu1
    · exact hs huE
    rcases hu2.eq_or_lt with rfl | hu2
    · exact hb huE
    have : u ∈ ev s := (hev s u).2 ⟨huE, hu1, hu2⟩
    rw [hempty] at this
    exact absurd this (Finset.notMem_empty u)
  · -- the first event `e` after `s`
    have hne : (ev s).Nonempty := Finset.nonempty_iff_ne_empty.2 hempty
    set e := (ev s).min' hne with he
    have heev : e ∈ ev s := Finset.min'_mem _ hne
    obtain ⟨heE, hse, heb⟩ := (hev s e).1 heev
    have hmin : ∀ u ∈ E, s < u → u < b → e ≤ u := fun u hu h1 h2 =>
      Finset.min'_le _ u ((hev s u).2 ⟨hu, h1, h2⟩)
    obtain ⟨δ, hδ, hδe⟩ := hevent e heE (lt_of_le_of_lt has hse) heb
    -- a time `s₁` shortly before `e`
    set s₁ := max s (e - δ / 2) with hs₁
    have hs₁e : s₁ < e := max_lt hse (sub_lt_self _ (div_pos hδ zero_lt_two))
    have hss₁ : s ≤ s₁ := le_max_left _ _
    have hs₁δ : e - δ < s₁ := lt_of_lt_of_le (sub_lt_sub_left (half_lt_self hδ) _)
        (le_max_right _ _)
    have hs₁E : ∀ u, s ≤ u → u ≤ s₁ → u ∉ E := by
      intro u hu1 hu2 huE
      rcases hu1.eq_or_lt with rfl | hu1
      · exact hs huE
      have := hmin u huE hu1 (lt_trans (lt_of_le_of_lt hu2 hs₁e) heb)
      exact hs₁e.not_ge (this.trans hu2)
    -- a time `t₁` shortly after `e`, before the next event
    set m := (insert b (insert (e + δ) (ev e))).min' (Finset.insert_nonempty _ _) with hm
    have hm_le : ∀ u ∈ insert b (insert (e + δ) (ev e)), m ≤ u := fun u hu =>
      Finset.min'_le _ u hu
    have hem : e < m := by
      have hmem := Finset.min'_mem (insert b (insert (e + δ) (ev e))) (Finset.insert_nonempty _ _)
      rw [← hm] at hmem
      rcases Finset.mem_insert.1 hmem with h | h
      · rw [h]; exact heb
      rcases Finset.mem_insert.1 h with h | h
      · rw [h]; exact sub_lt_iff_lt_add.1 (hs₁δ.le.trans_lt hs₁e)
      · exact ((hev e m).1 h).2.1
    set t₁ := (e + m) / 2 with ht₁
    have het₁ : e < t₁ := by rw [ht₁]; exact left_lt_add_div_two.2 hem
    have ht₁m : t₁ < m := by rw [ht₁]; exact add_div_two_lt_right.2 hem
    have ht₁b : t₁ < b := lt_of_lt_of_le ht₁m (hm_le b (Finset.mem_insert_self _ _))
    have ht₁δ : t₁ < e + δ :=
      lt_of_lt_of_le ht₁m (hm_le _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have ht₁E : t₁ ∉ E := by
      intro h
      have : t₁ ∈ ev e := (hev e t₁).2 ⟨h, het₁, ht₁b⟩
      have := hm_le t₁ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem this))
      linarith
    have has₁ : a ≤ s₁ := le_trans has hss₁
    have hat₁ : a ≤ t₁ := le_trans has₁ (le_of_lt (lt_trans hs₁e het₁))
    obtain ⟨d₁, hd₁⟩ := hex s₁ has₁ (le_of_lt (lt_trans hs₁e heb))
      (hs₁E s₁ hss₁ le_rfl)
    obtain ⟨d₂, hd₂⟩ := hex t₁ hat₁ ht₁b.le ht₁E
    have h1 : r d d₁ := hstable s s₁ has hss₁ (le_of_lt (lt_trans hs₁e heb)) hs₁E d d₁ hd hd₁
    have h2 : r d₁ d₂ := hδe s₁ t₁ hs₁δ hs₁e het₁ ht₁δ d₁ d₂ hd₁ hd₂
    -- fewer events after `t₁`
    have hsub : ev t₁ ⊂ ev s := by
      refine Finset.ssubset_iff_of_subset (fun u hu => ?_) |>.2 ⟨e, heev, fun h => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := (hev t₁ u).1 hu
        exact (hev s u).2 ⟨h1, lt_trans (lt_of_le_of_lt hss₁ (lt_trans hs₁e het₁)) h2, h3⟩
      · have := ((hev t₁ e).1 h).2.1
        exact het₁.not_ge this.le
    have hcard : (ev t₁).card < n := hn ▸ Finset.card_lt_card hsub
    have h3 : r d₂ d' := ih _ hcard t₁ hat₁ ht₁b.le ht₁E rfl d₂ d' hd₂ hd'
    exact hr.trans h1 (hr.trans h2 h3)

end Reidemeister
