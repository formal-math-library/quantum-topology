/-
Parity of the changes of a two-valued function on an interval.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Nat.Even

/-!
# Changes of a two-valued function

A function to `Bool` on the line which is locally constant off a set `S`, and takes two different
values just before and just after each point of `S`, has equal values at two points off `S`
exactly when an even number of points of `S` lie between them.

## Main results

* `apply_eq_iff_even_card_of_flips`.
-/

open Set Filter
open scoped Topology

/-- A two-valued function that changes exactly at the points of `S` takes the same value at the
ends of an interval precisely when the points of `S` inside are even in number. -/
theorem apply_eq_iff_even_card_of_flips {p : ℝ → Bool} {S : Set ℝ}
    (hconst : ∀ t ∉ S, ∀ᶠ u in 𝓝 t, p u = p t)
    (hflip : ∀ t ∈ S, ∃ c : Bool, (∀ᶠ u in 𝓝[<] t, p u = c) ∧ ∀ᶠ u in 𝓝[>] t, p u = !c)
    (T : Finset ℝ) : ∀ {a b : ℝ}, a ≤ b → a ∉ S → b ∉ S → (∀ t, t ∈ T ↔ t ∈ S ∧ t ∈ Ioo a b) →
      (p a = p b ↔ Even T.card) := by
  have hgap : ∀ {x y : ℝ}, x ≤ y → (∀ u ∈ Icc x y, u ∉ S) → p x = p y := fun hxy h =>
    isPreconnected_Icc.constant (fun u hu => (continuousAt_const.congr
      ((hconst u (h u hu)).mono fun _ hv => hv.symm)).continuousWithinAt)
      (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy)
  classical
  induction T using Finset.induction_on_max with
  | empty =>
    intro a b hab ha hb h
    have hp : p a = p b := hgap hab fun u hu hS => by
      rcases eq_or_lt_of_le hu.1 with h1 | h1
      · exact ha (h1 ▸ hS)
      rcases eq_or_lt_of_le hu.2 with h2 | h2
      · exact hb (h2 ▸ hS)
      exact Finset.notMem_empty u ((h u).2 ⟨hS, h1, h2⟩)
    simp [hp]
  | insert m s hms ih =>
    intro a b hab ha hb h
    obtain ⟨hmS, hma, hmb⟩ := (h m).1 (Finset.mem_insert_self m s)
    obtain ⟨c, hl, hr⟩ := hflip m hmS
    -- a point just before the last change, past all the others
    have hev : ∀ᶠ x in 𝓝[<] m, p x = c ∧ a < x ∧ x < m ∧ ∀ u ∈ s, u < x := by
      refine hl.and ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hma)).and
        (eventually_mem_nhdsWithin.and ?_))
      rw [s.eventually_all]
      exact fun u hu => eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (hms u hu))
    obtain ⟨x, hxc, hax, hxm, hxs⟩ := hev.exists
    obtain ⟨y, hyc, hmy, hyb⟩ := (hr.and (eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hmb)))).exists
    have hxS : x ∉ S := fun hS => by
      rcases Finset.mem_insert.1 ((h x).2 ⟨hS, hax, hxm.trans hmb⟩) with e | e
      · exact hxm.ne e
      · exact lt_irrefl x (hxs x e)
    have hpb : p b = !c := by
      rw [← hyc]
      refine (hgap hyb.le fun u hu hS => ?_).symm
      rcases eq_or_lt_of_le hu.2 with h2 | h2
      · exact hb (h2 ▸ hS)
      have hmu : m < u := lt_of_lt_of_le hmy hu.1
      rcases Finset.mem_insert.1 ((h u).2 ⟨hS, hma.trans hmu, h2⟩) with e | e
      · exact hmu.ne' e
      · exact lt_asymm hmu (hms u e)
    have hrec : p a = p x ↔ Even s.card := ih hax.le ha hxS fun t => by
      refine ⟨fun ht => ⟨((h t).1 (Finset.mem_insert_of_mem ht)).1,
        ((h t).1 (Finset.mem_insert_of_mem ht)).2.1, hxs t ht⟩, fun ⟨htS, hta, htx⟩ => ?_⟩
      rcases Finset.mem_insert.1 ((h t).2 ⟨htS, hta, htx.trans (hxm.trans hmb)⟩) with e | e
      · exact absurd (e ▸ htx) hxm.not_gt
      · exact e
    rw [Finset.card_insert_of_notMem fun hm => lt_irrefl m (hms m hm), Nat.even_add_one, ← hrec,
      hxc, hpb]
    cases p a <;> cases c <;> simp
