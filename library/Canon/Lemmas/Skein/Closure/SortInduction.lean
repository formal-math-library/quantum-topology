/-
Sorting signs on points at different heights by exchanges of neighbours.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Sorting signs by exchanges of neighbours

Let `Q` be a finite set of points, each on a side `side q` and at a height `ht q`, two different
points of one side being at different heights, and let `σ` give a sign `±1` to every point.  The
family `σ` is *sorted* if on each side every point with the sign `+` is higher than every point
with the sign `-`.

Every family becomes sorted after finitely many exchanges of the signs of two points of one
side, the higher with the sign `-` and the lower with the sign `+`, between which there is no
point of that side.  Hence a property that holds for the sorted families, and for a family as
soon as it holds for the family with such a pair exchanged, holds for all families.

## Main statements

* `Skein.SignSort.minusWeight`: the measure that such an exchange lowers.
* `Skein.SignSort.induction`: the induction principle.
-/

open Finset

namespace Skein

namespace SignSort

variable {Q ι : Type*}

open Classical in
/-- The sum, over the points with the sign `-`, of the numbers of points of the same side below
them: it is lowered when the sign `-` of a point is exchanged with the sign `+` of a lower point
of the same side. -/
noncomputable def minusWeight [Fintype Q] (side : Q → ι) (ht : Q → ℝ) (σ : Q → ℤˣ) : ℕ :=
  ∑ q, if σ q = -1 then (univ.filter fun q' => side q' = side q ∧ ht q' < ht q).card else 0

/-- Exchanging the sign `-` of a point with the sign `+` of a lower point of the same side
lowers the measure. -/
theorem minusWeight_comp_swap_lt [Fintype Q] [DecidableEq Q] (side : Q → ι) (ht : Q → ℝ)
    (σ : Q → ℤˣ) {qa qb : Q} (hs : side qa = side qb) (hlt : ht qb < ht qa) (ha : σ qa = -1)
    (hb : σ qb = 1) : minusWeight side ht (σ ∘ Equiv.swap qa qb) < minusWeight side ht σ := by
  classical
  have hsum : minusWeight side ht (σ ∘ Equiv.swap qa qb) = ∑ w, if σ w = -1 then
      (univ.filter fun q' => side q' = side (Equiv.swap qa qb w) ∧
        ht q' < ht (Equiv.swap qa qb w)).card else 0 := by
    unfold minusWeight
    rw [← Equiv.sum_comp (Equiv.swap qa qb)]
    simp only [Function.comp_apply, Equiv.swap_apply_self]
  rw [hsum]
  unfold minusWeight
  have hsub : (univ.filter fun q' => side q' = side qb ∧ ht q' < ht qb) ⊂
      univ.filter fun q' => side q' = side qa ∧ ht q' < ht qa := by
    refine ⟨fun q' hq' => ?_, fun h => ?_⟩
    · rw [mem_filter] at hq' ⊢
      exact ⟨mem_univ _, hq'.2.1.trans hs.symm, hq'.2.2.trans hlt⟩
    · have hmem := h (mem_filter.2 ⟨mem_univ qb, hs.symm, hlt⟩)
      exact lt_irrefl _ (mem_filter.1 hmem).2.2
  refine sum_lt_sum (fun w _ => ?_) ⟨qa, mem_univ qa, ?_⟩
  · by_cases hw : σ w = -1
    · rw [if_pos hw, if_pos hw]
      have hwb : w ≠ qb := fun h => by
        rw [h, hb] at hw
        exact absurd hw (by decide)
      by_cases hwa : w = qa
      · rw [hwa, Equiv.swap_apply_left]
        exact (card_lt_card hsub).le
      · rw [Equiv.swap_apply_of_ne_of_ne hwa hwb]
    · rw [if_neg hw, if_neg hw]
  · rw [if_pos ha, if_pos ha, Equiv.swap_apply_left]
    exact card_lt_card hsub

/-- **Induction over families of signs by exchanges of neighbours.**  Let the points of the
finite set `Q` lie on sides and at heights, two different points of one side at different
heights, and let `Pr` be a property of the families of signs on `Q`.  If `Pr` holds for every
sorted family, in which on each side the points with the sign `+` are higher than the points
with the sign `-`, and `Pr` holds for a family with the sign `-` at a point `qa` and the sign
`+` at a lower point `qb` of the same side, no point of that side lying between them, as soon as
it holds for the family with these two signs exchanged, then `Pr` holds for every family. -/
theorem induction [Finite Q] [DecidableEq Q] (side : Q → ι) (ht : Q → ℝ)
    (hinj : ∀ q q', side q = side q' → ht q = ht q' → q = q') (Pr : (Q → ℤˣ) → Prop)
    (hbase : ∀ σ, (∀ q q', side q = side q' → σ q = 1 → σ q' = -1 → ht q' < ht q) → Pr σ)
    (hstep : ∀ σ qa qb, side qa = side qb → ht qb < ht qa →
      (∀ q, side q = side qa → ¬ (ht qb < ht q ∧ ht q < ht qa)) → σ qa = -1 → σ qb = 1 →
      Pr (σ ∘ Equiv.swap qa qb) → Pr σ) : ∀ σ, Pr σ := by
  classical
  cases nonempty_fintype Q
  suffices h : ∀ k σ, minusWeight side ht σ = k → Pr σ from fun σ => h _ σ rfl
  intro k
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  intro σ hk
  by_cases hsorted : ∀ q q', side q = side q' → σ q = 1 → σ q' = -1 → ht q' < ht q
  · exact hbase σ hsorted
  · -- the pairs of a sign `-` above a sign `+` on one side, and one of the least difference
    set s : Finset (Q × Q) := univ.filter fun p =>
      side p.1 = side p.2 ∧ ht p.2 < ht p.1 ∧ σ p.1 = -1 ∧ σ p.2 = 1 with hs_def
    have hmem_s : ∀ p : Q × Q, p ∈ s ↔
        side p.1 = side p.2 ∧ ht p.2 < ht p.1 ∧ σ p.1 = -1 ∧ σ p.2 = 1 := fun p => by
      rw [hs_def, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    have hne : s.Nonempty := by
      push Not at hsorted
      obtain ⟨q, q', hs, h1, h2, hle⟩ := hsorted
      have hqq : q ≠ q' := fun h => by
        rw [h, h2] at h1
        exact absurd h1 (by decide)
      exact ⟨(q', q), (hmem_s _).2 ⟨hs.symm, lt_of_le_of_ne hle fun h => hqq (hinj q q' hs h),
        h2, h1⟩⟩
    obtain ⟨⟨qa, qb⟩, hmem, hmin⟩ := Finset.exists_min_image s (fun p => ht p.1 - ht p.2) hne
    obtain ⟨hs, hlt, ha, hb⟩ := (hmem_s _).1 hmem
    refine hstep σ qa qb hs hlt (fun q hq hbetween => ?_) ha hb (ih _ ?_ _ rfl)
    · rcases Int.units_eq_one_or (σ q) with h1 | h1
      · have h := hmin (qa, q) ((hmem_s _).2 ⟨hq.symm, hbetween.2, ha, h1⟩)
        simp only at h
        linarith [hbetween.1]
      · have h := hmin (q, qb) ((hmem_s _).2 ⟨hq.trans hs, hbetween.1, h1, hb⟩)
        simp only at h
        linarith [hbetween.2]
    · rw [← hk]
      exact minusWeight_comp_swap_lt side ht σ hs hlt ha hb

end SignSort

end Skein
