/-
Marked points in disjoint windows of the line: moving the marks inside the windows keeps the
gaps between consecutive points.
-/
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-!
# Marked points in disjoint windows

Let pairwise disjoint closed intervals `[lo i, hi i]` of the real line (the windows) be given,
each with two marked points `a₁ i < a₂ i` inside, and a second pair of marked points
`a₁' i < a₂' i` inside the same window.  A point `t` of the line that is outside the open windows
or is a marked point has a partner `t'`: the point itself outside the open windows, and the mark
of the second kind with the same rank for a mark of the first kind.

`TangleB.WindowOrder.lt_and_forall_notMem` says that the passage to partners keeps gaps: if a set
`C` contains the marks of the first kind and has no point strictly between `t₀` and `t₁`, then a
set `C'` which, outside the open windows, is contained in `C` and which meets each open window
in marks of the second kind only, has no point strictly between the partners `t₀'` and `t₁'`,
and these are in the same order.
-/

open Set

namespace TangleB

namespace WindowOrder

variable {ι : Type*} {lo hi a₁ a₂ a₁' a₂' : ι → ℝ}

/-- The point `t'` is the partner of the point `t`: either `t` lies in no open window and
`t' = t`, or `t` is a mark of some window and `t'` the mark of the second kind with the same rank
in that window. -/
def Partner (lo hi a₁ a₂ a₁' a₂' : ι → ℝ) (t t' : ℝ) : Prop :=
  ((∀ i, t ∉ Ioo (lo i) (hi i)) ∧ t' = t) ∨
    ∃ i, (t = a₁ i ∧ t' = a₁' i) ∨ (t = a₂ i ∧ t' = a₂' i)

namespace Partner

variable {t t' : ℝ}

/-- The partner of a point outside the open windows is the point itself. -/
theorem eq_of_forall_notMem (hp : Partner lo hi a₁ a₂ a₁' a₂' t t')
    (h₁ : ∀ i, lo i < a₁ i) (h₂ : ∀ i, a₂ i < hi i) (h₁₂ : ∀ i, a₁ i < a₂ i)
    (ht : ∀ i, t ∉ Ioo (lo i) (hi i)) : t' = t := by
  rcases hp with ⟨-, h⟩ | ⟨j, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
  · exact h
  · exact absurd ⟨h₁ j, (h₁₂ j).trans (h₂ j)⟩ (ht j)
  · exact absurd ⟨(h₁ j).trans (h₁₂ j), h₂ j⟩ (ht j)

/-- A point inside an open window which has a partner is a mark of this window, and its partner
is the mark of the second kind with the same rank. -/
theorem of_mem (hp : Partner lo hi a₁ a₂ a₁' a₂' t t')
    (hsep : ∀ i j, i ≠ j → hi i < lo j ∨ hi j < lo i)
    (h₁ : ∀ i, lo i < a₁ i) (h₁₂ : ∀ i, a₁ i < a₂ i) (h₂ : ∀ i, a₂ i < hi i) {i : ι}
    (ht : t ∈ Ioo (lo i) (hi i)) : (t = a₁ i ∧ t' = a₁' i) ∨ (t = a₂ i ∧ t' = a₂' i) := by
  rcases hp with ⟨h, -⟩ | ⟨j, hj⟩
  · exact absurd ht (h i)
  · have hmem : t ∈ Ioo (lo j) (hi j) := by
      rcases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨h₁ j, (h₁₂ j).trans (h₂ j)⟩
      · exact ⟨(h₁ j).trans (h₁₂ j), h₂ j⟩
    have hij : i = j := by
      by_contra hne
      rcases hsep i j hne with h | h
      · linarith [ht.2, hmem.1]
      · linarith [ht.1, hmem.2]
    subst hij
    exact hj

/-- The partner of a point to the left of a window is to the left of the window. -/
theorem le_lo (hp : Partner lo hi a₁ a₂ a₁' a₂' t t')
    (hsep : ∀ i j, i ≠ j → hi i < lo j ∨ hi j < lo i)
    (h₁ : ∀ i, lo i < a₁ i) (h₁₂ : ∀ i, a₁ i < a₂ i) (h₂ : ∀ i, a₂ i < hi i)
    (h₁₂' : ∀ i, a₁' i < a₂' i) (h₂' : ∀ i, a₂' i < hi i) {i : ι}
    (ht : t ≤ lo i) : t' ≤ lo i := by
  rcases hp with ⟨-, h⟩ | ⟨j, hj⟩
  · rw [h]
    exact ht
  · have hmem : lo j < t ∧ t' < hi j := by
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h₁ j, (h₁₂' j).trans (h₂' j)⟩
      · exact ⟨(h₁ j).trans (h₁₂ j), h₂' j⟩
    have hij : i ≠ j := by
      rintro rfl
      linarith [hmem.1]
    rcases hsep i j hij with h | h
    · linarith [hmem.1, (h₁ i).trans ((h₁₂ i).trans (h₂ i))]
    · linarith [hmem.2]

/-- The partner of a point to the right of a window is to the right of the window. -/
theorem hi_le (hp : Partner lo hi a₁ a₂ a₁' a₂' t t')
    (hsep : ∀ i j, i ≠ j → hi i < lo j ∨ hi j < lo i)
    (h₁ : ∀ i, lo i < a₁ i) (h₁₂ : ∀ i, a₁ i < a₂ i) (h₂ : ∀ i, a₂ i < hi i)
    (h₁' : ∀ i, lo i < a₁' i) (h₁₂' : ∀ i, a₁' i < a₂' i) {i : ι}
    (ht : hi i ≤ t) : hi i ≤ t' := by
  rcases hp with ⟨-, h⟩ | ⟨j, hj⟩
  · rw [h]
    exact ht
  · have hmem : t < hi j ∧ lo j < t' := by
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(h₁₂ j).trans (h₂ j), h₁' j⟩
      · exact ⟨h₂ j, (h₁' j).trans (h₁₂' j)⟩
    have hij : i ≠ j := by
      rintro rfl
      linarith [hmem.1]
    rcases hsep i j hij with h | h
    · linarith [hmem.2]
    · linarith [hmem.1, (h₁ i).trans ((h₁₂ i).trans (h₂ i))]

end Partner

/-- **Partners keep gaps.**  If the set `C` contains the marks and has no point strictly between
`t₀` and `t₁`, and the set `C'` is contained in `C` outside the open windows and meets each open
window in marks of the second kind only, then the partners of `t₀` and `t₁` are in the same order
and `C'` has no point strictly between them. -/
theorem lt_and_forall_notMem {C C' : Set ℝ}
    (hsep : ∀ i j, i ≠ j → hi i < lo j ∨ hi j < lo i)
    (h₁ : ∀ i, lo i < a₁ i) (h₁₂ : ∀ i, a₁ i < a₂ i) (h₂ : ∀ i, a₂ i < hi i)
    (h₁' : ∀ i, lo i < a₁' i) (h₁₂' : ∀ i, a₁' i < a₂' i) (h₂' : ∀ i, a₂' i < hi i)
    (hC₁ : ∀ i, a₁ i ∈ C) (hC₂ : ∀ i, a₂ i ∈ C)
    (hout : ∀ u, (∀ i, u ∉ Ioo (lo i) (hi i)) → u ∈ C' → u ∈ C)
    (hin : ∀ i, ∀ u ∈ Ioo (lo i) (hi i), u ∈ C' → u = a₁' i ∨ u = a₂' i)
    {t₀ t₁ t₀' t₁' : ℝ} (hp₀ : Partner lo hi a₁ a₂ a₁' a₂' t₀ t₀')
    (hp₁ : Partner lo hi a₁ a₂ a₁' a₂' t₁ t₁') (hlt : t₀ < t₁) (hfree : ∀ u ∈ Ioo t₀ t₁, u ∉ C) :
    t₀' < t₁' ∧ ∀ u ∈ Ioo t₀' t₁', u ∉ C' := by
  -- a mark of the second kind lies in its window
  have hm₁' : ∀ i, a₁' i ∈ Ioo (lo i) (hi i) := fun i => ⟨h₁' i, (h₁₂' i).trans (h₂' i)⟩
  have hm₂' : ∀ i, a₂' i ∈ Ioo (lo i) (hi i) := fun i => ⟨(h₁' i).trans (h₁₂' i), h₂' i⟩
  -- the partner of a point of an open window lies in the window
  have hmem' : ∀ {t t' : ℝ}, Partner lo hi a₁ a₂ a₁' a₂' t t' → ∀ {i : ι},
      t ∈ Ioo (lo i) (hi i) → t' ∈ Ioo (lo i) (hi i) := by
    intro t t' hp i ht
    rcases hp.of_mem hsep h₁ h₁₂ h₂ ht with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hm₁' i
    · exact hm₂' i
  refine ⟨?_, ?_⟩
  · by_cases h0 : ∃ i, t₀ ∈ Ioo (lo i) (hi i)
    · obtain ⟨i, hi0⟩ := h0
      by_cases h1 : t₁ ∈ Ioo (lo i) (hi i)
      · rcases hp₀.of_mem hsep h₁ h₁₂ h₂ hi0 with ⟨e0, rfl⟩ | ⟨e0, rfl⟩ <;>
          rcases hp₁.of_mem hsep h₁ h₁₂ h₂ h1 with ⟨e1, rfl⟩ | ⟨e1, rfl⟩
        · linarith
        · exact h₁₂' i
        · linarith [h₁₂ i]
        · linarith
      · have h1' : hi i ≤ t₁ := by
          by_contra hc
          exact h1 ⟨hi0.1.trans hlt, not_le.1 hc⟩
        exact (hmem' hp₀ hi0).2.trans_le (hp₁.hi_le hsep h₁ h₁₂ h₂ h₁' h₁₂' h1')
    · have e0 : t₀' = t₀ := hp₀.eq_of_forall_notMem h₁ h₂ h₁₂ fun i hi0 => h0 ⟨i, hi0⟩
      by_cases h1 : ∃ i, t₁ ∈ Ioo (lo i) (hi i)
      · obtain ⟨i, hi1⟩ := h1
        have h0' : t₀ ≤ lo i := by
          by_contra hc
          exact h0 ⟨i, not_le.1 hc, hlt.trans hi1.2⟩
        rw [e0]
        exact h0'.trans_lt (hmem' hp₁ hi1).1
      · have e1 : t₁' = t₁ := hp₁.eq_of_forall_notMem h₁ h₂ h₁₂ fun i hi1 => h1 ⟨i, hi1⟩
        rw [e0, e1]
        exact hlt
  · intro u hu huC'
    by_cases hw : ∃ i, u ∈ Ioo (lo i) (hi i)
    · obtain ⟨i, hui⟩ := hw
      have hmark := hin i u hui huC'
      have hA : ¬ (t₀ < a₁ i ∧ a₁ i < t₁) := fun h => hfree _ h (hC₁ i)
      have hB : ¬ (t₀ < a₂ i ∧ a₂ i < t₁) := fun h => hfree _ h (hC₂ i)
      rcases le_or_gt t₀ (lo i) with h0 | h0
      · -- `t₀` to the left of the window
        have h1a : t₁ ≤ a₁ i := by
          by_contra hc
          exact hA ⟨h0.trans_lt (h₁ i), not_le.1 hc⟩
        rcases le_or_gt t₁ (lo i) with h1 | h1
        · have := hp₁.le_lo hsep h₁ h₁₂ h₂ h₁₂' h₂' h1
          linarith [hu.2, hui.1]
        · have h1m : t₁ ∈ Ioo (lo i) (hi i) := ⟨h1, h1a.trans_lt ((h₁₂ i).trans (h₂ i))⟩
          rcases hp₁.of_mem hsep h₁ h₁₂ h₂ h1m with ⟨-, rfl⟩ | ⟨e1, -⟩
          · rcases hmark with rfl | rfl
            · exact lt_irrefl _ hu.2
            · linarith [hu.2, h₁₂' i]
          · linarith [h₁₂ i]
      · rcases lt_or_ge t₀ (hi i) with h0' | h0'
        · -- `t₀` in the window
          rcases hp₀.of_mem hsep h₁ h₁₂ h₂ ⟨h0, h0'⟩ with ⟨e0, rfl⟩ | ⟨e0, rfl⟩
          · have h1a : t₁ ≤ a₂ i := by
              by_contra hc
              exact hB ⟨e0 ▸ h₁₂ i, not_le.1 hc⟩
            have h1m : t₁ ∈ Ioo (lo i) (hi i) := ⟨h0.trans hlt, h1a.trans_lt (h₂ i)⟩
            rcases hp₁.of_mem hsep h₁ h₁₂ h₂ h1m with ⟨e1, -⟩ | ⟨-, rfl⟩
            · linarith
            · rcases hmark with rfl | rfl
              · exact lt_irrefl _ hu.1
              · exact lt_irrefl _ hu.2
          · rcases hmark with rfl | rfl
            · linarith [hu.1, h₁₂' i]
            · exact lt_irrefl _ hu.1
        · -- `t₀` to the right of the window
          have := hp₀.hi_le hsep h₁ h₁₂ h₂ h₁' h₁₂' h0'
          linarith [hu.1, hui.2]
    · have hout' : ∀ i, u ∉ Ioo (lo i) (hi i) := fun i hi' => hw ⟨i, hi'⟩
      refine hfree u ⟨?_, ?_⟩ (hout u hout' huC')
      · by_contra hc
        have hc' : u ≤ t₀ := not_lt.1 hc
        by_cases h0 : ∃ i, t₀ ∈ Ioo (lo i) (hi i)
        · obtain ⟨i, hi0⟩ := h0
          have hul : u ≤ lo i := by
            by_contra hc2
            exact hout' i ⟨not_le.1 hc2, hc'.trans_lt hi0.2⟩
          linarith [(hmem' hp₀ hi0).1, hu.1]
        · have e0 : t₀' = t₀ := hp₀.eq_of_forall_notMem h₁ h₂ h₁₂ fun i hi0 => h0 ⟨i, hi0⟩
          linarith [hu.1]
      · by_contra hc
        have hc' : t₁ ≤ u := not_lt.1 hc
        by_cases h1 : ∃ i, t₁ ∈ Ioo (lo i) (hi i)
        · obtain ⟨i, hi1⟩ := h1
          have hul : hi i ≤ u := by
            by_contra hc2
            exact hout' i ⟨hi1.1.trans_le hc', not_le.1 hc2⟩
          linarith [(hmem' hp₁ hi1).2, hu.2]
        · have e1 : t₁' = t₁ := hp₁.eq_of_forall_notMem h₁ h₂ h₁₂ fun i hi1 => h1 ⟨i, hi1⟩
          linarith [hu.2]

end WindowOrder

end TangleB
