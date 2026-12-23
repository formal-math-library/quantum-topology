import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Frontier
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Monotone couplings of finite weights

Two non-negative weights of equal total on finite subsets of a linear order are the marginals of
exactly one weight on pairs whose support has no two pairs in opposite order.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [LinearOrder α]

/-- A signed weight whose positive and negative parts have monotone supports vanishes when both
marginals do. -/
theorem eq_zero_of_marginals {X X' : Finset (α × α)} (hX : IsMonotone X) (hX' : IsMonotone X')
    {d : α × α → ℝ} (hpos : ∀ p ∈ X ∪ X', 0 < d p → p ∈ X)
    (hneg : ∀ p ∈ X ∪ X', d p < 0 → p ∈ X')
    (hrow : ∀ x, ∑ p ∈ (X ∪ X').filter (·.1 = x), d p = 0)
    (hcol : ∀ y, ∑ p ∈ (X ∪ X').filter (·.2 = y), d p = 0) :
    ∀ p ∈ X ∪ X', d p = 0 := by
  by_contra hcon
  push Not at hcon
  set Z := (X ∪ X').filter (d · ≠ 0)
  have hZ : Z.Nonempty := by
    obtain ⟨p, hp, h⟩ := hcon
    exact ⟨p, mem_filter.2 ⟨hp, h⟩⟩
  obtain ⟨a, ha, hamin⟩ := exists_min_image Z Prod.fst hZ
  obtain ⟨p, hp, hpmin⟩ := exists_min_image (Z.filter (·.1 = a.1)) Prod.snd
    ⟨a, mem_filter.2 ⟨ha, rfl⟩⟩
  obtain ⟨hpZ, hp1⟩ := mem_filter.1 hp
  obtain ⟨hpXX, hp0⟩ := mem_filter.1 hpZ
  -- some entry of the row and some of the column have the opposite sign
  have opp : ∀ S : Finset (α × α), p ∈ S → ∑ r ∈ S, d r = 0 → ∃ r ∈ S, d r * d p < 0 := by
    intro S hpS hS
    by_contra h
    push Not at h
    have := single_le_sum h hpS
    rw [← sum_mul, hS, zero_mul] at this
    exact absurd this (not_le.2 (mul_self_pos.2 hp0))
  obtain ⟨r, hr, hrd⟩ := opp ((X ∪ X').filter (·.1 = p.1)) (mem_filter.2 ⟨hpXX, rfl⟩) (hrow p.1)
  obtain ⟨c, hc, hcd⟩ := opp ((X ∪ X').filter (·.2 = p.2)) (mem_filter.2 ⟨hpXX, rfl⟩) (hcol p.2)
  rw [mem_filter] at hr hc
  have hrZ : r ∈ Z := mem_filter.2 ⟨hr.1, fun h => by simp [h] at hrd⟩
  have hcZ : c ∈ Z := mem_filter.2 ⟨hc.1, fun h => by simp [h] at hcd⟩
  have hr2 : p.2 < r.2 := by
    refine lt_of_le_of_ne (hpmin r (mem_filter.2 ⟨hrZ, hr.2.trans hp1⟩)) fun h => ?_
    have : r = p := Prod.ext hr.2 h.symm
    subst this
    nlinarith [mul_self_nonneg (d r)]
  have hc1 : p.1 < c.1 := by
    refine lt_of_le_of_ne (hp1 ▸ hamin c hcZ) fun h => ?_
    have : c = p := Prod.ext h.symm hc.2
    subst this
    nlinarith [mul_self_nonneg (d c)]
  rcases lt_or_gt_of_ne hp0 with h | h
  · have hrp : 0 < d r := not_le.1 fun hle => by nlinarith [mul_nonneg_of_nonpos_of_nonpos hle h.le]
    have hcp : 0 < d c := not_le.1 fun hle => by nlinarith [mul_nonneg_of_nonpos_of_nonpos hle h.le]
    have := hX r (hpos r hr.1 hrp) c (hpos c hc.1 hcp) (hr.2 ▸ hc1)
    rw [hc.2] at this
    exact absurd this (not_le.2 hr2)
  · have hrn : d r < 0 := not_le.1 fun hle => by nlinarith [mul_nonneg hle h.le]
    have hcn : d c < 0 := not_le.1 fun hle => by nlinarith [mul_nonneg hle h.le]
    have := hX' r (hneg r hr.1 hrn) c (hneg c hc.1 hcn) (hr.2 ▸ hc1)
    rw [hc.2] at this
    exact absurd this (not_le.2 hr2)

/-- Non-negative weights with equal totals are the marginals of a weight on a monotone set of
pairs. -/
theorem exists_monotone_coupling (P M : Finset α) (a b : α → ℝ) (ha : ∀ x ∈ P, 0 ≤ a x)
    (hb : ∀ y ∈ M, 0 ≤ b y) (h : ∑ x ∈ P, a x = ∑ y ∈ M, b y) :
    ∃ m : α × α → ℝ, (∀ p, 0 ≤ m p) ∧ IsMonotone ((P ×ˢ M).filter (m · ≠ 0)) ∧
      (∀ x ∈ P, ∑ y ∈ M, m (x, y) = a x) ∧ ∀ y ∈ M, ∑ x ∈ P, m (x, y) = b y := by
  induction hn : P.card + M.card using Nat.strong_induction_on generalizing P M a b with
  | _ n ih =>
    subst hn
    rcases P.eq_empty_or_nonempty with rfl | hP
    · refine ⟨0, fun _ => le_rfl, by simp [IsMonotone], by simp, fun y hy => ?_⟩
      simpa using ((sum_eq_zero_iff_of_nonneg hb).1 (by simpa using h.symm) y hy).symm
    rcases M.eq_empty_or_nonempty with rfl | hM
    · refine ⟨0, fun _ => le_rfl, by simp [IsMonotone], fun x hx => ?_, by simp⟩
      simpa using ((sum_eq_zero_iff_of_nonneg ha).1 (by simpa using h) x hx).symm
    obtain ⟨x₀, hx₀, hxmin⟩ := exists_min_image P id hP
    obtain ⟨y₀, hy₀, hymin⟩ := exists_min_image M id hM
    rcases le_total (a x₀) (b y₀) with hle | hle
    · -- the least row is used up
      obtain ⟨m, hm, hmono, hrow, hcol⟩ := ih ((P.erase x₀).card + M.card)
        (Nat.add_lt_add_right (card_erase_lt_of_mem hx₀) _) (P.erase x₀) M a
        (fun y => if y = y₀ then b y - a x₀ else b y) (fun x hx => ha x (mem_of_mem_erase hx))
        (fun y hy => by
          split_ifs with he
          · subst he; linarith
          · exact hb y hy)
        (by
          rw [← add_sum_erase P a hx₀] at h
          have : ∑ y ∈ M, (if y = y₀ then b y - a x₀ else b y) =
              ∑ y ∈ M, b y - ∑ y ∈ M, if y = y₀ then a x₀ else 0 := by
            rw [← sum_sub_distrib]
            exact sum_congr rfl fun y _ => by split_ifs <;> simp
          rw [this, sum_ite_eq' M y₀ fun _ => a x₀, if_pos hy₀]
          linarith) rfl
      refine ⟨fun p => if p.1 = x₀ then (if p.2 = y₀ then a x₀ else 0) else m p, fun p => ?_,
        ?_, fun x hx => ?_, fun y hy => ?_⟩
      · dsimp only
        split_ifs
        exacts [ha x₀ hx₀, le_rfl, hm p]
      · intro p hp r hr hlt
        simp only [mem_filter, mem_product] at hp hr
        by_cases hp1 : p.1 = x₀
        · simp only [hp1, if_true] at hp
          have hp2 : p.2 = y₀ := by
            by_contra hne
            simp [hne] at hp
          exact hp2 ▸ hymin r.2 hr.1.2
        · by_cases hr1 : r.1 = x₀
          · exact absurd (hr1 ▸ hxmin p.1 hp.1.1) (not_le.2 hlt)
          · simp only [hp1, if_false] at hp
            simp only [hr1, if_false] at hr
            exact hmono p (by simp [hp1, hp.1.1, hp.1.2, hp.2]) r
              (by simp [hr1, hr.1.1, hr.1.2, hr.2]) hlt
      · by_cases hx1 : x = x₀
        · simp [hx1, hy₀]
        · simp only [hx1, if_false]
          exact hrow x (mem_erase.2 ⟨hx1, hx⟩)
      · rw [← add_sum_erase P _ hx₀, sum_congr rfl (g := fun x => m (x, y))
          fun x hx => if_neg (mem_erase.1 hx).1, hcol y hy]
        rcases eq_or_ne y y₀ with rfl | hne
        · simp
        · simp [hne]
    · -- the least column is used up
      obtain ⟨m, hm, hmono, hrow, hcol⟩ := ih (P.card + (M.erase y₀).card)
        (Nat.add_lt_add_left (card_erase_lt_of_mem hy₀) _) P (M.erase y₀)
        (fun x => if x = x₀ then a x - b y₀ else a x) b
        (fun x hx => by
          split_ifs with he
          · subst he; linarith
          · exact ha x hx)
        (fun y hy => hb y (mem_of_mem_erase hy))
        (by
          rw [← add_sum_erase M b hy₀] at h
          have : ∑ x ∈ P, (if x = x₀ then a x - b y₀ else a x) =
              ∑ x ∈ P, a x - ∑ x ∈ P, if x = x₀ then b y₀ else 0 := by
            rw [← sum_sub_distrib]
            exact sum_congr rfl fun x _ => by split_ifs <;> simp
          rw [this, sum_ite_eq' P x₀ fun _ => b y₀, if_pos hx₀]
          linarith) rfl
      refine ⟨fun p => if p.2 = y₀ then (if p.1 = x₀ then b y₀ else 0) else m p, fun p => ?_,
        ?_, fun x hx => ?_, fun y hy => ?_⟩
      · dsimp only
        split_ifs
        exacts [hb y₀ hy₀, le_rfl, hm p]
      · intro p hp r hr hlt
        simp only [mem_filter, mem_product] at hp hr
        by_cases hp2 : p.2 = y₀
        · exact hp2 ▸ hymin r.2 hr.1.2
        · by_cases hr2 : r.2 = y₀
          · simp only [hr2, if_true] at hr
            have hr1 : r.1 = x₀ := by
              by_contra hne
              simp [hne] at hr
            exact absurd (hr1 ▸ hxmin p.1 hp.1.1) (not_le.2 hlt)
          · simp only [hp2, if_false] at hp
            simp only [hr2, if_false] at hr
            exact hmono p (by simp [hp2, hp.1.1, hp.1.2, hp.2]) r
              (by simp [hr2, hr.1.1, hr.1.2, hr.2]) hlt
      · rw [← add_sum_erase M _ hy₀, sum_congr rfl (g := fun y => m (x, y))
          fun y hy => if_neg (mem_erase.1 hy).1, hrow x hx]
        rcases eq_or_ne x x₀ with rfl | hne
        · simp
        · simp [hne]
      · by_cases hy1 : y = y₀
        · simp [hy1, hx₀]
        · simp only [hy1, if_false]
          exact hcol y (mem_erase.2 ⟨hy1, hy⟩)

end Canon.TriangleSurface
