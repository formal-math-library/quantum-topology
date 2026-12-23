/-
Splitting a surface into two classes of curves.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Copies
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Gaps.Complex

/-!
# Splitting a surface into classes of curves

A weight on the curves of a two-sided surface that solves the matching equations gives copies,
signed like their curves. They are coorientated when at every glued gap between curves of opposite
signs as many copies lie above as below the corresponding gap: copies at opposite positions then
lie on corresponding sides of every change of sign. The curves left out by such a class make
another one.

## Main results

* `Pattern.isCoorientation_blow_of_balanced`: such copies are coorientated.
* `Pattern.balanced_one_sub`: so are the remaining curves.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {m : Point P.count → ℕ}

/-- Between two positions with different signs lie neighbours with different signs. -/
private theorem exists_change {d : Fin C.size} :
    ∀ {n : ℕ} {i j : Fin (P.count d)}, j.1 = i.1 + n → s ⟨d, i⟩ ≠ s ⟨d, j⟩ →
      ∃ k k' : Fin (P.count d), k'.1 = k.1 + 1 ∧ i.1 ≤ k.1 ∧ k'.1 ≤ j.1 ∧
        s ⟨d, k⟩ ≠ s ⟨d, k'⟩ := by
  intro n
  induction n with
  | zero => exact fun h hne => absurd (congrArg (fun i => s ⟨d, i⟩) (Fin.ext h.symm)) hne
  | succ n ih =>
    intro i j h hne
    let j' : Fin (P.count d) := ⟨i.1 + n, by have := j.2; omega⟩
    by_cases he : s ⟨d, i⟩ = s ⟨d, j'⟩
    · exact ⟨j', j, by simp only [j']; omega, Nat.le_add_right _ _, le_rfl,
        fun e => hne (he.trans e)⟩
    · obtain ⟨k, k', h₁, h₂, h₃, h₄⟩ := ih (j := j') rfl he
      exact ⟨k, k', h₁, h₂, h₃.trans (by simp only [j']; omega), h₄⟩

/-- The copies of a point below a gap are among those below it. -/
private theorem start_add_le {hA : IsArcSystem P.arc} (p : Point P.count) (x : Place P.count)
    (h₁ : x.1 = p.1) (h₂ : p.2.1 < x.2.1) :
    (((P.selfCarrier hA).copyStart m p + m p : ℕ) : ℤ) ≤ P.copiesBelow m x := by
  obtain ⟨d, i⟩ := p
  obtain ⟨e, k⟩ := x
  subst h₁
  rw [copiesBelow, ← Nat.cast_sum, Nat.cast_le]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset
    (s := insert i (Finset.univ.filter fun j => j < i)) fun j hj => ?_)
  · rw [Finset.sum_insert (by simp), add_comm]
    rfl
  · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj ⊢
    rcases hj with rfl | hj
    · exact h₂
    · exact hj.trans h₂

/-- The copies below a gap lie before those of a point above it. -/
private theorem below_le_start {hA : IsArcSystem P.arc} (p : Point P.count) (x : Place P.count)
    (h₁ : x.1 = p.1) (h₂ : x.2.1 ≤ p.2.1) :
    P.copiesBelow m x ≤ (((P.selfCarrier hA).copyStart m p : ℕ) : ℤ) := by
  obtain ⟨d, i⟩ := p
  obtain ⟨e, k⟩ := x
  subst h₁
  rw [copiesBelow, ← Nat.cast_sum, Nat.cast_le]
  refine Finset.sum_le_sum_of_subset fun j hj => ?_
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
    show j.1 < i.1 from lt_of_lt_of_le (Finset.mem_filter.1 hj).2 h₂⟩

/-- **Copies balanced at the changes of sign are coorientated**, each signed like its curve. -/
theorem isCoorientation_blow_of_balanced (hs : P.IsCoorientation s) {hA : IsArcSystem P.arc}
    (hm : (P.selfCarrier hA).SolvesMatching m)
    (h0 : ∀ p q : Point P.count, C.kind p.1 = .glued → P.gapBefore q = p.place → s q ≠ s p →
      P.copiesOn m p.1 - P.copiesBelow m p.place - P.copiesBelow m (P.glueGap p.place) = 0) :
    (Carrier.blow hm).IsCoorientation
      ((fun a => s a.1) ∘ ((P.selfCarrier hA).copyPoint m).symm) := by
  refine Carrier.isCoorientation_blow hm (fun x => hs.arc x.1) (fun p _ => hs.flip p) ?_
  rintro ⟨(p : Point P.count), cp⟩ ⟨⟨e, (jq : Fin (P.count e))⟩, cq⟩ hk he hsum
  change C.kind p.1 = .glued at hk
  change e = C.glue p.1 at he
  subst he
  erw [Carrier.copyPoint_val, Carrier.copyPoint_val] at hsum
  by_contra hne
  let jr : Fin (P.count (C.glue p.1)) :=
    Fin.cast (congrArg P.count (P.fst_gluePoint p)) (P.gluePoint p).2
  have hr : s ⟨C.glue p.1, jr⟩ = !s p := by
    rw [← hs.glue p hk, show (⟨C.glue p.1, jr⟩ : Point P.count) = P.gluePoint p from
      Point.ext_val (P.fst_gluePoint p).symm rfl]
  have hjr : jr.1 = P.count p.1 - 1 - p.2.1 := P.val_gluePoint hk
  let pt : Fin (P.count (C.glue p.1)) → Point P.count := fun k => ⟨C.glue p.1, k⟩
  have hne' : s ⟨C.glue p.1, jq⟩ ≠ s ⟨C.glue p.1, jr⟩ := fun e => hne (e.trans hr)
  have hkg : C.kind (C.glue p.1) = .glued := (C.kind_glue _).trans hk
  have hcount : P.count (C.glue p.1) = P.count p.1 := P.count_glue _
  have hblown : ((((P.selfCarrier hA).blownCount m p.1) : ℕ) : ℤ) = P.copiesOn m p.1 := by
    rw [copiesOn, ← Nat.cast_sum]
    rfl
  have hon : P.copiesOn m (C.glue p.1) = P.copiesOn m p.1 := copiesOn_glue hm.matching p.1
  have hgap : ∀ k k' : Fin (P.count (C.glue p.1)), k'.1 = k.1 + 1 →
      s ⟨C.glue p.1, k⟩ ≠ s ⟨C.glue p.1, k'⟩ →
      P.copiesOn m (C.glue p.1) - P.copiesBelow m (pt k).place -
        P.copiesBelow m (P.glueGap (pt k).place) = 0 := by
    intro k k' h₁ h₂
    refine h0 ⟨C.glue p.1, k⟩ ⟨C.glue p.1, k'⟩ hkg ((P.gapBefore_eq_iff).2 ⟨rfl, ?_⟩)
      fun e => h₂ e.symm
    simp only [Point.place, Fin.val_succ]
    omega
  have hp := p.2.2
  have hcp := cp.2
  have hcq := cq.2
  have hfst : ∀ k : Fin (P.count (C.glue p.1)),
      (P.glueGap (pt k).place).1 = p.1 := fun k => C.glue_glue p.1
  have hval : ∀ k : Fin (P.count (C.glue p.1)),
      (P.glueGap (pt k).place).2.1 =
        P.count (C.glue p.1) - (k.1 + 1) := fun k => rfl
  have hsum' : (P.selfCarrier hA).copyStart m p + cp.1 +
      ((P.selfCarrier hA).copyStart m (pt jq) + cq.1) + 1 =
        (P.selfCarrier hA).blownCount m p.1 := hsum
  have hcq' : cq.1 < m (pt jq) := hcq
  clear hsum hcq
  rcases Nat.lt_or_gt_of_ne (show jq.1 ≠ jr.1 from fun e => hne' (by rw [Fin.ext e])) with h | h
  · obtain ⟨k, k', h₁, h₂, h₃, h₄⟩ := exists_change (show jr.1 = jq.1 + (jr.1 - jq.1) by omega) hne'
    have a₁ := start_add_le (hA := hA) (m := m) (pt jq)
      (pt k).place rfl (show jq.1 < k.1 + 1 by omega)
    have a₂ := start_add_le (hA := hA) (m := m) p _ (hfst k) (by rw [hval k]; omega)
    have := hgap k k' h₁ h₄
    omega
  · obtain ⟨k, k', h₁, h₂, h₃, h₄⟩ :=
      exists_change (show jq.1 = jr.1 + (jq.1 - jr.1) by omega) hne'.symm
    have a₁ := below_le_start (hA := hA) (m := m) (pt jq)
      (pt k).place rfl (show k.1 + 1 ≤ jq.1 by omega)
    have a₂ := below_le_start (hA := hA) (m := m) p _ (hfst k) (by rw [hval k]; omega)
    have := hgap k k' h₁ h₄
    omega

/-- The curves left out are balanced at a gap where the class is. -/
theorem balanced_one_sub (hle : ∀ p, m p ≤ 1) {p : Point P.count}
    (h : P.copiesOn m p.1 - P.copiesBelow m p.place - P.copiesBelow m (P.glueGap p.place) = 0) :
    P.copiesOn (fun q => 1 - m q) p.1 - P.copiesBelow (fun q => 1 - m q) p.place -
      P.copiesBelow (fun q => 1 - m q) (P.glueGap p.place) = 0 := by
  have h₁ : ∀ d, P.copiesOn (fun q => 1 - m q) d = P.count d - P.copiesOn m d := fun d => by
    simp [copiesOn, Nat.cast_sub (hle _)]
  have h₂ : ∀ x : Place P.count, P.copiesBelow (fun q => 1 - m q) x = x.2.1 - P.copiesBelow m x :=
    fun x => by
      simp only [copiesBelow, Nat.cast_sub (hle _), Nat.cast_one, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, mul_one, Fin.card_filter_val_lt, sub_left_inj, Nat.cast_inj]
      exact min_eq_right (Nat.lt_succ_iff.1 x.2.2)
  have h₃ : (P.glueGap p.place).2.1 = P.count p.1 - p.place.2.1 := rfl
  have := p.2.2
  have h₄ : p.place.2.1 = p.2.1 + 1 := rfl
  rw [h₁, h₂, h₂]
  omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
