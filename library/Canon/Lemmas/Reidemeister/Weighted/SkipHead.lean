/-
The weights after the removal of points as sums over the stretches of the cycles.
-/
import Canon.Lemmas.Reidemeister.Weighted.Skip
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic

/-!
# Stretches of removed points

When the points of a list are taken out of the cycles of a permutation, every removed point is
joined to the last kept point before it, its head, or, on a cycle that disappears, to the last
point of the cycle that was removed.  The weights left are sums over the points with one head.

## Main result

* `Reidemeister.exists_skipHead`.
-/

namespace Reidemeister

variable {α A : Type*} [DecidableEq α] [Fintype α] [AddCommGroup A]

/-- The data of the heads of the points when the points of `l` are taken out of the cycles. -/
structure IsSkipHead (σ : Equiv.Perm α) (ω : α → A) (l : List α) (h : α → α) : Prop where
  /-- A kept point is its own head. -/
  apply_of_notMem : ∀ p ∉ l, h p = p
  /-- The removed points stay fixed. -/
  fixed : ∀ r ∈ l, skipList σ l r = r
  /-- A removed successor has the same head. -/
  head_succ : ∀ p, σ p ∈ l → h (σ p) = h p
  /-- Before a kept successor stands the kept predecessor. -/
  succ_head : ∀ p, σ p ∉ l → skipList σ l (h p) = σ p
  /-- A point is joined to its head through removed points. -/
  linked : ∀ p, Relation.EqvGen (fun a b => σ a = b ∧ b ∈ l) p (h p)
  /-- The weight of a kept point is the sum over the points with this head. -/
  weight : ∀ q ∉ l, skipListWeight σ ω l q = ∑ p with h p = q, ω p
  /-- The weights left behind are the sums over the points with one removed head. -/
  loopWeight_eq : skipListLoopWeight σ ω l =
    ({r | r ∈ l ∧ h r = r} : Finset α).val.map fun r => ∑ p with h p = r, ω p

/-- A weight left behind is the sum over the points with one removed head. -/
theorem IsSkipHead.loopWeight {σ : Equiv.Perm α} {ω : α → A} {l : List α} {h : α → α}
    (H : IsSkipHead σ ω l h) (x : A) (hx : x ∈ skipListLoopWeight σ ω l) :
    ∃ r ∈ l, x = ∑ p with h p = r, ω p := by
  rw [H.loopWeight_eq, Multiset.mem_map] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  exact ⟨r, (Finset.mem_filter.1 hr).2.1, rfl⟩

/-- **Stretches.**  The heads exist. -/
theorem exists_skipHead (σ : Equiv.Perm α) (ω : α → A) {l : List α} (hl : l.Nodup) :
    ∃ h, IsSkipHead σ ω l h := by
  induction l with
  | nil =>
    refine ⟨id, fun p _ => rfl, by simp, by simp, fun p _ => rfl,
      fun p => Relation.EqvGen.refl p, fun q _ => ?_, by simp [skipListLoopWeight]⟩
    simp [skipListWeight, Finset.filter_eq']
  | cons q l ih =>
    obtain ⟨hql, hnd⟩ := List.nodup_cons.1 hl
    obtain ⟨h, H⟩ := ih hnd
    set τ := skipList σ l with hτ
    set y := τ⁻¹ q with hy
    have hτy : τ y = q := τ.apply_symm_apply q
    have hyl : y ∉ l := fun hm => by
      rw [← hτy, H.fixed y hm] at hql
      exact hql hm
    -- the predecessor of the new point is the head of the point before it
    have hhead : h (σ⁻¹ q) = y := by
      have e := H.succ_head (σ⁻¹ q) (by
        rw [show σ (σ⁻¹ q) = q from σ.apply_symm_apply q]; exact hql)
      rw [show σ (σ⁻¹ q) = q from σ.apply_symm_apply q] at e
      exact τ.injective (e.trans hτy.symm)
    have hmono : ∀ a b, Relation.EqvGen (fun a b => σ a = b ∧ b ∈ l) a b →
        Relation.EqvGen (fun a b => σ a = b ∧ b ∈ q :: l) a b := fun a b =>
      fun hh => Relation.EqvGen.mono (fun _ _ hab => ⟨hab.1, List.mem_cons_of_mem _ hab.2⟩) _ _ hh
    have hqy : Relation.EqvGen (fun a b => σ a = b ∧ b ∈ q :: l) q y := by
      refine Relation.EqvGen.trans _ (σ⁻¹ q) _ (Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ ⟨σ.apply_symm_apply q, List.mem_cons_self⟩)) ?_
      rw [← hhead]
      exact hmono _ _ (H.linked _)
    refine ⟨fun p => if h p = q then y else h p, ⟨fun p hp => ?_, fun r hr => ?_,
      fun p hp => ?_, fun p hp => ?_, fun p => ?_, fun p hp => ?_, ?_⟩⟩
    · rw [List.mem_cons, not_or] at hp
      rw [H.apply_of_notMem p hp.2, if_neg hp.1]
    · rw [skipList]
      rcases List.mem_cons.1 hr with rfl | hr
      · exact skipPoint_self _ _
      · have hrq : r ≠ q := fun e => hql (e ▸ hr)
        rw [skipPoint_apply_of_ne _ (by rw [H.fixed r hr]; exact hrq) hrq, H.fixed r hr]
    · rcases List.mem_cons.1 hp with hpq | hp
      · have e : h (σ p) = q := by rw [hpq, H.apply_of_notMem q hql]
        have e' : h p = y := by rw [← hhead, ← hpq, show σ⁻¹ (σ p) = p from σ.symm_apply_apply p]
        rw [if_pos e, e']
        split_ifs <;> rfl
      · rw [H.head_succ p hp]
    · rw [List.mem_cons, not_or] at hp
      have e := H.succ_head p hp.2
      rw [skipList, ← hτ]
      split_ifs with hpq
      · rw [skipPoint_apply_of_eq _ hτy, ← hpq]
        exact e
      · rw [skipPoint_apply_of_ne _ (by rw [e]; exact hp.1) hpq]
        exact e
    · split_ifs with hpq
      · exact Relation.EqvGen.trans _ _ _ (hpq ▸ hmono _ _ (H.linked p)) hqy
      · exact hmono _ _ (H.linked p)
    · rw [List.mem_cons, not_or] at hp
      rw [skipListWeight, ← hτ]
      by_cases hpy : p = y
      · have hyq : y ≠ q := hpy ▸ hp.1
        rw [hpy, skipWeight_of_eq _ _ hyq hτy, H.weight y hyl, H.weight q hql,
          ← Finset.sum_union (Finset.disjoint_filter.2 fun a _ e1 e2 => hyq (e1.symm.trans e2))]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext a
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (e | e)
          · rw [if_neg (e ▸ hyq), e]
          · rw [if_pos e]
        · intro e
          by_cases ha : h a = q
          · exact Or.inr ha
          · rw [if_neg ha] at e
            exact Or.inl e
      · have hne : τ p ≠ q := fun e => hpy (τ.injective (e.trans hτy.symm))
        rw [skipWeight_of_ne _ _ hp.1 hne, H.weight p hp.2]
        refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun _ _ => rfl
        by_cases ha : h a = q
        · rw [if_pos ha, ha]
          exact iff_of_false (Ne.symm hp.1) (Ne.symm hpy)
        · rw [if_neg ha]
    · rw [skipListLoopWeight, H.loopWeight_eq, skipLoopWeight, ← hτ]
      have hiff : τ q = q ↔ y = q := by
        rw [hy, Equiv.Perm.inv_eq_iff_eq]
        exact ⟨Eq.symm, Eq.symm⟩
      by_cases hyq : y = q
      · have hh : (fun p => if h p = q then y else h p) = h := funext fun p => by
          split_ifs with e
          · rw [hyq, e]
          · rfl
        have hset : ({r | r ∈ q :: l ∧ h r = r} : Finset α) =
            insert q ({r | r ∈ l ∧ h r = r} : Finset α) := by
          ext r
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_cons]
          constructor
          · rintro ⟨e | e, e'⟩
            exacts [Or.inl e, Or.inr ⟨e, e'⟩]
          · rintro (rfl | ⟨e, e'⟩)
            exacts [⟨Or.inl rfl, H.apply_of_notMem _ hql⟩, ⟨Or.inr e, e'⟩]
        have hh' : ∀ p, (if h p = q then y else h p) = h p := congrFun hh
        simp only [hh', if_pos (hiff.2 hyq)]
        rw [hset, Finset.insert_val_of_notMem (by simp [hql]), Multiset.map_cons, H.weight q hql,
          add_comm, Multiset.singleton_add]
      · rw [if_neg (mt hiff.1 hyq), add_zero]
        have hfix : ∀ r, r ∈ l ∧ h r = r ↔
            r ∈ q :: l ∧ (if h r = q then y else h r) = r := by
          intro r
          constructor
          · rintro ⟨e, e'⟩
            have hrq : r ≠ q := fun e'' => hql (e'' ▸ e)
            exact ⟨List.mem_cons_of_mem _ e, by rw [e', if_neg hrq]⟩
          · rintro ⟨e, e'⟩
            rcases List.mem_cons.1 e with rfl | e
            · rw [if_pos (H.apply_of_notMem _ hql)] at e'
              exact absurd e' hyq
            · refine ⟨e, ?_⟩
              split_ifs at e' with e''
              · exact absurd (e' ▸ e) hyl
              · exact e'
        refine Multiset.map_congr (by congr 1; ext r; simp [hfix]) fun r hr => ?_
        have hrl : r ∈ q :: l ∧ (if h r = q then y else h r) = r :=
          (Finset.mem_filter.1 hr).2
        obtain ⟨hrl, hhr⟩ := (hfix r).2 hrl
        have hry : r ≠ y := fun e => hyl (e ▸ hrl)
        refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun _ _ => rfl
        by_cases ha : h a = q
        · rw [if_pos ha, ha]
          exact iff_of_false (fun e => hql (e ▸ hrl)) hry.symm
        · rw [if_neg ha]

end Reidemeister
