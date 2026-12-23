/-
Ties between the arcs next to a corner of a contour.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.Profile

/-!
# Ties next to a corner

A corner with no other corner on its point of the tree of a contour is joined round that point:
the successor of an occurrence of the point ties the arc right of the occurrence to the arc left
of its successor at every height near that of the point, and all occurrences but the corner are
inside arcs.  So ties at generic heights lead from the arc after the corner to the arc before
it.  The lifts on the line are kept: at a positive height one comes back to the corner itself,
at the height zero one reaches its next copy.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.Contour.TieStep`, `Surface.Contour.eqvGen_tieStep_of_ne_zero`,
  `Surface.Contour.eqvGen_tieStep_of_zero`.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Surface

namespace Contour

variable {D : Type} {π : Equiv.Perm D} {ℓ : D → ℝ} (c : Contour π ℓ) [Finite D]
variable (hℓ : ∀ d, 0 < ℓ d) (d : D)

/-- Inner points of two arcs of the line are one point of the tree, at a height outside `B`. -/
def TieStep (B : Set ℝ) (n m : ℤ) : Prop :=
  ∃ x ∈ Ioo (arcStart π ℓ d n) (arcStart π ℓ d (n + 1)),
    ∃ y ∈ Ioo (arcStart π ℓ d m) (arcStart π ℓ d (m + 1)),
      (c.line hℓ d).LineRel x y ∧ c.height d x ∉ B

include hℓ in
/-- Every position of the line is in one arc or at its start. -/
theorem exists_mem_arc (x : ℝ) :
    ∃ n : ℤ, x ∈ Ico (arcStart π ℓ d n) (arcStart π ℓ d (n + 1)) := by
  obtain ⟨r, q, t, hr, ht, rfl⟩ := exists_lift (π := π) hℓ d x
  have e := arcStart_eq (π := π) (ℓ := ℓ) d r q hr
  have hπ : (π ^ ((r : ℤ) + q * orderOf π)) d = (π ^ r) d := by
    rw [zpow_add, mul_comm q, zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one,
      one_zpow, mul_one]
  refine ⟨r + q * orderOf π, ?_⟩
  rw [arcStart_add_one, hπ, e]
  constructor <;> linarith [ht.1, ht.2]

variable {c hℓ d}

/-- A successor gives a tie of the arcs on the two sides. -/
theorem tieStep_of_isSucc {B : Set ℝ} (hB : B.Finite) {x y : ℝ} {n m : ℤ}
    (hxy : (c.line hℓ d).IsSucc x y)
    (hx : x ∈ Ico (arcStart π ℓ d n) (arcStart π ℓ d (n + 1)))
    (hy : y ∈ Ioc (arcStart π ℓ d m) (arcStart π ℓ d (m + 1))) :
    c.TieStep hℓ d B n m := by
  obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((hxy.and ((c.line hℓ d).eventually_notMem hB x)).and
    (Ioo_mem_nhdsGT (sub_pos.2 hx.2))).and (Ioo_mem_nhdsGT (sub_pos.2 hy.1))).exists
  exact ⟨x + t, ⟨by linarith [hx.1, h3.1], by linarith [h3.2]⟩, y - t,
    ⟨by linarith [h4.2], by linarith [hy.2, h4.1]⟩, h1, h2⟩

/-- Along successors which stay inside arcs the ties lead from the first to the last. -/
theorem eqvGen_tieStep_iterate {B : Set ℝ} (hB : B.Finite) {m : ℤ} :
    ∀ {k : ℕ} {x : ℝ} {n : ℤ}, x ∈ Ico (arcStart π ℓ d n) (arcStart π ℓ d (n + 1)) →
      (∀ i < k, 0 < i → ∀ j : ℤ, (c.line hℓ d).succ^[i] x ≠ arcStart π ℓ d j) →
      0 < k →
      (c.line hℓ d).succ^[k] x ∈ Ioc (arcStart π ℓ d m) (arcStart π ℓ d (m + 1)) →
      Relation.EqvGen (c.TieStep hℓ d B) n m := by
  intro k
  induction k with
  | zero => exact fun _ _ h => absurd h (lt_irrefl 0)
  | succ k ih =>
    intro x n hx hin _ hend
    set T := c.line hℓ d
    rw [iterate_succ_apply] at hend
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact .rel _ _ (tieStep_of_isSucc hB (T.isSucc_succ x) hx hend)
    obtain ⟨j, hj⟩ := exists_mem_arc hℓ d (T.succ x)
    have hne : T.succ x ≠ arcStart π ℓ d j := hin 1 (by omega) one_pos j
    refine .trans _ j _ (.rel _ _ (tieStep_of_isSucc hB (T.isSucc_succ x) hx
      ⟨lt_of_le_of_ne hj.1 hne.symm, hj.2.le⟩)) (ih hj (fun i hi h0 l => ?_) hk hend)
    rw [← iterate_succ_apply]
    exact hin (i + 1) (by omega) i.succ_pos l

/-- The ties lead from the arc after a corner of positive height to the arc before it, when no
other corner is on its point of the tree. -/
theorem eqvGen_tieStep_of_ne_zero {B : Set ℝ}
    (hu : ∀ k : ℤ, (c.line hℓ d).LineRel 0 (arcStart π ℓ d k) → (π ^ k) d = d)
    (hB : B.Finite) (h0 : c.height d 0 ≠ 0) :
    Relation.EqvGen (c.TieStep hℓ d B) (-1) 0 := by
  set T := c.line hℓ d
  have hmono := strictMono_arcStart (π := π) hℓ d
  have hs0 : arcStart π ℓ d 0 = 0 := arcStart_zero d
  have hlow : ∀ {x : ℝ}, T.LineRel 0 x → ∀ u ∈ uIcc 0 x, c.height d u ≠ 0 := fun h u hu e =>
    h0 (le_antisymm ((h.2 u hu).trans_eq e) (c.height_nonneg d 0))
  -- the point of the tree meets the line between two zeros
  obtain ⟨z, hz⟩ := c.exists_height_eq_zero d
  obtain ⟨v, hv, hfv⟩ := (c.periodic_height d).exists_mem_Ico₀ (linePeriod_pos hℓ d) z
  set w := v - linePeriod π ℓ d with hw
  have hfw : c.height d w = 0 := by
    rw [hw, (c.periodic_height d).sub_eq, ← hfv, hz]
  have hnode : ∀ {x : ℝ}, T.LineRel 0 x → x ∈ {x ∈ Icc w v | T.f x = T.f 0} := fun {x} h =>
    ⟨⟨not_lt.1 fun hx => hlow h w (mem_uIcc.2 (.inr ⟨hx.le, by linarith [hv.2]⟩)) hfw,
      not_lt.1 fun hx => hlow h v (mem_uIcc.2 (.inl ⟨hv.1, hx.le⟩)) (hfv ▸ hz)⟩, h.1.symm⟩
  -- no other start of an arc is on it
  have honly : ∀ k : ℤ, T.LineRel 0 (arcStart π ℓ d k) → k = 0 := by
    intro k hk
    by_contra hne
    have hper : Periodic (c.height d) (arcStart π ℓ d k) := fun t => by
      rw [add_comm t, ← c.height_zpow, hu k hk]
    rcases lt_or_gt_of_ne hne with h | h
    · have hneg := hs0 ▸ hmono h
      obtain ⟨y, hy, e⟩ := hper.neg.exists_mem_Ico (neg_pos.2 hneg) z (arcStart π ℓ d k)
      refine hlow hk y (mem_uIcc.2 (.inr ⟨hy.1, ?_⟩)) (e ▸ hz)
      linarith [hy.2]
    · have hpos := hs0 ▸ hmono h
      obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ hpos z
      exact hlow hk y (mem_uIcc.2 (.inl ⟨hy.1, hy.2.le⟩)) (e ▸ hz)
  obtain ⟨i, j, hij, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun i => T.succ^[i] 0) (t := {x ∈ Icc w v | T.f x = T.f 0})
    (fun i => hnode (T.lineRel_iterate_succ 0 i)) (T.finite_level _ _ _)
  have hex : ∃ k, 0 < k ∧ T.succ^[k] 0 = 0 := ⟨j - i, Nat.sub_pos_of_lt hij,
    T.injective_succ.iterate i (by
      rw [← iterate_add_apply, Nat.add_sub_cancel' hij.le]
      exact he.symm)⟩
  classical
  obtain ⟨hk, hk'⟩ := Nat.find_spec hex
  refine .symm _ _ (eqvGen_tieStep_iterate hB (x := 0) ?_ (fun i hi h l e => ?_) hk ?_)
  · exact ⟨hs0.le, by rw [← hs0]; exact hmono (lt_add_one 0)⟩
  · obtain rfl := honly l (e ▸ T.lineRel_iterate_succ 0 i)
    exact Nat.find_min hex hi ⟨h, e.trans hs0⟩
  · rw [hk', show (-1 : ℤ) + 1 = 0 from rfl, hs0]
    exact ⟨hs0 ▸ hmono (show (-1 : ℤ) < 0 by decide), le_rfl⟩

/-- The ties lead from the arc after a corner of height zero to the arc before its next copy,
when no other corner is on its point of the tree. -/
theorem eqvGen_tieStep_of_zero {B : Set ℝ}
    (hu : ∀ k : ℤ, (c.line hℓ d).LineRel 0 (arcStart π ℓ d k) → (π ^ k) d = d)
    (hB : B.Finite) (h0 : c.height d 0 = 0) {N : ℕ} (hN : 0 < N) (hfix : (π ^ N) d = d)
    (hmin : ∀ i, 0 < i → i < N → (π ^ i) d ≠ d) :
    Relation.EqvGen (c.TieStep hℓ d B) 0 (N - 1) := by
  set T := c.line hℓ d
  have hmono := strictMono_arcStart (π := π) hℓ d
  have hs0 : arcStart π ℓ d 0 = 0 := arcStart_zero d
  set S := arcStart π ℓ d N with hS
  have hfS : c.height d S = 0 := by
    have h := c.height_zpow d N 0
    rwa [zpow_natCast, hfix, h0, add_zero, eq_comm] at h
  have hzero : ∀ i, c.height d (T.succ^[i] 0) = 0 := fun i =>
    (T.lineRel_iterate_succ 0 i).1.symm.trans h0
  -- the successor of a zero is the next zero
  have hnext : ∀ x, c.height d x = 0 → x < T.succ x ∧ (x < S → T.succ x ≤ S) := by
    intro x hx
    obtain ⟨b, hb, -, hup, -⟩ := T.exists_isSucc x
    obtain rfl := T.isSucc_right_unique hb (T.isSucc_succ x)
    have hlt : x < T.succ x := by
      by_contra hle
      obtain ⟨ε, hε, s, hs, hr⟩ := T.slope_right x
      obtain ⟨t, h1, ht⟩ := (hb.and (Ioo_mem_nhdsGT hε)).exists
      have h2 := h1.2 x (mem_uIcc.2 (.inr ⟨by linarith [not_lt.1 hle, ht.1], by linarith [ht.1]⟩))
      have h3 := T.nonneg (x + t)
      rw [hr t ⟨ht.1.le, ht.2.le⟩] at h2 h3
      rw [show T.f x = 0 from hx] at h2 h3
      rcases hs with rfl | rfl <;> linarith [ht.1]
    refine ⟨hlt, fun hxS => not_lt.1 fun h => ?_⟩
    have := hup hlt S ⟨hxS, h⟩
    change c.height d x < c.height d S at this
    rw [hx, hfS] at this
    exact lt_irrefl 0 this
  have hstrict : StrictMono fun i => T.succ^[i] (0 : ℝ) := strictMono_nat_of_lt_succ fun i => by
    rw [iterate_succ_apply']
    exact (hnext _ (hzero i)).1
  have hNpos : (0 : ℤ) < N := by exact_mod_cast hN
  have hS0 : 0 < S := by rw [hS, ← hs0]; exact hmono hNpos
  have hbd : ∀ i, (∀ k ≤ i, 0 < k → ∀ l : ℤ, T.succ^[k] 0 ≠ arcStart π ℓ d l) →
      T.succ^[i] 0 < S := by
    intro i
    induction i with
    | zero => exact fun _ => hS0
    | succ i ih =>
      intro h
      refine lt_of_le_of_ne ?_ (h (i + 1) le_rfl i.succ_pos N)
      rw [iterate_succ_apply']
      exact (hnext _ (hzero i)).2 (ih fun k hk => h k (hk.trans i.le_succ))
  have hex : ∃ k, 0 < k ∧ ∃ l : ℤ, T.succ^[k] 0 = arcStart π ℓ d l := by
    by_contra hno
    push Not at hno
    obtain ⟨i, j, hij, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
      (f := fun i => T.succ^[i] 0) (t := {x ∈ Icc 0 S | T.f x = 0}) (fun i =>
        ⟨⟨hstrict.monotone i.zero_le, (hbd i fun k _ hk => hno k hk).le⟩, hzero i⟩)
      (T.finite_level _ _ _)
    exact (hstrict hij).ne he
  classical
  obtain ⟨hk, l, hl⟩ := Nat.find_spec hex
  set k := Nat.find hex
  have hin : ∀ i < k, 0 < i → ∀ j : ℤ, T.succ^[i] 0 ≠ arcStart π ℓ d j := fun i hi h j e =>
    Nat.find_min hex hi ⟨h, j, e⟩
  have hpos : 0 < T.succ^[k] 0 := hstrict hk
  have hle : T.succ^[k] 0 ≤ S := by
    obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hk
    rw [hk', Nat.succ_eq_add_one, zero_add, add_comm 1, iterate_succ_apply']
    exact (hnext _ (hzero k')).2 (hbd k' fun i hi => hin i (by omega))
  obtain rfl : l = N := by
    rw [hl] at hpos hle
    have h1 : 0 < l := hmono.lt_iff_lt.1 (hs0.symm ▸ hpos)
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h1.le
    have h2 : i ≤ N := by exact_mod_cast hmono.le_iff_le.1 hle
    by_contra hne
    have hfix' := hu i (hl ▸ T.lineRel_iterate_succ 0 k)
    rw [zpow_natCast] at hfix'
    exact hmin i (by exact_mod_cast h1) (lt_of_le_of_ne h2 fun e => hne (by rw [e])) hfix'
  refine eqvGen_tieStep_iterate hB (x := 0) ?_ hin hk ?_
  · exact ⟨hs0.le, by rw [← hs0]; exact hmono (lt_add_one 0)⟩
  · rw [hl, sub_add_cancel]
    exact ⟨hmono (sub_one_lt _), le_rfl⟩

end Contour

end Surface

end
