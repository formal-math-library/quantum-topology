/-
Chains on the steps of traces and the sides that they cross.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.FiniteSide
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.SideWeight
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.TraceKinds

/-!
# Chains of traces

A chain gives a number modulo two to every crossing of a trace with a side of its flag, the same
on both flags of the side.  Its ends are the traces with an odd sum.  Counted side by side it is
a function of the sides of the flags: for the changes of a function of the regions, the sum of
its values at the two names of the side.  A finite chain without ends consists of whole trace
curves, so where these bound, it is given by a weight of the cells.

## Main definitions

* `NormalSurfaces.Haken.Naming.IsTraceChain`, `chainEnds`, `sideCount`: chains.
* `NormalSurfaces.Haken.Naming.nameValue`: the values of a function of regions at the cells.

## Main results

* `NormalSurfaces.Haken.Naming.exists_isTraceChain_ends`: chains with given ends.
* `NormalSurfaces.Haken.Naming.exists_isSideWeight_of_cycle`: chains without ends bound.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}

/-- The name of a cell: the point, the arc and the piece. -/
def cellName : Fin 3 → Fin 3 := ![2, 1, 0]

open scoped Classical in
/-- A trace crosses an even number of the sides of its flag. -/
theorem sum_crossesKind (p : CellFlag x × ℕ) :
    ∑ k, (if N.CrossesKind k p then 1 else 0 : ZMod 2) = 0 := by
  rw [Fin.sum_univ_three]
  show (if CrossesSide p.1 N.piece N.arc p.2 then 1 else 0 : ZMod 2) +
    (if CrossesSide p.1 N.piece N.point p.2 then 1 else 0) +
    (if CrossesSide p.1 N.arc N.point p.2 then 1 else 0) = 0
  unfold CrossesSide
  by_cases h₀ : p.2 < flagHeight N.piece p.1 <;> by_cases h₁ : p.2 < flagHeight N.arc p.1 <;>
    by_cases h₂ : p.2 < flagHeight N.point p.1 <;> simp [h₀, h₁, h₂] <;> decide

variable (N) in
/-- A finite chain along traces of `J`. -/
structure IsTraceChain (J : Set (CellFlag x × ℕ)) (c : Fin 3 → CellFlag x × ℕ → ZMod 2) :
    Prop where
  /-- It is finite. -/
  finite : {i : Fin 3 × (CellFlag x × ℕ) | c i.1 i.2 ≠ 0}.Finite
  /-- It lies on crossed sides of traces of `J`. -/
  support : ∀ k p, c k p ≠ 0 → N.CrossesKind k p ∧ p ∈ J
  /-- It has one value on the two flags of a side. -/
  flip : ∀ k p, N.CrossesKind k p → c k (N.kindFlip k p) = c k p

/-- The ends of a chain. -/
def chainEnds (c : Fin 3 → CellFlag x × ℕ → ZMod 2) (p : CellFlag x × ℕ) : ZMod 2 :=
  ∑ k, c k p

variable (N) in
/-- A chain counted side by side. -/
def sideCount (c : Fin 3 → CellFlag x × ℕ → ZMod 2) (k : Fin 3) (y : CellFlag x) : ZMod 2 :=
  ∑ v ∈ Finset.range (2 * N.total y + 1), c k (y, v)

/-- The values of a function of the regions at the cells of a flag. -/
def nameValue (N : Naming g hx) (F : CellFlag x × ℕ → ZMod 2) (m : Fin 3) (y : CellFlag x) :
    ZMod 2 :=
  F (y, flagHeight (N.names (cellName m)) y)

variable {J : Set (CellFlag x × ℕ)}

namespace IsTraceChain

variable {c c' : Fin 3 → CellFlag x × ℕ → ZMod 2}

/-- Chains add. -/
theorem add (h : N.IsTraceChain J c) (h' : N.IsTraceChain J c') : N.IsTraceChain J (c + c') where
  finite := (h.finite.union h'.finite).subset fun i hi => by
    by_contra hne
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hne
    exact hi (by simp [hne.1, hne.2])
  support k p hp := by
    by_cases hc : c k p = 0
    · exact h'.support k p (by simpa [hc] using hp)
    · exact h.support k p hc
  flip k p hk := by simp only [Pi.add_apply, h.flip k p hk, h'.flip k p hk]

/-- Finitely many chains add. -/
theorem sum {ι : Type*} (s : Finset ι) {c : ι → Fin 3 → CellFlag x × ℕ → ZMod 2}
    (h : ∀ i ∈ s, N.IsTraceChain J (c i)) : N.IsTraceChain J (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The count is finite. -/
theorem finite_sideCount (h : N.IsTraceChain J c) :
    {i : Fin 3 × CellFlag x | N.sideCount c i.1 i.2 ≠ 0}.Finite := by
  refine (h.finite.image fun i => (i.1, i.2.1)).subset fun i hi => ?_
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  exact ⟨(i.1, i.2, v), hv, rfl⟩

/-- The count has one value at both flags of a side. -/
theorem sideCount_flip (h : N.IsTraceChain J c) (k : Fin 3) (y : CellFlag x) :
    N.sideCount c k (flips g hx k y) = N.sideCount c k y := by
  have key : ∀ z v, c k (z, v) ≠ 0 → (N.kindFlip k (z, v)).1 = flips g hx k z ∧
      (N.kindFlip k (z, v)).2 < 2 * N.total (flips g hx k z) + 1 ∧
      N.kindFlip k (N.kindFlip k (z, v)) = (z, v) ∧
      c k (flips g hx k z, (N.kindFlip k (z, v)).2) = c k (z, v) := fun z v hv => by
    have hk := (h.support k _ hv).1
    have e : (N.kindFlip k (z, v)).1 = flips g hx k z := kindFlip_fst k (z, v)
    refine ⟨e, e ▸ hk.kindFlip.1.lt, hk.kindFlip.2, ?_⟩
    rw [← e]
    exact h.flip k _ hk
  have hinv : flips g hx k (flips g hx k y) = y := by
    fin_cases k
    exacts [(g.isFlagSurface hx).invol₀ y, (g.isFlagSurface hx).invol₁ y,
      (g.isFlagSurface hx).invol₂ y]
  refine Finset.sum_bij_ne_zero (fun v _ _ => (N.kindFlip k (flips g hx k y, v)).2)
    (fun v _ hv => Finset.mem_range.2 (by simpa only [hinv] using (key _ v hv).2.1))
    (fun v _ hv w _ hw e => ?_) (fun v _ hv => ?_) fun v _ hv => ?_
  · have e' : N.kindFlip k (flips g hx k y, v) = N.kindFlip k (flips g hx k y, w) :=
      Prod.ext ((key _ v hv).1.trans (key _ w hw).1.symm) e
    exact congrArg Prod.snd ((key _ v hv).2.2.1.symm.trans
      ((congrArg (N.kindFlip k) e').trans (key _ w hw).2.2.1))
  · obtain ⟨he, hlt, hback, hval⟩ := key y v hv
    refine ⟨_, Finset.mem_range.2 hlt, hval ▸ hv, ?_⟩
    show (N.kindFlip k (flips g hx k y, (N.kindFlip k (y, v)).2)).2 = v
    rw [← he, Prod.mk.eta, hback]
  · obtain ⟨-, -, -, hval⟩ := key _ v hv
    rw [hinv] at hval
    exact hval.symm

end IsTraceChain

/-- The count is even at a flag when no trace of the flag is an end. -/
theorem sum_sideCount (c : Fin 3 → CellFlag x × ℕ → ZMod 2) (y : CellFlag x) :
    ∑ k, N.sideCount c k y = ∑ v ∈ Finset.range (2 * N.total y + 1), chainEnds c (y, v) :=
  Finset.sum_comm

open scoped Classical in
/-- **The changes of a function, counted on a side**, are its values at the two cells. -/
theorem sideCount_change (F : CellFlag x × ℕ → ZMod 2) (k : Fin 3) (y : CellFlag x) :
    N.sideCount (fun k p => if N.CrossesKind k p then F p + F (p.1, p.2 + 1) else 0) k y =
      ∑ m ∈ Finset.univ.erase k, N.nameValue F m y := by
  have hle : ∀ a, flagHeight (N.names a) y ≤ 2 * N.total y + 1 := fun a =>
    Nat.le_succ_of_le (N.flagHeight_le a y)
  have e := sum_neighbours_between (fun v => F (y, v)) (hle (sideNames k).1) (hle (sideNames k).2)
  rw [sideCount]
  refine (Finset.sum_congr rfl fun v _ => ?_).trans (e.trans ?_)
  · show (if N.CrossesKind k (y, v) then F (y, v) + F (y, v + 1) else 0) = _
    unfold CrossesKind CrossesSide
    split_ifs <;> rfl
  · obtain rfl | rfl | rfl := (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k
    · rw [show Finset.univ.erase (0 : Fin 3) = {2, 1} by decide, Finset.sum_pair (by decide)]
      rfl
    · rw [show Finset.univ.erase (1 : Fin 3) = {2, 0} by decide, Finset.sum_pair (by decide)]
      rfl
    · rw [show Finset.univ.erase (2 : Fin 3) = {1, 0} by decide, Finset.sum_pair (by decide)]
      rfl

/-- The values of a function that is constant on patches are constant round each cell. -/
theorem nameValue_flips {F : CellFlag x × ℕ → ZMod 2}
    (hF : ∀ p q, N.patchSetoid p q → F p = F q) {m k : Fin 3} (hk : k ≠ m) (y : CellFlag x) :
    N.nameValue F m (flips g hx k y) = N.nameValue F m y := by
  have he : ∀ h, Surrounds y N.piece N.arc h → F (y.endFlip, h) = F (y, h) := fun h hs =>
    (hF (y, h) (y.endFlip, h) (Relation.EqvGen.rel _ _ (Or.inl ⟨hs, rfl⟩))).symm
  have hs : ∀ h, Surrounds y N.piece N.point h →
      F (y.sideFlip, sideHeight y (N.total y) h) = F (y, h) := fun h hs =>
    (hF (y, h) (y.sideFlip, sideHeight y (N.total y) h)
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨hs, rfl⟩)))).symm
  have ht : ∀ h, Surrounds y N.arc N.point h → F (g.sheetFlip hx y, h) = F (y, h) := fun h hs =>
    (hF (y, h) (g.sheetFlip hx y, h) (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨hs, rfl⟩)))).symm
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      m = 0 ∧ k = 1 ∨ m = 0 ∧ k = 2 ∨ m = 1 ∧ k = 0 ∨ m = 1 ∧ k = 2 ∨ m = 2 ∧ k = 0 ∨
        m = 2 ∧ k = 1 := by revert m k; decide
  · rw [nameValue, nameValue, (flips_apply y).2.1]
    show F (y.sideFlip, flagHeight N.point y.sideFlip) = F (y, flagHeight N.point y)
    rw [(N.flagHeight_piece_sideFlip y).2, hs _ (surrounds_self y N.piece N.point).2]
  · rw [nameValue, nameValue, (flips_apply y).2.2]
    show F (g.sheetFlip hx y, flagHeight N.point (g.sheetFlip hx y)) = F (y, flagHeight N.point y)
    rw [(N.flagHeight_arc_sheetFlip y).2, ht _ (surrounds_self y N.arc N.point).2]
  · rw [nameValue, nameValue, (flips_apply y).1]
    show F (y.endFlip, flagHeight N.arc y.endFlip) = F (y, flagHeight N.arc y)
    rw [(N.flagHeight_piece_endFlip y).2, he _ (surrounds_self y N.piece N.arc).2]
  · rw [nameValue, nameValue, (flips_apply y).2.2]
    show F (g.sheetFlip hx y, flagHeight N.arc (g.sheetFlip hx y)) = F (y, flagHeight N.arc y)
    rw [(N.flagHeight_arc_sheetFlip y).1, ht _ (surrounds_self y N.arc N.point).1]
  · rw [nameValue, nameValue, (flips_apply y).1]
    show F (y.endFlip, flagHeight N.piece y.endFlip) = F (y, flagHeight N.piece y)
    rw [(N.flagHeight_piece_endFlip y).1, he _ (surrounds_self y N.piece N.arc).1]
  · rw [nameValue, nameValue, (flips_apply y).2.1]
    show F (y.sideFlip, flagHeight N.piece y.sideFlip) = F (y, flagHeight N.piece y)
    rw [(N.flagHeight_piece_sideFlip y).1, hs _ (surrounds_self y N.piece N.point).1]

variable (hJ : ∀ p q, N.TraceStep p q → p ∈ J → q ∈ J)
include hJ

/-- A set closed under steps holds whole trace curves. -/
theorem mem_iff_of_traceSetoid {p q : CellFlag x × ℕ} (h : N.traceSetoid p q) :
    p ∈ J ↔ q ∈ J := by
  induction h with
  | rel p q h => exact ⟨hJ p q h, hJ q p h.symm⟩
  | refl p => rfl
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ ih ih' => exact ih.trans ih'

open scoped Classical in
/-- A chain joining two traces of one curve. -/
theorem exists_isTraceChain_pair {p q : CellFlag x × ℕ} (h : N.traceSetoid p q) :
    p ∈ J → ∃ c, N.IsTraceChain J c ∧ ∀ r, chainEnds c r =
      (if r = p then 1 else 0) + if r = q then 1 else 0 := by
  induction h with
  | rel p q h =>
    intro hp
    obtain ⟨j, hj, rfl⟩ := exists_kind_of_traceStep h
    refine ⟨fun k r => if k = j ∧ (r = p ∨ r = N.kindFlip j p) then 1 else 0, ⟨?_, ?_, ?_⟩,
      fun r => ?_⟩
    · refine (Set.toFinite {(j, p), (j, N.kindFlip j p)}).subset ?_
      rintro ⟨k, r⟩ hr
      by_cases hc : k = j ∧ (r = p ∨ r = N.kindFlip j p)
      · obtain ⟨rfl, rfl | rfl⟩ := hc <;> simp
      · exact absurd (if_neg hc) hr
    · intro k r hr
      by_cases hc : k = j ∧ (r = p ∨ r = N.kindFlip j p)
      · obtain ⟨rfl, rfl | rfl⟩ := hc
        exacts [⟨hj, hp⟩, ⟨hj.kindFlip.1, hJ _ _ h hp⟩]
      · exact absurd (if_neg hc) hr
    · intro k r hk
      refine if_congr (and_congr_right ?_) rfl rfl
      rintro rfl
      refine ⟨?_, ?_⟩
      · rintro (e | e)
        · exact Or.inr (by rw [← hk.kindFlip.2, e])
        · exact Or.inl (by rw [← hk.kindFlip.2, e, hj.kindFlip.2])
      · rintro (rfl | rfl)
        exacts [Or.inr rfl, Or.inl hj.kindFlip.2]
    · rw [chainEnds, Finset.sum_eq_single j (fun k _ hk => if_neg fun e => hk e.1) (by simp)]
      by_cases h₀ : r = p
      · simp [h₀, (traceStep_kindFlip hj).ne]
      · simp [h₀]
  | refl p =>
    exact fun _ => ⟨0, ⟨by simp, by simp, by simp⟩, fun r => by
      rw [CharTwo.add_self_eq_zero]; exact Finset.sum_const_zero⟩
  | symm p q h ih =>
    intro hq
    obtain ⟨c, hc, he⟩ := ih ((mem_iff_of_traceSetoid hJ h).2 hq)
    exact ⟨c, hc, fun r => (he r).trans (add_comm _ _)⟩
  | trans p q r h _ ih ih' =>
    intro hp
    obtain ⟨c, hc, he⟩ := ih hp
    obtain ⟨c', hc', he'⟩ := ih' ((mem_iff_of_traceSetoid hJ h).1 hp)
    refine ⟨c + c', hc.add hc', fun s => ?_⟩
    simp only [chainEnds, Pi.add_apply, Finset.sum_add_distrib] at he he' ⊢
    rw [he, he', add_assoc, ← add_assoc (if s = q then (1 : ZMod 2) else 0),
      CharTwo.add_self_eq_zero, zero_add]

open scoped Classical in
/-- **Chains with given ends**: finitely many traces, evenly many on each trace curve. -/
theorem exists_isTraceChain_ends (S : Finset (CellFlag x × ℕ)) (hS : ∀ p ∈ S, p ∈ J)
    (heven : ∀ p ∈ S, ((S.filter fun q => N.traceSetoid p q).card : ZMod 2) = 0) :
    ∃ c, N.IsTraceChain J c ∧ ∀ r, chainEnds c r = if r ∈ S then 1 else 0 := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨0, ⟨by simp, by simp, by simp⟩, fun r => by simp [chainEnds]⟩
    obtain ⟨q, hq, hqp⟩ : ∃ q ∈ S.filter (fun q => N.traceSetoid p q), q ≠ p := by
      by_contra hno
      push Not at hno
      have e : S.filter (fun q => N.traceSetoid p q) = {p} :=
        Finset.eq_singleton_iff_unique_mem.2
          ⟨Finset.mem_filter.2 ⟨hp, Setoid.refl' _ p⟩, hno⟩
      have h := heven p hp
      rw [e] at h
      simp at h
    obtain ⟨hqS, hpq⟩ := Finset.mem_filter.1 hq
    have hsub : ({p, q} : Finset (CellFlag x × ℕ)) ⊆ S := by
      simp [Finset.insert_subset_iff, hp, hqS]
    have hlt := Finset.sdiff_ssubset hsub (Finset.insert_nonempty _ _)
    obtain ⟨c, hc, hce⟩ := ih _ hlt (fun r hr => hS r (Finset.mem_sdiff.1 hr).1) fun r hr => by
      have e := heven r (Finset.mem_sdiff.1 hr).1
      rw [← Finset.sdiff_union_of_subset hsub, Finset.filter_union,
        Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter Finset.sdiff_disjoint), Nat.cast_add] at e
      have hpair : ((({p, q} : Finset _).filter fun s => N.traceSetoid r s).card : ZMod 2) = 0 := by
        by_cases hrp : N.traceSetoid r p
        · rw [Finset.filter_true_of_mem (fun s hs => ?_), Finset.card_pair hqp.symm]
          · rfl
          · rcases Finset.mem_insert.1 hs with rfl | hs
            · exact hrp
            · rw [Finset.mem_singleton.1 hs]
              exact Setoid.trans' _ hrp hpq
        · rw [Finset.filter_false_of_mem (fun s hs => ?_)]
          · rfl
          · rcases Finset.mem_insert.1 hs with rfl | hs
            · exact hrp
            · rw [Finset.mem_singleton.1 hs]
              exact fun h => hrp (Setoid.trans' _ h (Setoid.symm' _ hpq))
      rwa [hpair, add_zero] at e
    obtain ⟨d, hd, hde⟩ := exists_isTraceChain_pair hJ hpq (hS p hp)
    refine ⟨c + d, hc.add hd, fun r => ?_⟩
    simp only [chainEnds, Pi.add_apply, Finset.sum_add_distrib] at hce hde ⊢
    rw [hce, hde]
    by_cases h₁ : r = p
    · simp [h₁, hp, hqp.symm]
    by_cases h₂ : r = q
    · simp [h₂, hqS, hqp]
    simp [h₁, h₂]

omit hJ

/-- **A finite chain without ends consists of whole curves.** -/
theorem IsTraceChain.exists_curves_of_cycle {c : Fin 3 → CellFlag x × ℕ → ZMod 2}
    (h : N.IsTraceChain J c) (h0 : ∀ p, chainEnds c p = 0) :
    ∃ C : Set (CellFlag x × ℕ), C.Finite ∧ C ⊆ J ∧ (∀ p ∈ C, N.IsTrace p.1 p.2) ∧
      (∀ p q, N.TraceStep p q → p ∈ C → q ∈ C) ∧ ∀ k p, N.CrossesKind k p →
        (c k p ≠ 0 ↔ p ∈ C) := by
  classical
  have hone : ∀ p, (∃ k, c k p ≠ 0) → ∀ k, N.CrossesKind k p → c k p ≠ 0 := by
    intro p hp k hk
    have key : ∀ (a : Fin 3 → ZMod 2) (b : Fin 3 → Bool),
        ∑ k, (if b k = true then 1 else 0 : ZMod 2) = 0 → (∀ k, a k ≠ 0 → b k = true) →
          ∑ k, a k = 0 → (∃ k, a k ≠ 0) → ∀ k, b k = true → a k ≠ 0 := by decide
    exact key (fun k => c k p) (fun k => decide (N.CrossesKind k p))
      (by simpa only [decide_eq_true_eq] using N.sum_crossesKind p)
      (fun j hj => decide_eq_true (h.support j p hj).1) (h0 p) hp k (decide_eq_true hk)
  refine ⟨{p | ∃ k, c k p ≠ 0}, ?_, fun p ⟨k, hk⟩ => (h.support k p hk).2,
    fun p ⟨k, hk⟩ => (h.support k p hk).1.isTrace, fun p q hpq hp => ?_,
    fun k p hk => ⟨fun hne => ⟨k, hne⟩, fun hp => hone p hp k hk⟩⟩
  · exact (h.finite.image Prod.snd).subset fun p ⟨k, hk⟩ => ⟨(k, p), hk, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := exists_kind_of_traceStep hpq
    exact ⟨j, by rw [h.flip j p hj]; exact hone p hp j hj⟩

/-- **A finite chain without ends is bounded by a finite side.** -/
theorem exists_isSideWeight_of_cycle
    (hsurf : IsExactSurface (endPerm x) (sidePerm x) (g.sheetPerm hx))
    (hsc : IsFlipSimplyConnected ![endPerm x, sidePerm x, g.sheetPerm hx])
    {c : Fin 3 → CellFlag x × ℕ → ZMod 2} (h : N.IsTraceChain J c)
    (h0 : ∀ p, chainEnds c p = 0) :
    ∃ (C : Set (CellFlag x × ℕ)) (f : CellFlag x × ℕ → Bool), C.Finite ∧ C ⊆ J ∧
      (∀ p q, N.TraceStep p q → p ∈ C → q ∈ C) ∧ N.IsFiniteSide C f ∧
      IsSideWeight (flips g hx) (N.sideCount c)
        (N.nameValue fun p => if f p = true then 1 else 0) := by
  classical
  obtain ⟨C, hC, hCJ, htr, hstep, hmem⟩ := h.exists_curves_of_cycle h0
  obtain ⟨f, hf⟩ := exists_isFiniteSide hsurf hsc hC htr hstep
  refine ⟨C, f, hC, hCJ, hstep, hf,
    fun m k hk y => nameValue_flips (fun p q hpq => by rw [hf.patch p q hpq]) hk y,
    fun m => ((hf.finite).image Prod.fst).subset fun y hy => ?_, fun k y => ?_⟩
  · refine ⟨(y, flagHeight (N.names (cellName m)) y), ?_, rfl⟩
    by_contra hne
    exact hy (if_neg hne)
  rw [← sideCount_change]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hk : N.CrossesKind k (y, v)
  · refine (if_pos hk).trans ?_
    have hj := hf.jump y v hk.isTrace
    have hm := hmem k (y, v) hk
    revert hj hm
    generalize c k (y, v) = a
    by_cases hC' : (y, v) ∈ C <;> cases f (y, v) <;> cases f (y, v + 1) <;>
      revert a <;> simp [hC'] <;> decide
  · refine (if_neg hk).trans ?_
    by_contra hne
    exact hk (h.support k (y, v) (Ne.symm hne)).1

end NormalSurfaces.Haken.Naming
