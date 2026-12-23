/-
Exchanging the curves of a component with two colours.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Copies
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Types

/-!
# Exchanges

The curves of a part of a surface fall into two colours that change at its folds.  Giving up
the curves of one colour and doubling those of the other makes signed copies again, and so does
the exchange of the colours.  Where the two colours have opposite signs at the folds the signed
numbers lose those of both colours, where they have one sign one colour takes the place of the
other.  The two sets of copies add up to two copies of every point.

## Main definitions

* `PatternedComplex.Pattern.IsExchange`: copies with folds.
* `PatternedComplex.Pattern.exchangeSign`: their signs.
* `PatternedComplex.Pattern.excess`: the shift of a point.

## Main results

* `PatternedComplex.Pattern.IsExchange.solvesMatching`, `IsExchange.isCoorientation`,
  `IsExchange.signedCount_blow`, `IsExchange.symm`.
* `PatternedComplex.Pattern.excess_flipPoint`, `Pattern.IsExchange.excess_gluePoint`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- A point of a dart is given by its position. -/
private theorem exists_eq_mk {count : Fin C.size → ℕ} {d : Fin C.size} {q : Point count}
    (h : q.1 = d) : ∃ j, q = ⟨d, j⟩ := by
  obtain rfl := h
  exact ⟨q.2, rfl⟩

/-- The copies of a point begin where those of the point below it end. -/
theorem Carrier.copyStart_eq_add {R : C.Carrier} (w : Point R.count → ℕ) {p q : Point R.count}
    (h₁ : p.1 = q.1) (h₂ : q.2.1 = p.2.1 + 1) : R.copyStart w q = R.copyStart w p + w p := by
  obtain ⟨d, i⟩ := p
  obtain ⟨e, j⟩ := q
  subst h₁
  unfold Carrier.copyStart
  rw [show (Finset.univ.filter fun k => k < j) =
    insert i (Finset.univ.filter fun k => k < i) from ?_, Finset.sum_insert (by simp), add_comm]
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
    Fin.ext_iff] at h₂ ⊢
  omega

namespace Pattern

variable (P : C.Pattern)

/-- The copies at a point beyond one for each earlier point of its dart. -/
def excess (μ : Point P.count → ℕ) (p : Point P.count) : ℤ :=
  ∑ j with j < p.2, ((μ ⟨p.1, j⟩ : ℤ) - 1)

/-- The shift of a point is the copies below it less the points below it. -/
theorem excess_eq (hA : IsArcSystem P.arc) (μ : Point P.count → ℕ) (p : Point P.count) :
    P.excess μ p = ((P.selfCarrier hA).copyStart μ p : ℤ) - p.2.1 := by
  rw [excess, Finset.sum_sub_distrib]
  refine congrArg₂ _ (Nat.cast_sum _ _).symm ?_
  simp [Finset.filter_gt_eq_Iio]

/-- The sign of a copy: without `ε` that of its point; with `ε = some e` a doubled point has the
signs `e` and `!e` in this order. -/
def exchangeSign (s : Point P.count → Bool) (μ : Point P.count → ℕ) (ε : Option Bool)
    (x : Σ p : Point P.count, Fin (μ p)) : Bool :=
  ε.elim (s x.1) fun e => if μ x.1 = 2 then (if x.2.1 = 0 then e else !e) else s x.1

/-- Copies of the points, none to two and one number along each curve.  In glued regions the
points fold in pairs of neighbours, each with two copies in all: with one sign for both, or, if
`ε = some e`, with the signs `e` and `!e`.  The gluing keeps the numbers of the other points. -/
structure IsExchange (s : Point P.count → Bool) (μ : Point P.count → ℕ)
    (mate : Point P.count → Point P.count) (ε : Option Bool) : Prop where
  /-- At most two copies. -/
  le_two : ∀ p, μ p ≤ 2
  /-- The ends of an arc have one number. -/
  arc : ∀ p, μ (P.arc p) = μ p
  /-- The sides of a point have one number. -/
  flip : ∀ p, μ (P.flipPoint p) = μ p
  /-- Folding is mutual. -/
  mate_mate : ∀ p, C.kind p.1 = .glued → mate (mate p) = p
  /-- Folded points are on one dart. -/
  fst_mate : ∀ p, C.kind p.1 = .glued → (mate p).1 = p.1
  /-- Folded points are neighbours. -/
  adjacent : ∀ p, C.kind p.1 = .glued → mate p ≠ p →
    (mate p).2.1 = p.2.1 + 1 ∨ p.2.1 = (mate p).2.1 + 1
  /-- Two folded points have the signs of the fold. -/
  sign_lower : ∀ p, C.kind p.1 = .glued → (mate p).2.1 = p.2.1 + 1 →
    ε.elim (s (mate p) = s p) fun e => s p = e ∧ s (mate p) = !e
  /-- The arcs at folded points are parallel. -/
  arc_mate : ∀ p, C.kind p.1 = .glued → (P.arc (mate p)).1 = (P.arc p).1
  /-- The gluing keeps the folds. -/
  mate_glue : ∀ p, C.kind p.1 = .glued → mate (P.gluePoint p) = P.gluePoint (mate p)
  /-- Elsewhere the gluing keeps the numbers. -/
  apply_glue : ∀ p, C.kind p.1 = .glued → mate p = p → μ (P.gluePoint p) = μ p
  /-- Two folded points have two copies. -/
  apply_add : ∀ p, C.kind p.1 = .glued → mate p ≠ p → μ p + μ (mate p) = 2

namespace IsExchange

variable {P} {s : Point P.count → Bool} {μ : Point P.count → ℕ}
  {mate : Point P.count → Point P.count} {ε : Option Bool} (h : P.IsExchange s μ mate ε)
include h

/-- **The colours exchanged.** -/
theorem symm : P.IsExchange s (fun p => 2 - μ p) mate ε where
  le_two _ := Nat.sub_le _ _
  arc p := by rw [h.arc]
  flip p := by rw [h.flip]
  mate_mate := h.mate_mate
  fst_mate := h.fst_mate
  adjacent := h.adjacent
  sign_lower := h.sign_lower
  arc_mate := h.arc_mate
  mate_glue := h.mate_glue
  apply_glue p hp hm := by rw [h.apply_glue p hp hm]
  apply_add p hp hm := by
    have := h.apply_add p hp hm
    omega

/-- Each point and its image across the gluing have one number between them and their folds. -/
theorem add_mate_gluePoint (p : Point P.count) (hp : C.kind p.1 = .glued) :
    μ (P.gluePoint p) + μ (P.gluePoint (mate p)) = μ p + μ (mate p) := by
  by_cases hm : mate p = p
  · rw [hm, h.apply_glue p hp hm]
  · have hp' : C.kind (P.gluePoint p).1 = .glued := by rw [fst_gluePoint, C.kind_glue, hp]
    have hm' : mate (P.gluePoint p) ≠ P.gluePoint p := fun e =>
      hm (P.gluePoint.injective ((h.mate_glue p hp).symm.trans e))
    rw [← h.mate_glue p hp, h.apply_add _ hp' hm', h.apply_add p hp hm]

/-- A set of glued points closed under folding has as many copies as its image. -/
theorem sum_gluePoint {S : Finset (Point P.count)} (hS : ∀ p ∈ S, C.kind p.1 = .glued)
    (hmate : ∀ p ∈ S, mate p ∈ S) : ∑ p ∈ S, μ (P.gluePoint p) = ∑ p ∈ S, μ p := by
  have key : ∀ f : Point P.count → ℕ, ∑ p ∈ S, f (mate p) = ∑ p ∈ S, f p := fun f =>
    Finset.sum_bij' (fun p _ => mate p) (fun p _ => mate p) hmate hmate
      (fun p hp => h.mate_mate p (hS p hp)) (fun p hp => h.mate_mate p (hS p hp)) fun _ _ => rfl
  have e := Finset.sum_congr rfl fun p hp => h.add_mate_gluePoint p (hS p hp)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, key μ,
    key fun p => μ (P.gluePoint p)] at e
  omega

variable (hA : IsArcSystem P.arc)

/-- **An exchange solves the matching.** -/
theorem solvesMatching : (P.selfCarrier hA).SolvesMatching μ where
  arc := h.arc
  flip := h.flip
  matching d hd e := by
    classical
    let S : Fin C.size → Fin C.size → Finset (Point P.count) := fun d e =>
      {p | p.1 = d ∧ (P.arc p).1 = e}
    have hsum : ∀ d e, (P.selfCarrier hA).pairWeight μ d e = ∑ p ∈ S d e, μ p := fun d e => by
      have hset : S d e = (Finset.univ.filter fun i : Fin (P.count d) =>
          (P.arc ⟨d, i⟩).1 = e).map (Function.Embedding.sigmaMk d) := by
        ext ⟨d', i⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl, he⟩
          exact ⟨i, he, rfl⟩
        · rintro ⟨j, hj, hij⟩
          obtain ⟨rfl, hji⟩ := Sigma.ext_iff.1 hij
          obtain rfl := eq_of_heq hji
          exact ⟨rfl, hj⟩
      rw [hset, Finset.sum_map]
      rfl
    have hS : ∀ p ∈ S d e, C.kind p.1 = .glued := fun p hp => by
      rw [(Finset.mem_filter.1 hp).2.1, hd]
    rw [hsum, hsum, ← h.sum_gluePoint hS fun p hp => ?_]
    · refine Finset.sum_bij' (fun p _ => P.gluePoint p) (fun p _ => P.gluePoint p) (fun p hp => ?_)
        (fun p hp => ?_) (fun p _ => P.gluePoint_gluePoint p) (fun p _ => P.gluePoint_gluePoint p)
        fun _ _ => rfl <;>
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢ <;>
      rw [P.arc_gluePoint, fst_gluePoint, fst_gluePoint, hp.1, hp.2] <;>
      simp [C.glue_glue]
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(h.fst_mate p (hp.1 ▸ hd)).trans hp.1, (h.arc_mate p (hp.1 ▸ hd)).trans hp.2⟩

/-- The copies below a point and below the image of the upper end of its fold make up the dart. -/
theorem copyStart_gluePoint {p : Point P.count} (hp : C.kind p.1 = .glued)
    (hlow : p.2.1 ≤ (mate p).2.1) :
    (P.selfCarrier hA).copyStart μ (P.gluePoint (mate p)) + (P.selfCarrier hA).copyStart μ p +
        (if mate p = p then μ p else μ p + μ (mate p)) =
      (P.selfCarrier hA).blownCount μ p.1 := by
  classical
  obtain ⟨d, i⟩ := p
  obtain ⟨j, hj⟩ := exists_eq_mk (h.fst_mate ⟨d, i⟩ ‹_›)
  rw [hj] at hlow ⊢
  replace hlow : i.1 ≤ j.1 := hlow
  -- the points up to the upper end are closed under folding
  let S : Finset (Point P.count) :=
    (Finset.univ.filter fun k : Fin (P.count d) => j < k).map (Function.Embedding.sigmaMk d)
  have hclosed : ∀ q ∈ S, mate q ∈ S := by
    intro q hq
    simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    obtain ⟨k, hk, rfl⟩ := hq
    obtain ⟨l, hl⟩ := exists_eq_mk (h.fst_mate ⟨d, k⟩ hp)
    refine ⟨l, ?_, hl.symm⟩
    by_cases hm : mate ⟨d, k⟩ = ⟨d, k⟩
    · obtain rfl : k = l := eq_of_heq (Sigma.mk.inj (hm.symm.trans hl)).2
      exact hk
    have hadj := h.adjacent ⟨d, k⟩ hp hm
    rw [hl] at hadj
    replace hadj : l.1 = k.1 + 1 ∨ k.1 = l.1 + 1 := hadj
    by_contra hjl
    have hkl : l = j := Fin.ext (by
      have : j.1 < k.1 := hk
      have : ¬ j.1 < l.1 := hjl
      omega)
    have hback := h.mate_mate ⟨d, k⟩ hp
    rw [hl, hkl, ← hj, h.mate_mate ⟨d, i⟩ hp] at hback
    have : i = k := eq_of_heq (Sigma.mk.inj hback).2
    subst this
    exact absurd hlow (by have : j.1 < i.1 := hk; omega)
  have hflip : (P.selfCarrier hA).copyStart μ (P.gluePoint ⟨d, j⟩) = ∑ k with j < k, μ ⟨d, k⟩ := by
    have hv : (P.gluePoint ⟨d, j⟩).2.1 = P.count d - 1 - j.1 := P.val_gluePoint hp
    have hc : P.count (P.gluePoint ⟨d, j⟩).1 = P.count d := by rw [fst_gluePoint, P.count_glue]
    have e := h.sum_gluePoint (S := S) (fun q hq => by
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨k, -, rfl⟩ := hq
      exact hp) hclosed
    rw [Finset.sum_map, Finset.sum_map] at e
    refine Eq.trans ?_ e
    refine Finset.sum_equiv ((finCongr hc).trans Fin.revPerm) (fun k => ?_) fun k _ => ?_
    · have := j.2
      have hk : k.1 < P.count d := lt_of_lt_of_eq k.2 hc
      have hval : (((finCongr hc).trans Fin.revPerm) k).1 = P.count d - (k.1 + 1) := rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hv]
      omega
    · refine congrArg μ (Point.ext_val ?_ ?_)
      · exact (P.fst_gluePoint ⟨d, j⟩).trans
          (P.fst_gluePoint ⟨d, ((finCongr hc).trans Fin.revPerm) k⟩).symm
      · have hk : k.1 < P.count d := lt_of_lt_of_eq k.2 hc
        refine Eq.trans ?_ (P.val_gluePoint (p := ⟨d, ((finCongr hc).trans Fin.revPerm) k⟩) hp).symm
        show k.1 = P.count d - 1 - (P.count d - (k.1 + 1))
        omega
  rw [hflip]
  have hif : (if (⟨d, j⟩ : Point P.count) = ⟨d, i⟩ then μ ⟨d, i⟩ else μ ⟨d, i⟩ + μ ⟨d, j⟩) =
      ∑ k with i ≤ k ∧ k ≤ j, μ ⟨d, k⟩ := by
    by_cases hji : j = i
    · rw [hji, if_pos rfl,
        show (Finset.univ.filter fun k : Fin (P.count d) => i ≤ k ∧ k ≤ i) = {i} from ?_,
        Finset.sum_singleton]
      ext k
      simp [le_antisymm_iff, and_comm]
    · have hm : mate ⟨d, i⟩ ≠ ⟨d, i⟩ := fun e => hji (eq_of_heq (Sigma.mk.inj (hj.symm.trans e)).2)
      have hadj := h.adjacent ⟨d, i⟩ hp hm
      rw [hj] at hadj
      replace hadj : j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 := hadj
      have hne : i ≠ j := Ne.symm hji
      rw [if_neg fun e : (⟨d, j⟩ : Point P.count) = ⟨d, i⟩ => hji (eq_of_heq (Sigma.mk.inj e).2),
        show (Finset.univ.filter fun k : Fin (P.count d) => i ≤ k ∧ k ≤ j) = {i, j} from ?_,
        Finset.sum_pair hne]
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
  rw [hif]
  show _ + (∑ k with k < i, μ ⟨d, k⟩) + _ = ∑ k : Fin (P.count d), μ ⟨d, k⟩
  rw [add_comm (∑ k with j < k, _), add_right_comm,
    ← Finset.sum_union (Finset.disjoint_filter.2 fun k _ a b => not_le.2 a b.1),
    ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
      Fin.le_def, iff_true]
    omega
  · refine Finset.disjoint_union_left.2 ⟨?_, ?_⟩ <;>
    · refine Finset.disjoint_filter.2 fun k _ a b => ?_
      simp only [Fin.lt_def, Fin.le_def] at a b
      omega

set_option backward.isDefEq.respectTransparency false in
/-- A copy in the segment of a fold or a single point, by its place there. -/
theorem exchangeSign_eq {p : Point P.count} (hp : C.kind p.1 = .glued)
    (hlow : p.2.1 ≤ (mate p).2.1) (x : Σ q : Point P.count, Fin (μ q)) (hx : x.1.1 = p.1)
    (hlo : (P.selfCarrier hA).copyStart μ p ≤ ((P.selfCarrier hA).copyPoint μ x).2.1)
    (hhi : ((P.selfCarrier hA).copyPoint μ x).2.1 < (P.selfCarrier hA).copyStart μ p +
      (if mate p = p then μ p else μ p + μ (mate p))) :
    P.exchangeSign s μ ε x = ε.elim (s p) fun e =>
      if mate p = p ∧ μ p ≠ 2 then s p
      else if ((P.selfCarrier hA).copyPoint μ x).2.1 = (P.selfCarrier hA).copyStart μ p then e
      else !e := by
  obtain ⟨q, c⟩ := x
  have hc := c.2
  have hv : ((P.selfCarrier hA).copyPoint μ ⟨q, c⟩).2.1 =
      (P.selfCarrier hA).copyStart μ q + c.1 := (P.selfCarrier hA).copyPoint_val μ q c
  rw [hv] at hlo hhi ⊢
  dsimp only at hx hlo hhi hc ⊢
  have hq : q = p ∨ q = mate p ∧ mate p ≠ p := by
    rcases lt_trichotomy q.2.1 p.2.1 with e | e | e
    · have := Carrier.copyStart_add_le (R := P.selfCarrier hA) (w := μ) (p := q) (q := p) hx e
      omega
    · exact Or.inl (Point.ext_val hx e)
    · by_cases hm : mate p = p
      · rw [if_pos hm] at hhi
        have := Carrier.copyStart_add_le (R := P.selfCarrier hA) (w := μ) (p := p) (q := q)
          hx.symm e
        omega
      · rw [if_neg hm] at hhi
        have hadj := h.adjacent p hp hm
        have hf := h.fst_mate p hp
        rcases lt_trichotomy q.2.1 (mate p).2.1 with e' | e' | e'
        · omega
        · exact Or.inr ⟨Point.ext_val (hx.trans hf.symm) e', hm⟩
        · have h1 := Carrier.copyStart_add_le (R := P.selfCarrier hA) (w := μ) (p := mate p)
            (q := q)
            (hf.trans hx.symm) e'
          have h2 := Carrier.copyStart_add_le (R := P.selfCarrier hA) (w := μ) (p := p)
            (q := mate p)
            hf.symm (by omega)
          omega
  rcases hq with rfl | ⟨rfl, hm⟩
  · rcases ε with _ | e
    · rfl
    by_cases hm : mate q = q
    · by_cases h2 : μ q = 2
      · simp [exchangeSign, hm, h2]
      · simp [exchangeSign, hm, h2]
    · obtain ⟨hs₁, -⟩ := h.sign_lower q hp (by have := h.adjacent q hp hm; omega)
      simp only [exchangeSign, Option.elim_some]
      by_cases h2 : μ q = 2
      · simp [hm, h2]
      · have := h.le_two q
        simp [hm, h2, hs₁, show c.1 = 0 by omega]
  · have hadj := h.adjacent p hp hm
    have hs := h.sign_lower p hp (by omega)
    rcases ε with _ | e
    · exact hs
    have hsum := h.apply_add p hp hm
    have hstep : (P.selfCarrier hA).copyStart μ (mate p) =
        (P.selfCarrier hA).copyStart μ p + μ p :=
      Carrier.copyStart_eq_add (R := P.selfCarrier hA) μ (p := p) (q := mate p)
        (h.fst_mate p hp).symm (by omega)
    obtain ⟨-, hs₂⟩ := hs
    simp only [exchangeSign, Option.elim_some]
    rw [hstep]
    by_cases h2 : μ (mate p) = 2
    · simp [h2, hm, show μ p = 0 by omega]
    · simp [h2, hm, hs₂]
      omega

set_option backward.isDefEq.respectTransparency false in
/-- **An exchange is two-sided.** -/
theorem isCoorientation (hs : P.IsCoorientation s) :
    (Carrier.blow (h.solvesMatching hA)).IsCoorientation
      (P.exchangeSign s μ ε ∘ ((P.selfCarrier hA).copyPoint μ).symm) := by
  have two : ∀ (p q : Point P.count) (hpq : μ q = μ p) (c : Fin (μ p)), s q = !s p →
      P.exchangeSign s μ ε ⟨q, Fin.cast hpq.symm c.rev⟩ = !P.exchangeSign s μ ε ⟨p, c⟩ := by
    intro p q hpq c hs'
    have := c.2
    rcases ε with _ | e <;> simp only [exchangeSign, Option.elim_none, Option.elim_some, hpq,
      Fin.val_cast, Fin.val_rev, hs']
    split_ifs <;> simp <;> omega
  refine Carrier.isCoorientation_blow _ (fun ⟨p, c⟩ => two p (P.arc p) (h.arc p) c (hs.arc p))
    (fun p c => two p (P.flipPoint p) (h.flip p) c (hs.flip p)) fun x y hx hy hpos => ?_
  -- the segment of the copy
  obtain ⟨p, hpx, hlow, hlo, hhi⟩ : ∃ p, x.1.1 = p.1 ∧ p.2.1 ≤ (mate p).2.1 ∧
      (P.selfCarrier hA).copyStart μ p ≤ ((P.selfCarrier hA).copyPoint μ x).2.1 ∧
      ((P.selfCarrier hA).copyPoint μ x).2.1 < (P.selfCarrier hA).copyStart μ p +
        (if mate p = p then μ p else μ p + μ (mate p)) := by
    have hc := x.2.2
    have hv : ((P.selfCarrier hA).copyPoint μ x).2.1 =
        (P.selfCarrier hA).copyStart μ x.1 + x.2.1 := (P.selfCarrier hA).copyPoint_val μ x.1 x.2
    rw [hv]
    by_cases hl : x.1.2.1 ≤ (mate x.1).2.1
    · refine ⟨x.1, rfl, hl, by omega, ?_⟩
      split_ifs <;> omega
    · have hf := h.fst_mate x.1 hx
      have hm : mate x.1 ≠ x.1 := fun e => hl (e.symm ▸ le_rfl)
      have hk : C.kind (mate x.1).1 = .glued := by rw [hf]; exact hx
      have hb := h.mate_mate x.1 hx
      refine ⟨mate x.1, hf.symm, by rw [hb]; omega, ?_, ?_⟩
      · have := Carrier.copyStart_add_le (R := P.selfCarrier hA) (w := μ) (p := mate x.1)
          (q := x.1) hf (by omega)
        omega
      · have hadj := h.adjacent x.1 hx hm
        have := Carrier.copyStart_eq_add (R := P.selfCarrier hA) μ (p := mate x.1) (q := x.1) hf
          (by omega)
        rw [hb, if_neg (Ne.symm hm)]
        omega
  have hp : C.kind p.1 = .glued := hpx ▸ hx
  have hk : C.kind (mate p).1 = .glued := by rw [h.fst_mate p hp]; exact hp
  set p' := P.gluePoint (mate p) with hp'
  have hp'1 : p'.1 = C.glue p.1 := by rw [hp', fst_gluePoint, h.fst_mate p hp]
  have hp'k : C.kind p'.1 = .glued := by rw [hp'1, C.kind_glue, hp]
  have hmate' : mate p' = P.gluePoint p := by rw [hp', h.mate_glue _ hk, h.mate_mate p hp]
  have hfix : mate p' = p' ↔ mate p = p := by
    rw [hmate']
    exact ⟨fun e => (P.gluePoint.injective e).symm, fun e => by rw [hp', e]⟩
  have hlow' : p'.2.1 ≤ (mate p').2.1 := by
    rw [hmate', hp', P.val_gluePoint hk, P.val_gluePoint hp]
    have : P.count (mate p).1 = P.count p.1 := congrArg P.count (h.fst_mate p hp)
    omega
  have hseg : (if mate p' = p' then μ p' else μ p' + μ (mate p')) =
      if mate p = p then μ p else μ p + μ (mate p) := by
    by_cases hm : mate p = p
    · rw [if_pos (hfix.2 hm), if_pos hm, hp', hm, h.apply_glue p hp hm]
    · rw [if_neg (mt hfix.1 hm), if_neg hm, h.apply_add p' hp'k (mt hfix.1 hm),
        h.apply_add p hp hm]
  have hstart := h.copyStart_gluePoint hA hp hlow
  have hx₁ : (P.selfCarrier hA).blownCount μ x.1.1 = (P.selfCarrier hA).blownCount μ p.1 := by
    rw [hpx]
  rw [← hp'] at hstart
  rw [h.exchangeSign_eq hA hp hlow x hpx hlo hhi, h.exchangeSign_eq hA hp'k hlow' y
    (by rw [hy, hp'1, hpx]) (by omega) (by omega)]
  rcases ε with _ | e₀
  · simp only [Option.elim_none]
    rw [hp', hs.glue _ hk]
    by_cases hm : mate p = p
    · rw [hm]
    · have := h.adjacent p hp hm
      rw [show s (mate p) = s p from h.sign_lower p hp (by omega)]
  simp only [Option.elim_some]
  by_cases hm : mate p = p
  · rw [if_pos hm] at hhi hstart
    have e : μ p' = μ p := by rw [hp', hm, h.apply_glue p hp hm]
    by_cases h2 : μ p = 2
    · simp only [hm, hfix.2 hm, e, h2, ne_eq, not_true_eq_false, and_false, if_false]
      split_ifs <;> simp <;> omega
    · simp only [hm, hfix.2 hm, e, h2, ne_eq, not_false_iff, and_self, if_true]
      rw [hp', hm, hs.glue p hp]
  · have := h.apply_add p hp hm
    rw [if_neg hm] at hhi hstart
    simp only [hm, mt hfix.1 hm, false_and, if_false]
    split_ifs <;> simp <;> omega

/-- **The signed numbers of an exchange**: with one sign on folded points they change by the signs
of the doubled points less those of the points left out, otherwise both sorts are left out. -/
theorem signedCount_blow (d : Fin C.size) :
    (Carrier.blow (h.solvesMatching hA)).signedCount
        (P.exchangeSign s μ ε ∘ ((P.selfCarrier hA).copyPoint μ).symm) d =
      P.signedCount s d + ∑ i : Fin (P.count d),
        ε.elim ((μ ⟨d, i⟩ : ℤ) - 1) (fun _ => -|(μ ⟨d, i⟩ : ℤ) - 1|) * sideSign (s ⟨d, i⟩) := by
  refine (Carrier.signedCount_blow _ _ d).trans ?_
  rw [signedCount, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ n, μ ⟨d, i⟩ = n → n ≤ 2 →
      ∑ c : Fin (μ ⟨d, i⟩), sideSign (P.exchangeSign s μ ε ⟨⟨d, i⟩, c⟩) =
        sideSign (s ⟨d, i⟩) +
          ε.elim ((μ ⟨d, i⟩ : ℤ) - 1) (fun _ => -|(μ ⟨d, i⟩ : ℤ) - 1|) * sideSign (s ⟨d, i⟩) := by
    intro n hn hle
    rw [← (finCongr hn.symm).sum_comp]
    simp only [exchangeSign, finCongr_apply, Fin.val_cast]
    rcases ε with _ | e <;> interval_cases n <;> simp [hn, Fin.sum_univ_two, sideSign_not]
    ring
  exact key _ rfl (h.le_two _)

/-- Across the gluing the shift changes its sign, up to the copies of the fold. -/
theorem excess_gluePoint {p : Point P.count} (hp : C.kind p.1 = .glued)
    (hlow : p.2.1 ≤ (mate p).2.1)
    (hcount : (P.selfCarrier hA).blownCount μ p.1 = P.count p.1) :
    P.excess μ (P.gluePoint (mate p)) + P.excess μ p +
      (if mate p = p then (μ p : ℤ) - 1 else (μ p : ℤ) + μ (mate p) - 2) = 0 := by
  have hk : C.kind (mate p).1 = .glued := by rw [h.fst_mate p hp]; exact hp
  have hv := P.val_gluePoint hk
  have hf : P.count (mate p).1 = P.count p.1 := by rw [h.fst_mate p hp]
  have := h.copyStart_gluePoint hA hp hlow
  have := (mate p).2.2
  rw [P.excess_eq hA, P.excess_eq hA, hv]
  by_cases hm : mate p = p
  · have hv' : (mate p).2.1 = p.2.1 := by rw [hm]
    simp only [if_pos hm] at *
    omega
  · have := h.adjacent p hp hm
    simp only [if_neg hm] at *
    omega

end IsExchange

/-- From the other end of the edge the shift changes its sign, up to the copies of the point. -/
theorem excess_flipPoint (hA : IsArcSystem P.arc) {μ : Point P.count → ℕ}
    (hμ : (P.selfCarrier hA).IsWeight μ) {p : Point P.count}
    (hcount : (P.selfCarrier hA).blownCount μ p.1 = P.count p.1) :
    P.excess μ (P.flipPoint p) + P.excess μ p + ((μ p : ℤ) - 1) = 0 := by
  have hcs : (P.selfCarrier hA).copyStart μ p + μ p +
      (P.selfCarrier hA).copyStart μ (P.flipPoint p) = (P.selfCarrier hA).blownCount μ p.1 :=
    Carrier.copyStart_add_copyStart_flipPoint hμ p
  have hv : (P.flipPoint p).2.1 = P.count p.1 - 1 - p.2.1 := P.val_flipPoint p
  have := p.2.2
  rw [P.excess_eq hA, P.excess_eq hA, hv]
  omega

/-- Copies making the surface again keep the numbers below any stretch of whole types. -/
theorem sum_eq_zero_of_whole_types {hA : IsArcSystem P.arc} {μ : Point P.count → ℕ}
    {hμ : (P.selfCarrier hA).SolvesMatching μ} (he : Carrier.blow hμ = P) {d : Fin C.size}
    (U : Finset (Fin (P.count d)))
    (hU : ∀ i j, P.curveType ⟨d, i⟩ = P.curveType ⟨d, j⟩ → i ∈ U → j ∈ U) :
    ∑ i ∈ U, ((μ ⟨d, i⟩ : ℤ) - 1) = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := U.image fun i => P.curveType ⟨d, i⟩)
    fun i hi => Finset.mem_image_of_mem _ hi]
  refine Finset.sum_eq_zero fun T hT => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hT
  refine Eq.trans (Finset.sum_congr ?_ fun _ _ => rfl) (sum_sameType he d (P.curveType ⟨d, i⟩))
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  exact fun e => hU i j e.symm hi

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
