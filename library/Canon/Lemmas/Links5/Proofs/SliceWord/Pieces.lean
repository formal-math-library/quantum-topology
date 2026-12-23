import Canon.Lemmas.Links5.Proofs.SliceWord.Reading

/-!
# Slices with a minimum, a maximum or a crossing

## Main definitions

* `Links5.SliceWord.Reads`: a slab of the figure of a layout reads as a word.

## Main statements

* `Links5.SliceWord.reads_of_minimum`, `Links5.SliceWord.reads_of_maximum`,
  `Links5.SliceWord.reads_of_crossing`: slabs with one of these pieces.
-/

noncomputable section

open CategoryTheory Set

namespace Links5.SliceWord

universe u v

open Canon Canon.Skein.RibbonLevel Published5 Autonomous.WordCat
open RibbonGraphB (unitSquare outward)
open RibbonSkein.OtherBridge (labelArrow)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S : Shape V (CouponColour V)} {L : Layout S}
  {κ : Fin S.numCoupons → unitSquare → ℝ × ℝ × ℝ} {ε : ℝ} {C : Chart V}
  {strand : Fin S.numSegments → Fin C.size}

variable (L κ ε C) in
/-- Between two heights the figure of the layout reads as a word between the labels of the strands
of the chart. -/
def Reads (s t : ℝ) : Prop :=
  ∃ l w l', IsRow C s l ∧ IsRow C t l' ∧
    IsSliceWord (figure L κ ε) s t (labels C l) w (labels C l')

variable (hs : L.HasSlopes) (hC : IsStrandChart L C strand) (hκ : IsThickening L κ ε)
  (hup : ∀ c, IsUprightSquare (κ c) (L.coupon c 1 - ε) (L.coupon c 1 + ε))
  {s e t x : ℝ} {N : Set (Fin C.size)} (hS : IsSlab C s e t) (hN : IsPiece C e x N)
  (hε : ∀ b, L.coupon b 1 ≠ e → ∀ y ∈ Icc s t, ε < |y - L.coupon b 1|)
  (hc : ∀ b, L.coupon b 1 ≠ e)
include hup hε hc

/-- Away from coupons there are no squares. -/
theorem no_square : (∅ : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow V)) =
    {w | ∃ b, w = (κ b, labelArrow (S.label b)) ∧ ∃ q, (κ b q).2.2 ∈ Icc s t} := by
  refine (eq_empty_of_forall_notMem ?_).symm
  rintro _ ⟨b, rfl, q, hq⟩
  have h := (hup b).2.2.1 q
  have := hε b (hc b) _ hq
  rw [lt_abs] at this
  rcases this with h' | h' <;> linarith [h.1, h.2]

include hs hC hκ hS hN

/-- A slab where two strands begin at one point has a minimum. -/
theorem reads_of_minimum {i j : Fin C.size} (hN' : N = {i, j}) (hi : C.lo i = e) (hj : C.lo j = e)
    (hp : C.place i e = C.place j e)
    (hl : C.strandEnd j = ((C.strandEnd i).1, !(C.strandEnd i).2)) : Reads L κ ε C s t := by
  have hij : i ≠ j := by
    rintro rfl
    have := congrArg Prod.snd hl
    simp at this
  have hst := hS.lt.trans hS.gt
  have hreach : ∀ k ∈ N, ∀ y ∈ Icc e t, y ∈ Icc (C.lo k) (C.hi k) := fun k hk y hy => by
    have hk' : C.lo k = e := by
      rw [hN'] at hk
      rcases hk with rfl | rfl
      exacts [hi, hj]
    refine ⟨hk'.trans_le hy.1, ?_⟩
    by_contra! h
    have := hS.hi k ⟨hS.lt.le.trans (hk'.symm.trans_le (hC.lo_lt_hi k).le), h.trans_le hy.2⟩
    exact (hC.lo_lt_hi k).ne (hk'.trans this.symm)
  wlog hlt : C.place i t 0 < C.place j t 0 generalizing i j
  · refine this (hN'.trans (pair_comm i j)) hj hi hp.symm (by rw [hl]; simp) hij.symm
      (lt_of_le_of_ne (not_lt.1 hlt) fun h => hij ?_)
    have ht := right_mem_Icc.2 hS.gt.le
    exact (hS.apart t (right_mem_Icc.2 hst.le) hS.gt.ne' _ _ (hreach j (by simp [hN']) t ht)
      (hreach i (by simp [hN']) t ht) h).symm
  have hord : ∀ y ∈ Ioc e t, C.place i y 0 < C.place j y 0 := fun y hy =>
    hS.place_lt_of_side hC.isGraphs (right_mem_Icc.2 hst.le) ⟨hS.lt.le.trans hy.1.le, hy.2⟩
      (fun h => by
        rw [uIcc_of_ge hy.2] at h
        exact h.1.not_gt hy.1)
      (hreach i (by simp [hN']) t (right_mem_Icc.2 hS.gt.le))
      (hreach j (by simp [hN']) t (right_mem_Icc.2 hS.gt.le))
      (hreach i (by simp [hN']) y (Ioc_subset_Icc_self hy))
      (hreach j (by simp [hN']) y (Ioc_subset_Icc_self hy)) hlt
  have hsh : ∀ k, ∀ y ∈ Icc s t, IsShown L C ε k y := fun k y hy b _ => (hε b (hc b) y hy).le
  refine isSliceWord_of_isPiece (c := e) (d := e) (P := [part C e t i, part C e t j]) (K := ∅)
    (g := .cup ⟨C.strandEnd i⟩) (D := []) (U := [i, j]) hs hC hκ.far hS hN
    (fun b hb y hy => (hε b hb y hy).le) ⟨rfl, rfl, (part C e t i).place,
      (part C e t j).place, ?_, ?_, hord⟩ hS.lt hS.gt ?_ ?_
    (no_square hup hε hc) (by simp) ?_ List.Pairwise.nil rfl ?_ ?_ ?_
  · refine congrArg₂ List.cons rfl (congrArg₂ List.cons ?_ rfl)
    simp only [part, hl]
    rfl
  · exact congrArg (fun p : Point => (p 2, p 0)) hp
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨e, t, i, by simp [hN'], rfl, hi.le, (hreach i (by simp [hN']) t
        (right_mem_Icc.2 hS.gt.le)).2, hS.lt.le, le_rfl, fun y hy => hsh i y ⟨hS.lt.le.trans hy.1,
          hy.2⟩⟩
    · exact ⟨e, t, j, by simp [hN'], rfl, hj.le, (hreach j (by simp [hN']) t
        (right_mem_Icc.2 hS.gt.le)).2, hS.lt.le, le_rfl, fun y hy => hsh j y ⟨hS.lt.le.trans hy.1,
          hy.2⟩⟩
  · intro k hk y hy hky _
    rw [hN'] at hk
    rcases hk with rfl | rfl
    exacts [⟨e, t, by simp, hi.symm.trans_le hky.1, hy.2⟩,
      ⟨e, t, by simp, hj.symm.trans_le hky.1, hy.2⟩]
  · intro k
    simp only [List.not_mem_nil, false_iff, not_and, not_lt]
    intro hk
    rw [hN'] at hk
    rcases hk with rfl | rfl
    exacts [hi.ge, hj.ge]
  · intro k
    have h : k ∈ N → e < C.hi k := fun hk =>
      hS.gt.trans_le (hreach k hk t (right_mem_Icc.2 hS.gt.le)).2
    rw [and_iff_left_of_imp h, hN']
    simp
  · exact List.pairwise_pair.2 hlt
  · simp only [labels, List.map_cons, List.map_nil, hl]
    rfl

/-- A slab where two strands end at one point has a maximum. -/
theorem reads_of_maximum {i j : Fin C.size} (hN' : N = {i, j}) (hi : C.hi i = e) (hj : C.hi j = e)
    (hp : C.place i e = C.place j e)
    (hl : C.strandEnd j = ((C.strandEnd i).1, !(C.strandEnd i).2)) : Reads L κ ε C s t := by
  have hij : i ≠ j := by
    rintro rfl
    have := congrArg Prod.snd hl
    simp at this
  have hst := hS.lt.trans hS.gt
  have hreach : ∀ k ∈ N, ∀ y ∈ Icc s e, y ∈ Icc (C.lo k) (C.hi k) := fun k hk y hy => by
    have hk' : C.hi k = e := by
      rw [hN'] at hk
      rcases hk with rfl | rfl
      exacts [hi, hj]
    refine ⟨?_, hy.2.trans hk'.ge⟩
    by_contra! h
    have := hS.lo k ⟨hy.1.trans_lt h, ((hC.lo_lt_hi k).le.trans_eq hk').trans hS.gt.le⟩
    exact (hC.lo_lt_hi k).ne (this.trans hk'.symm)
  wlog hlt : C.place i s 0 < C.place j s 0 generalizing i j
  · refine this (hN'.trans (pair_comm i j)) hj hi hp.symm (by rw [hl]; simp) hij.symm
      (lt_of_le_of_ne (not_lt.1 hlt) fun h => hij ?_)
    have ht := left_mem_Icc.2 hS.lt.le
    exact (hS.apart s (left_mem_Icc.2 hst.le) hS.lt.ne _ _ (hreach j (by simp [hN']) s ht)
      (hreach i (by simp [hN']) s ht) h).symm
  have hord : ∀ y ∈ Ico s e, C.place i y 0 < C.place j y 0 := fun y hy =>
    hS.place_lt_of_side hC.isGraphs (left_mem_Icc.2 hst.le) ⟨hy.1, hy.2.le.trans hS.gt.le⟩
      (fun h => by
        rw [uIcc_of_le hy.1] at h
        exact h.2.not_gt hy.2)
      (hreach i (by simp [hN']) s (left_mem_Icc.2 hS.lt.le))
      (hreach j (by simp [hN']) s (left_mem_Icc.2 hS.lt.le))
      (hreach i (by simp [hN']) y (Ico_subset_Icc_self hy))
      (hreach j (by simp [hN']) y (Ico_subset_Icc_self hy)) hlt
  have hsh : ∀ k, ∀ y ∈ Icc s t, IsShown L C ε k y := fun k y hy b _ => (hε b (hc b) y hy).le
  have hl' : (⟨C.strandEnd i⟩ : (ribbonSig V).Label) = (ribbonSig V).dual ⟨C.strandEnd j⟩ := by
    rw [hl]
    exact congrArg ULift.up (Prod.ext rfl (Bool.not_not _).symm)
  refine isSliceWord_of_isPiece (c := e) (d := e) (P := [part C s e i, part C s e j]) (K := ∅)
    (g := .cap ⟨C.strandEnd j⟩) (D := [i, j]) (U := []) hs hC hκ.far hS hN
    (fun b hb y hy => (hε b hb y hy).le) ⟨rfl, rfl, (part C s e i).place,
      (part C s e j).place, ?_, ?_, hord⟩ hS.lt hS.gt ?_ ?_
    (no_square hup hε hc) (by simp) ?_ ?_ ?_ ?_ List.Pairwise.nil rfl
  · rw [← hl']
    rfl
  · exact congrArg (fun p : Point => (p 2, p 0)) hp
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨s, e, i, by simp [hN'], rfl, (hreach i (by simp [hN']) s (left_mem_Icc.2 hS.lt.le)).1,
        hi.ge, le_rfl, hS.gt.le, fun y hy => hsh i y ⟨hy.1, hy.2.trans hS.gt.le⟩⟩
    · exact ⟨s, e, j, by simp [hN'], rfl, (hreach j (by simp [hN']) s (left_mem_Icc.2 hS.lt.le)).1,
        hj.ge, le_rfl, hS.gt.le, fun y hy => hsh j y ⟨hy.1, hy.2.trans hS.gt.le⟩⟩
  · intro k hk y hy hky _
    rw [hN'] at hk
    rcases hk with rfl | rfl
    exacts [⟨s, e, by simp, hy.1, hky.2.trans_eq hi⟩, ⟨s, e, by simp, hy.1, hky.2.trans_eq hj⟩]
  · intro k
    have h : k ∈ N → C.lo k < e := fun hk =>
      (hreach k hk s (left_mem_Icc.2 hS.lt.le)).1.trans_lt hS.lt
    rw [and_iff_left_of_imp h, hN']
    simp
  · exact List.pairwise_pair.2 hlt
  · simp only [labels, List.map_cons, List.map_nil, hl']
    rfl
  · intro k
    simp only [List.not_mem_nil, false_iff, not_and, not_lt]
    intro hk
    rw [hN'] at hk
    rcases hk with rfl | rfl
    exacts [hi.le, hj.le]

/-- A slab where two strands change sides has a crossing. -/
theorem reads_of_crossing {i j : Fin C.size} (hN' : N = {i, j}) (hi : C.lo i ≤ s ∧ t ≤ C.hi i)
    (hj : C.lo j ≤ s ∧ t ≤ C.hi j) (hz : C.place i e 2 ≠ C.place j e 2)
    (hlow : C.place i s 0 < C.place j s 0) (hupp : C.place j t 0 < C.place i t 0) :
    Reads L κ ε C s t := by
  classical
  have hst := hS.lt.trans hS.gt
  have hreach : ∀ k ∈ N, (C.lo k ≤ s ∧ t ≤ C.hi k) ∧ ∀ y ∈ Icc s t, y ∈ Icc (C.lo k) (C.hi k) :=
    fun k hk => by
      have : C.lo k ≤ s ∧ t ≤ C.hi k := by
        rw [hN'] at hk
        rcases hk with rfl | rfl
        exacts [hi, hj]
      exact ⟨this, fun y hy => ⟨this.1.trans hy.1, hy.2.trans this.2⟩⟩
  have hi' := (hreach i (by simp [hN'])).2
  have hj' := (hreach j (by simp [hN'])).2
  have hsh : ∀ k, ∀ y ∈ Icc s t, IsShown L C ε k y := fun k y hy b _ => (hε b (hc b) y hy).le
  refine isSliceWord_of_isPiece (c := e) (d := e) (P := [part C s t i, part C s t j]) (K := ∅)
    (g := .box (.crossing (decide (C.place j e 2 < C.place i e 2)) ⟨C.strandEnd i⟩ ⟨C.strandEnd j⟩))
    (D := [i, j]) (U := [j, i]) hs hC hκ.far hS hN (fun b hb y hy => (hε b hb y hy).le)
    ⟨rfl, rfl, (part C s t i).place, (part C s t j).place, rfl, fun y hy => ?_, fun y hy => ?_, ?_⟩
    hS.lt hS.gt ?_ ?_ (no_square hup hε hc) (by simp) ?_ (List.pairwise_pair.2 hlow) rfl ?_
    (List.pairwise_pair.2 hupp) rfl
  · have hy' : y ∈ Icc s t := ⟨hy.1, hy.2.le.trans hS.gt.le⟩
    exact hS.place_lt_of_side hC.isGraphs (left_mem_Icc.2 hst.le) hy' (fun h => by
        rw [uIcc_of_le hy.1] at h
        exact h.2.not_gt hy.2) (hi' s (left_mem_Icc.2 hst.le)) (hj' s (left_mem_Icc.2 hst.le))
      (hi' y hy') (hj' y hy') hlow
  · have hy' : y ∈ Icc s t := ⟨hS.lt.le.trans hy.1.le, hy.2⟩
    exact hS.place_lt_of_side hC.isGraphs (right_mem_Icc.2 hst.le) hy' (fun h => by
        rw [uIcc_of_ge hy.2] at h
        exact h.1.not_gt hy.1) (hj' t (right_mem_Icc.2 hst.le)) (hi' t (right_mem_Icc.2 hst.le))
      (hj' y hy') (hi' y hy') hupp
  · by_cases h : C.place j e 2 < C.place i e 2
    · rw [decide_eq_true h]
      exact h
    · rw [decide_eq_false h]
      exact lt_of_le_of_ne (not_lt.1 h) hz
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    exacts [⟨s, t, i, by simp [hN'], rfl, hi.1, hi.2, le_rfl, le_rfl, hsh i⟩,
      ⟨s, t, j, by simp [hN'], rfl, hj.1, hj.2, le_rfl, le_rfl, hsh j⟩]
  · intro k hk y hy _ _
    rw [hN'] at hk
    rcases hk with rfl | rfl <;> exact ⟨s, t, by simp, hy⟩
  · intro k
    rw [and_iff_left_of_imp fun hk => (hreach k hk).1.1.trans_lt hS.lt, hN']
    simp
  · intro k
    rw [and_iff_left_of_imp fun hk => hS.gt.trans_le (hreach k hk).1.2, hN']
    simp [or_comm]

end Links5.SliceWord
