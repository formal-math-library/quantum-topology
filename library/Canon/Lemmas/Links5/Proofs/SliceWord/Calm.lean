import Canon.Lemmas.Links5.Proofs.SliceWord.Coupon
import Canon.Lemmas.Links5.Proofs.SliceWord.Pieces

/-!
# Slabs without a piece

## Main statements

* `Links5.SliceWord.isDrawnBy_of_calm`: where nothing happens the figure of a layout consists of
  parallel strands.
-/

noncomputable section

open CategoryTheory Set

namespace Links5.SliceWord

universe u v

open Canon Canon.Skein.RibbonLevel Published5 Autonomous.WordCat
open RibbonGraphB (unitSquare)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S : Shape V (CouponColour V)} {L : Layout S}
  {κ : Fin S.numCoupons → unitSquare → ℝ × ℝ × ℝ} {ε : ℝ} {C : Chart V}
  {strand : Fin S.numSegments → Fin C.size}

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- Strands that differ in `x` form a row. -/
theorem exists_isRow {y : ℝ} (h : C.IsApart y) : ∃ l, IsRow C y l := by
  classical
  obtain ⟨l, hl, ho⟩ := Chart.exists_isOrdered (C := C) (y := y)
    (l := (Finset.univ.filter fun i => C.lo i ≤ y ∧ y ≤ C.hi i).toList)
    (Finset.nodup_toList _) fun i hi j hj hij => by
      simp only [Finset.mem_toList, Finset.mem_filter_univ] at hi hj
      exact h i j hi hj hij
  exact ⟨l, ho, fun i => by rw [← hl.mem_iff]; simp⟩

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- There is only one row at a height. -/
theorem IsRow.unique {y : ℝ} {l l' : List (Fin C.size)} (h : IsRow C y l) (h' : IsRow C y l') :
    l = l' :=
  eq_of_isOrdered h.ordered h'.ordered fun i => (h.mem_iff i).trans (h'.mem_iff i).symm

/-- Where no strand ends and no two strands meet, the figure consists of the parts of the strands
there. -/
theorem isDrawnBy_of_calm (hs : L.HasSlopes) (hC : IsStrandChart L C strand)
    (hκ : IsThickening L κ ε)
    (hup : ∀ c, IsUprightSquare (κ c) (L.coupon c 1 - ε) (L.coupon c 1 + ε)) {s t r : ℝ}
    (hst : s < t) (hlo : ∀ i, C.lo i ∉ Ioc s t) (hhi : ∀ i, C.hi i ∉ Ico s t)
    (hap : ∀ y ∈ Icc s t, C.IsApart y) (hε : ∀ b, ∀ y ∈ Icc s t, ε < |y - L.coupon b 1|)
    (hr : r ∈ Icc s t) {l : List (Fin C.size)} (hl : IsRow C r l) :
    IsRow C s l ∧ IsRow C t l ∧ AreParallel (l.map (part C s t)) s t (labels C l) ∧
      IsDrawnBy (figure L κ ε) s t (l.map (part C s t)) ∅ := by
  have mem : ∀ i, ∀ y ∈ Icc s t, y ∈ Icc (C.lo i) (C.hi i) → C.lo i ≤ s ∧ t ≤ C.hi i :=
    fun i y hy hi => by
      constructor <;> by_contra! h
      exacts [hlo i ⟨h, hi.1.trans hy.2⟩, hhi i ⟨hy.1.trans hi.2, h⟩]
  have hl' : ∀ i ∈ l, C.lo i ≤ s ∧ t ≤ C.hi i := fun i hi => mem i r hr ((hl.mem_iff i).1 hi)
  have hord : ∀ y ∈ Icc s t, IsRow C y l := fun y hy => by
    refine ⟨(List.Pairwise.and_mem.1 hl.ordered).imp fun {i j} h => ?_, fun i =>
      ⟨fun hi => ⟨(hl' i hi).1.trans hy.1, hy.2.trans (hl' i hi).2⟩, fun hi => ?_⟩⟩
    · obtain ⟨hi, hj, hij⟩ := h
      have hsub := ordConnected_Icc.uIcc_subset hr hy
      refine place_lt_place hC.isGraphs (hsub.trans (Icc_subset_Icc (hl' i hi).1 (hl' i hi).2))
        (hsub.trans (Icc_subset_Icc (hl' j hj).1 (hl' j hj).2)) (fun z hz h => ?_) hij
      have hz := hsub hz
      obtain rfl := hap z hz i j ⟨(hl' i hi).1.trans hz.1, hz.2.trans (hl' i hi).2⟩
        ⟨(hl' j hj).1.trans hz.1, hz.2.trans (hl' j hj).2⟩ h
      exact hij.false
    · have := mem i y hy hi
      exact (hl.mem_iff i).2 ⟨this.1.trans hr.1, hr.2.trans this.2⟩
  refine ⟨hord s (left_mem_Icc.2 hst.le), hord t (right_mem_Icc.2 hst.le),
    areParallel_part fun y hy => (hord y hy).ordered, ?_⟩
  rw [no_square (κ := κ) (L := L) (ε := ε) hup (fun b _ => hε b) (e := t) fun b hb => ?_]
  · refine isDrawnBy_of_parts hs hC hκ.far (fun a ha => ?_) fun i y hy hi _ => ?_
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      exact ⟨s, t, i, rfl, (hl' i hi).1, (hl' i hi).2, fun y hy b _ => (hε b y hy).le⟩
    · exact ⟨s, t, List.mem_map_of_mem (((hord y hy).mem_iff i).2 hi), hy⟩
  · have := hε b t (right_mem_Icc.2 hst.le)
    rw [hb, sub_self, abs_zero] at this
    exact this.not_gt hκ.pos

/-- Where nothing happens the figure reads as the empty word. -/
theorem reads_of_calm (hs : L.HasSlopes) (hC : IsStrandChart L C strand)
    (hκ : IsThickening L κ ε)
    (hup : ∀ c, IsUprightSquare (κ c) (L.coupon c 1 - ε) (L.coupon c 1 + ε)) {s t : ℝ}
    (hst : s < t) (hlo : ∀ i, C.lo i ∉ Ioc s t) (hhi : ∀ i, C.hi i ∉ Ico s t)
    (hap : ∀ y ∈ Icc s t, C.IsApart y) (hε : ∀ b, ∀ y ∈ Icc s t, ε < |y - L.coupon b 1|) :
    Reads L κ ε C s t := by
  obtain ⟨l, hl⟩ := exists_isRow (hap s (left_mem_Icc.2 hst.le))
  obtain ⟨h₁, h₂, h₃, h₄⟩ := isDrawnBy_of_calm hs hC hκ hup hst hlo hhi hap hε
    (left_mem_Icc.2 hst.le) hl
  exact ⟨l, [], l, h₁, h₂, .strands hst h₃ h₄⟩

end Links5.SliceWord
