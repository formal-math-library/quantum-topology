import Canon.Lemmas.Links5.Proofs.SliceWord.Slab

/-!
# Rows of a drawing and of a chart

Where a drawing of the figure of a layout has parallel strands, the chart of the layout has the same
strands in the same order.

## Main definitions

* `Links5.SliceWord.IsCalm`: nothing happens between two heights.
* `Links5.SliceWord.IsRow`: the strands at a height, from left to right.
* `Links5.SliceWord.strands`: the strands of the chart along those of a drawing.

## Main statements

* `Links5.SliceWord.isCalm_of_drawsRow`
-/

noncomputable section

open CategoryTheory Set

namespace Links5.SliceWord

universe u v

open Canon Canon.Skein.RibbonLevel Published5
open RibbonGraphB (unitSquare)
open RibbonSkein.OtherBridge (labelArrow)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S : Shape V (CouponColour V)} {L : Layout S}
  {κ : Fin S.numCoupons → unitSquare → ℝ × ℝ × ℝ} {ε : ℝ} {C : Chart V}
  {strand : Fin S.numSegments → Fin C.size}

/-- Between the heights `p` and `q` the strands of the chart neither end nor cross, and there is no
coupon. -/
structure IsCalm (L : Layout S) (C : Chart V) (p q : ℝ) : Prop where
  through : ∀ i, C.lo i ≤ q → p ≤ C.hi i → C.lo i ≤ p ∧ q ≤ C.hi i
  apart : ∀ y ∈ Ico p q, C.IsApart y
  noCoupon : Chart.NoCoupon L.coupon p q

/-- The list has the strands of the chart at the height `y`, from left to right. -/
structure IsRow (C : Chart V) (y : ℝ) (l : List (Fin C.size)) : Prop where
  ordered : C.IsOrdered y l
  mem_iff : ∀ i, i ∈ l ↔ C.lo i ≤ y ∧ y ≤ C.hi i

/-- Calm slabs are put together. -/
theorem IsCalm.trans {p q r : ℝ} (h : IsCalm L C p q) (h' : IsCalm L C q r)
    (hlt : ∀ i, C.lo i < C.hi i) : IsCalm L C p r where
  through i h₁ h₂ := by
    rcases le_or_gt (C.lo i) q with h₃ | h₃
    · obtain ⟨h₄, h₅⟩ := h.through i h₃ h₂
      exact ⟨h₄, (h'.through i h₁ h₅).2⟩
    · exact absurd (h'.through i h₁ (h₃.le.trans (hlt i).le)).1 h₃.not_ge
  apart y hy := (lt_or_ge y q).elim (fun h₁ => h.apart y ⟨hy.1, h₁⟩)
    fun h₁ => h'.apart y ⟨h₁, hy.2⟩
  noCoupon c hc := (le_total (L.coupon c 1) q).elim (fun h₁ => h.noCoupon c ⟨hc.1, h₁⟩)
    fun h₁ => h'.noCoupon c ⟨h₁, hc.2⟩

/-- In a calm slab the order from left to right is kept. -/
theorem IsCalm.isOrdered {p q : ℝ} (h : IsCalm L C p q) (hG : C.IsGraphs)
    {l : List (Fin C.size)} (hl : ∀ i ∈ l, C.lo i ≤ p ∧ q ≤ C.hi i) (ho : C.IsOrdered q l) :
    ∀ y ∈ Icc p q, C.IsOrdered y l := by
  intro y hy
  refine (List.Pairwise.and_mem.1 ho).imp fun {i j} ⟨hi, hj, hij⟩ => ?_
  by_contra! hle
  have hc : ∀ {i}, i ∈ l → ContinuousOn (fun z => C.place i z 0) (Icc y q) := fun {i} hi =>
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn ((hG i).2.1.mono
      (Icc_subset_Icc ((hl i hi).1.trans hy.1) (hl i hi).2))
  obtain ⟨z, hz, e⟩ := isPreconnected_Icc.intermediate_value₂ (right_mem_Icc.2 hy.2)
    (left_mem_Icc.2 hy.2) (hc hi) (hc hj) hij.le hle
  have hzq : z ≠ q := fun e' => hij.ne (e' ▸ e)
  have mem : ∀ {i}, i ∈ l → z ∈ Icc (C.lo i) (C.hi i) := fun {i} hi =>
    ⟨(hl i hi).1.trans (hy.1.trans hz.1), hz.2.trans (hl i hi).2⟩
  obtain rfl := h.apart z ⟨hy.1.trans hz.1, hz.2.lt_of_ne hzq⟩ i j (mem hi) (mem hj) e
  exact hij.false

variable (C) in
/-- The strands of the chart along which the strands of a drawing run. -/
def strands (M : List (LevelStrand V)) : List (Fin C.size) := M.filterMap (track C)

/-- The strands along two lists of strands are put together. -/
theorem strands_append (M N : List (LevelStrand V)) :
    strands C (M ++ N) = strands C M ++ strands C N :=
  List.filterMap_append

/-- A strand of the chart is in the list if it is chosen for a strand of the drawing. -/
theorem mem_strands {M : List (LevelStrand V)} {i : Fin C.size} :
    i ∈ strands C M ↔ ∃ a ∈ M, track C a = some i :=
  List.mem_filterMap

/-- The strands of the chart have the labels of those of the drawing. -/
theorem map_strands {M : List (LevelStrand V)} (hM : ∀ a ∈ M, ∃ i, track C a = some i) :
    (strands C M).map C.strandEnd = (M.map LevelStrand.label).map ULift.down := by
  induction M with
  | nil => rfl
  | cons a M ih =>
    obtain ⟨i, hi⟩ := hM a List.mem_cons_self
    rw [strands, List.filterMap_cons_some hi, List.map_cons, ← strands,
      ih fun b hb => hM b (List.mem_cons_of_mem _ hb), (tracks_of_track hi).strandEnd]
    rfl

/-- Strands that run along each other have the same place from left to right. -/
theorem Tracks.place_zero {a : LevelStrand V} {i : Fin C.size} (h : Tracks C a i) {y : ℝ}
    (hy : y ∈ Icc a.lo a.hi) : C.place i y 0 = (a.place y).2 :=
  congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (h.place y hy)

/-- The strands of the chart have the order of those of the drawing. -/
theorem isOrdered_strands {M : List (LevelStrand V)} {y : ℝ} (hy : ∀ a ∈ M, y ∈ Icc a.lo a.hi)
    (hM : M.Pairwise fun a b => (a.place y).2 < (b.place y).2) : C.IsOrdered y (strands C M) := by
  refine List.pairwise_filterMap.2 ((List.Pairwise.and_mem.1 hM).imp ?_)
  rintro a b ⟨ha, hb, h⟩ i hi j hj
  rwa [(tracks_of_track hi).place_zero (hy a ha), (tracks_of_track hj).place_zero (hy b hb)]

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- Strands in order from left to right are different. -/
theorem nodup_of_isOrdered {y : ℝ} {l : List (Fin C.size)} (h : C.IsOrdered y l) : l.Nodup :=
  h.imp fun hij => ne_of_apply_ne (fun k => C.place k y 0) hij.ne

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- Strands in one order from left to right differ in `x`. -/
theorem IsRow.isApart {y : ℝ} {l : List (Fin C.size)} (h : IsRow C y l) : C.IsApart y :=
  fun i j hi hj e => List.inj_on_of_nodup_map (f := fun k => C.place k y 0)
    (List.pairwise_map.2 (h.ordered.imp ne_of_lt)) ((h.mem_iff i).2 hi) ((h.mem_iff j).2 hj) e

/-- The square of a coupon reaches the height of its point. -/
theorem mem_of_height_mem (hκ : IsThickening L κ ε) {s r : ℝ} {N : List (LevelStrand V)}
    {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow V)} (hF : IsDrawnBy (figure L κ ε) s r N K)
    {c : Fin S.numCoupons} (hc : L.coupon c 1 ∈ Icc s r) :
    (κ c, labelArrow (S.label c)) ∈ K := by
  obtain ⟨q, hq⟩ := hκ.centre c
  rw [← hF.2.2]
  refine ⟨⟨c, rfl⟩, q, ?_⟩
  show (κ c q).2.2 ∈ Icc s r
  rw [hq]
  exact hc

/-- Where the drawing has parallel strands the chart is calm and has these strands. -/
theorem isCalm_of_drawsRow (hL : L.IsAdmissible) (hs : L.HasSlopes)
    (hC : IsStrandChart L C strand) (hκ : IsThickening L κ ε) {s r : ℝ} (hsr : s < r)
    {M : List (LevelStrand V)} (hM : DrawsRow (figure L κ ε) s r M) :
    IsCalm L C s r ∧ (∀ a ∈ M, ∃ i, track C a = some i) ∧
      ∀ y ∈ Icc s r, IsRow C y (strands C M) := by
  have hends := hM.1.2.1
  have hN : ∀ a ∈ M, a.lo < a.hi ∧ s ≤ a.lo ∧ a.hi ≤ r := fun a ha => by
    rw [(hends a ha).1, (hends a ha).2]
    exact ⟨hsr, le_rfl, le_rfl⟩
  have hφ : ∀ a ∈ M, ∃ i, track C a = some i := fun a ha =>
    exists_track (exists_tracks hL hs hC hκ.pos (hN a ha).1 (hM.2.1 a ha).1 (hM.2.1 a ha).2)
  have hmem : ∀ {i}, C.lo i ≤ r → s ≤ C.hi i → i ∈ strands C M := fun h h' => mem_strands.2
    (exists_eq_of_reaches hL hs hC hκ hM.2 hsr hN hφ (fun w hw => hw.elim) h h')
  have hspan : ∀ {i}, i ∈ strands C M → C.lo i ≤ s ∧ r ≤ C.hi i := fun {i} hi => by
    obtain ⟨a, ha, hai⟩ := mem_strands.1 hi
    have hT := tracks_of_track hai
    exact ⟨hT.lo_le.trans (hends a ha).1.le, (hends a ha).2.ge.trans hT.le_hi⟩
  have hrow : ∀ y ∈ Icc s r, IsRow C y (strands C M) := fun y hy =>
    ⟨isOrdered_strands (fun a ha => by rwa [(hends a ha).1, (hends a ha).2]) (hM.1.sorted hy),
      fun i => ⟨fun hi => ⟨(hspan hi).1.trans hy.1, hy.2.trans (hspan hi).2⟩,
        fun hi => hmem (hi.1.trans hy.2) (hy.1.trans hi.2)⟩⟩
  exact ⟨⟨fun i h h' => hspan (hmem h h'), fun y hy => (hrow y (Ico_subset_Icc_self hy)).isApart,
    fun c hc => (mem_of_height_mem hκ hM.2 hc).elim⟩, hφ, hrow⟩

end Links5.SliceWord
