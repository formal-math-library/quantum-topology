import Canon.Lemmas.Links5.Proofs.SliceWord.Legs
import Canon.Lemmas.Links5.Proofs.SliceWord.Letters

/-!
# Crossings, minima and maxima of a drawing

Where a drawing of the figure of a layout has a crossing, a minimum or a maximum, the chart of the
layout shows the same elementary tangle between the same strands.

## Main statements

* `Links5.SliceWord.isGenerator_crossing`, `Links5.SliceWord.isGenerator_cup`,
  `Links5.SliceWord.isGenerator_cap`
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

/-- The strands of an elementary piece have two ends, in its slab. -/
theorem lo_lt_hi_of_drawsPiece {N : List (LevelStrand V)}
    {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow V)} {s c d r : ℝ} {g : Gen (ribbonSig V)}
    (h : DrawsPiece N K s c d r g) (hsc : s < c) (hdr : d < r) :
    ∀ a ∈ N, a.lo < a.hi ∧ s ≤ a.lo ∧ a.hi ≤ r := by
  rcases g with g | a | a
  · cases g using RibbonBox.cases with
    | crossing front a b =>
      obtain ⟨rfl, -, P, Q, rfl, -⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨hsc.trans hdr, le_rfl, le_rfl⟩, hsc.trans hdr, le_rfl, le_rfl⟩
    | coupon X Y f =>
      obtain ⟨hcd, κ, B, T, -, -, rfl, ⟨-, hB, -⟩, -, ⟨-, hT, -⟩, -⟩ := h
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · rw [(hB a ha).1, (hB a ha).2]
        exact ⟨hsc, le_rfl, (hcd.trans hdr).le⟩
      · rw [(hT a ha).1, (hT a ha).2]
        exact ⟨hdr, (hsc.trans hcd).le, le_rfl⟩
  · obtain ⟨rfl, -, P, Q, rfl, -⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨hdr, hsc.le, le_rfl⟩, hdr, hsc.le, le_rfl⟩
  · obtain ⟨rfl, -, P, Q, rfl, -⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨hsc, le_rfl, hdr.le⟩, hsc, le_rfl, hdr.le⟩

/-- Strands that run along each other have the same distance from the viewer. -/
theorem Tracks.place_two {a : LevelStrand V} {i : Fin C.size} (h : Tracks C a i) {y : ℝ}
    (hy : y ∈ Icc a.lo a.hi) : C.place i y 2 = (a.place y).1 :=
  congrArg (fun p : ℝ × ℝ × ℝ => p.1) (h.place y hy)

/-- Strands of the chart meet where the strands of the drawing meet along which they run. -/
theorem Tracks.place_eq {a b : LevelStrand V} {i j : Fin C.size} (h : Tracks C a i)
    (h' : Tracks C b j) {y : ℝ} (hy : y ∈ Icc a.lo a.hi) (hy' : y ∈ Icc b.lo b.hi)
    (e : a.place y = b.place y) : C.place i y = C.place j y :=
  seen_injective ((h.place y hy).trans (Eq.trans (by rw [LevelStrand.point, e]; rfl)
    (h'.place y hy').symm))

/-- The strands of the chart along one strand and those beside it. -/
theorem strands_singleton {A B : List (LevelStrand V)} {a : LevelStrand V} {i : Fin C.size}
    (hi : track C a = some i) : strands C (A ++ [a] ++ B) = strands C A ++ i :: strands C B := by
  simp [strands, hi]

/-- The strands of the chart along two strands and those beside them. -/
theorem strands_pair {A B : List (LevelStrand V)} {a b : LevelStrand V} {i j : Fin C.size}
    (hi : track C a = some i) (hj : track C b = some j) :
    strands C (A ++ [a, b] ++ B) = strands C A ++ i :: j :: strands C B := by
  simp [strands, hi, hj]

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- Neighbours in order. -/
theorem lt_of_isOrdered {A B : List (Fin C.size)} {i j : Fin C.size} {y : ℝ}
    (h : C.IsOrdered y (A ++ i :: j :: B)) : C.place i y 0 < C.place j y 0 :=
  List.rel_of_pairwise_cons (List.pairwise_append.1 h).2.1 List.mem_cons_self

section Slice

variable {p s c d r : ℝ} {σ : Slab (ribbonSig V)} {A N B M M' : List (LevelStrand V)}
  {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow V)}
  (h : SliceWith (figure L κ ε) s c d r σ A N B K) (hM : SliceEnds N K s c d r σ.gen M M')
include h hM

/-- The strands of a slice have two ends, in its slab. -/
theorem lo_lt_hi_of_sliceWith : ∀ a ∈ A ++ N ++ B, a.lo < a.hi ∧ s ≤ a.lo ∧ a.hi ≤ r :=
  fun a ha => by
    have hsr : s < r := h.lt_low.trans_le (hM.le.trans h.top_lt.le)
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · rw [(h.left.2.1 a ha).1, (h.left.2.1 a ha).2]
      exact ⟨hsr, le_rfl, le_rfl⟩
    · exact lo_lt_hi_of_drawsPiece h.piece h.lt_low h.top_lt a ha
    · rw [(h.right.2.1 a ha).1, (h.right.2.1 a ha).2]
      exact ⟨hsr, le_rfl, le_rfl⟩

variable (hL : L.IsAdmissible) (hs : L.HasSlopes) (hC : IsStrandChart L C strand)
  (hκ : IsThickening L κ ε)
include hL hs hC hκ

/-- The strands of a slice run along strands of the chart. -/
theorem exists_track_of_sliceWith : ∀ a ∈ A ++ N ++ B, ∃ i, track C a = some i := fun a ha =>
  exists_track (exists_tracks hL hs hC hκ.pos (lo_lt_hi_of_sliceWith h hM a ha).1
    (h.drawn.1 a ha).1 (h.drawn.1 a ha).2)

variable (hp : p ≤ s) (hcalm : IsCalm L C p s)
include hp hcalm

omit hL hs hC hκ in
/-- A strand that begins at the lower level of a slice begins below the calm slab. -/
theorem lo_le_of_mem {a : LevelStrand V} (ha : a ∈ A ++ N ++ B) (hlo : a.lo = s) {i : Fin C.size}
    (hi : track C a = some i) : C.lo i ≤ p ∧ s ≤ C.hi i := by
  have hT := tracks_of_track hi
  have h₁ := (lo_lt_hi_of_sliceWith h hM a ha).1.le.trans hT.le_hi
  rw [hlo] at h₁
  exact ⟨(hcalm.through i (hT.lo_le.trans hlo.le) (hp.trans h₁)).1, h₁⟩

omit hL hs hκ in
/-- Strands of the piece that are in order at a height are so together with those beside the piece;
below the slice the order is that at its lower level. -/
theorem isOrdered_append {y : ℝ} (hy : y ∈ Icc p r) {D : List (LevelStrand V)}
    (hD : ∀ a ∈ D, a ∈ N ∧ max s y ∈ Icc a.lo a.hi)
    (hlt : D.Pairwise fun a b => (a.place (max s y)).2 < (b.place (max s y)).2) :
    C.IsOrdered y (strands C (A ++ D ++ B)) := by
  have hsr : s < r := h.lt_low.trans_le (hM.le.trans h.top_lt.le)
  have hz : max s y ∈ Icc s r := ⟨le_max_left _ _, max_le hsr.le hy.2⟩
  have hA : ∀ a ∈ A, max s y ∈ Icc a.lo a.hi := fun a ha => by
    rwa [(h.left.2.1 a ha).1, (h.left.2.1 a ha).2]
  have hB : ∀ b ∈ B, max s y ∈ Icc b.lo b.hi := fun a ha => by
    rwa [(h.right.2.1 a ha).1, (h.right.2.1 a ha).2]
  have hmem : ∀ a ∈ A ++ D ++ B, a ∈ A ++ N ++ B ∧ max s y ∈ Icc a.lo a.hi := fun a ha => by
    simp only [List.mem_append] at ha ⊢
    rcases ha with (ha | ha) | ha
    exacts [⟨.inl (.inl ha), hA a ha⟩, ⟨.inl (.inr (hD a ha).1), (hD a ha).2⟩, ⟨.inr ha, hB a ha⟩]
  have key : C.IsOrdered (max s y) (strands C (A ++ D ++ B)) := by
    refine isOrdered_strands (fun a ha => (hmem a ha).2) (List.pairwise_append.2
      ⟨List.pairwise_append.2 ⟨h.left.sorted hz, hlt, fun a ha b hb => ?_⟩, h.right.sorted hz,
        fun a ha b hb => ?_⟩)
    · exact h.left_lt a ha b (List.mem_append_left _ (hD b hb).1) _ ⟨hA a ha, (hD b hb).2⟩
    · rcases List.mem_append.1 ha with ha | ha
      exacts [h.left_lt a ha b (List.mem_append_right _ hb) _ ⟨hA a ha, hB b hb⟩,
        h.lt_right a (hD a ha).1 b hb _ ⟨(hD a ha).2, hB b hb⟩]
  rcases le_total s y with hsy | hsy
  · rwa [max_eq_right hsy] at key
  · rw [max_eq_left hsy] at key hmem
    refine hcalm.isOrdered hC.isGraphs (fun i hi => ?_) key y ⟨hy.1, hsy⟩
    obtain ⟨a, ha, hai⟩ := mem_strands.1 hi
    exact lo_le_of_mem h hM hp hcalm (hmem a ha).1
      (le_antisymm (hmem a ha).2.1 (lo_lt_hi_of_sliceWith h hM a (hmem a ha).1).2.1) hai

omit hM hL hs hC hp in
/-- A slice without a coupon has no coupon of the layout. -/
theorem noCoupon_of_eq_empty (hK : K = ∅) : Chart.NoCoupon L.coupon p r := fun c hc => by
  rcases le_total (L.coupon c 1) s with hcs | hcs
  · exact hcalm.noCoupon c ⟨hc.1, hcs⟩
  · have := mem_of_height_mem hκ h.drawn ⟨hcs, hc.2⟩
    rwa [hK] at this

omit hp in
/-- Every strand of the chart that reaches into the slab of a slice is one of the slice. -/
theorem mem_strands_of_reaches {i : Fin C.size} (hlo : C.lo i ≤ r) (hhi : p ≤ C.hi i) :
    i ∈ strands C (A ++ N ++ B) := by
  have hsr : s < r := h.lt_low.trans_le (hM.le.trans h.top_lt.le)
  refine mem_strands.2 (exists_eq_of_reaches hL hs hC hκ h.drawn hsr (lo_lt_hi_of_sliceWith h hM)
    (exists_track_of_sliceWith h hM hL hs hC hκ) (fun w hw q => ?_) hlo ?_)
  · have := hM.coupons w hw q
    exact ⟨h.lt_low.trans_le this.1, this.2.trans_lt h.top_lt⟩
  · by_contra! hlt
    exact hlt.not_ge (hcalm.through i ((hC.lo_lt_hi i).le.trans hlt.le) hhi).2

variable {q : ℝ} (hq : q ∈ Ioc d r)
include hq

omit hp in
/-- Strands in order that are all those of a slice are all that reach into its slab. -/
theorem isListed_of_isOrdered {y : ℝ} (hl : C.IsOrdered y (strands C (A ++ N ++ B))) :
    C.IsListed p q (strands C (A ++ N ++ B)) :=
  ⟨nodup_of_isOrdered hl, fun _ h₁ h₂ =>
    mem_strands_of_reaches h hM hL hs hC hκ hcalm (h₁.trans hq.2) h₂⟩

/-- A crossing of the drawing is one of the chart. -/
theorem isGenerator_crossing {front : Bool} {a b : (ribbonSig V).Label}
    (hg : DrawsPiece N K s c d r (.box (.crossing front a b))) :
    C.IsGenerator L.coupon S.label p q (strands C A) (strands C B)
      (.crossing a.down b.down front) := by
  have hφ := exists_track_of_sliceWith h hM hL hs hC hκ
  have hlow := h.lt_low
  obtain ⟨rfl, hK, P, Q, rfl, hPQ, hQP, hf⟩ := hg
  have hi' : ((s, r, P, a) : LevelStrand V) ∈ A ++ [(s, r, P, a), (s, r, Q, b)] ++ B := by simp
  have hj' : ((s, r, Q, b) : LevelStrand V) ∈ A ++ [(s, r, P, a), (s, r, Q, b)] ++ B := by simp
  obtain ⟨i, hi⟩ := hφ _ hi'
  obtain ⟨j, hj⟩ := hφ _ hj'
  have hTi := tracks_of_track hi
  have hTj := tracks_of_track hj
  have hpi := lo_le_of_mem h hM hp hcalm hi' rfl hi
  have hpj := lo_le_of_mem h hM hp hcalm hj' rfl hj
  have hcr := h.top_lt
  have hmax : ∀ y ≤ r, max s y ∈ Icc s r := fun y hy =>
    ⟨le_max_left _ _, max_le (hlow.trans hcr).le hy⟩
  have hord : ∀ y ∈ Icc p q, C.IsOrdered y (strands C A ++ i :: strands C B) ∧
      C.IsOrdered y (strands C A ++ j :: strands C B) := fun y hy => by
    have hy' : y ∈ Icc p r := ⟨hy.1, hy.2.trans hq.2⟩
    rw [← strands_singleton hi, ← strands_singleton hj]
    exact ⟨isOrdered_append h hM hC hp hcalm hy' (by simpa using hmax y hy'.2) (by simp),
      isOrdered_append h hM hC hp hcalm hy' (by simpa using hmax y hy'.2) (by simp)⟩
  have hlt : ∀ y ∈ Ico p c, C.IsOrdered y (strands C (A ++ [(s, r, P, a), (s, r, Q, b)] ++ B)) :=
    fun y hy => isOrdered_append h hM hC hp hcalm ⟨hy.1, hy.2.le.trans hcr.le⟩
      (by simpa using hmax y (hy.2.le.trans hcr.le))
      (by simpa using hPQ _ ⟨le_max_left _ _, max_lt hlow hy.2⟩)
  have hgt : ∀ y ∈ Ioc c r, C.IsOrdered y (strands C (A ++ [(s, r, Q, b), (s, r, P, a)] ++ B)) :=
    fun y hy => isOrdered_append h hM hC hp hcalm ⟨hp.trans (hlow.trans hy.1).le, hy.2⟩
      (by simpa using hmax y hy.2)
      (by simpa using hQP _ ⟨lt_max_of_lt_right hy.1, max_le (hlow.trans hcr).le hy.2⟩)
  have hl := isListed_of_isOrdered h hM hL hs hC hκ hcalm hq (hlt p ⟨le_rfl, hp.trans_lt hlow⟩)
  rw [strands_pair hi hj] at hlt hl
  rw [strands_pair hj hi] at hgt
  refine ⟨i, j, hTi.strandEnd, hTj.strandEnd, by
      simpa [Chart.IsSpanning] using
        ⟨⟨hpi.1, hq.2.trans hTi.le_hi⟩, hpj.1, hq.2.trans hTj.le_hi⟩, hl,
    fun c' hc' => noCoupon_of_eq_empty h hκ hcalm hK c' ⟨hc'.1, hc'.2.trans hq.2⟩, hord,
    lt_of_isOrdered (hlt p ⟨le_rfl, hp.trans_lt hlow⟩), lt_of_isOrdered (hgt q hq),
    fun t ht e => ?_⟩
  obtain rfl : t = c := by
    rcases lt_trichotomy t c with h' | h' | h'
    exacts [absurd e (lt_of_isOrdered (hlt t ⟨ht.1, h'⟩)).ne, h',
      absurd e (lt_of_isOrdered (hgt t ⟨h', ht.2.trans hq.2⟩)).ne']
  rw [hTi.place_two ⟨hlow.le, ht.2.trans hq.2⟩, hTj.place_two ⟨hlow.le, ht.2.trans hq.2⟩]
  cases front <;> simpa using hf

omit hM hL hs hp hq in
/-- Two strands that meet at a height without a coupon have a common end there. -/
theorem end_of_place_eq (hK : K = ∅) {i j : Fin C.size} {y : ℝ} (hy : y ∈ Icc p r)
    (hi : y ∈ Icc (C.lo i) (C.hi i)) (hj : y ∈ Icc (C.lo j) (C.hi j))
    (e : C.place i y = C.place j y) (hne : i ≠ j) :
    y = C.lo i ∧ y = C.lo j ∨ y = C.hi i ∧ y = C.hi j := by
  rcases hC.apart hi hj e with h' | h' | h' | ⟨c, hc⟩
  · exact absurd h' hne
  · exact .inl h'
  · exact .inr h'
  · refine absurd ?_ (noCoupon_of_eq_empty h hκ hcalm hK c)
    rwa [← hc, (hC.isGraphs i).2.2 y hi]

/-- A minimum of the drawing is one of the chart. -/
theorem isGenerator_cup {a : (ribbonSig V).Label} (hg : DrawsPiece N K s c d r (.cup a)) :
    C.IsGenerator L.coupon S.label p q (strands C A) (strands C B) (.cup a.down) := by
  have hφ := exists_track_of_sliceWith h hM hL hs hC hκ
  have hlow := h.lt_low
  obtain ⟨rfl, hK, P, Q, rfl, he, hPQ⟩ := hg
  have hcr := h.top_lt
  obtain ⟨i, hi⟩ := hφ (c, r, P, a) (by simp)
  obtain ⟨j, hj⟩ := hφ (c, r, Q, (ribbonSig V).dual a) (by simp)
  have hTi := tracks_of_track hi
  have hTj := tracks_of_track hj
  have hmax : ∀ y ∈ Icc c r, max s y ∈ Icc c r := fun y hy => by
    rwa [max_eq_right (hlow.le.trans hy.1)]
  have hpc := hp.trans_lt hlow
  have hord : ∀ y ∈ Icc c q, C.IsOrdered y (strands C A ++ i :: strands C B) ∧
      C.IsOrdered y (strands C A ++ j :: strands C B) := fun y hy => by
    have hy' : y ∈ Icc c r := ⟨hy.1, hy.2.trans hq.2⟩
    have hy₀ : y ∈ Icc p r := ⟨hpc.le.trans hy.1, hy'.2⟩
    rw [← strands_singleton hi, ← strands_singleton hj]
    exact ⟨isOrdered_append h hM hC hp hcalm hy₀ (by simpa using hmax y hy') (by simp),
      isOrdered_append h hM hC hp hcalm hy₀ (by simpa using hmax y hy') (by simp)⟩
  have hlt : ∀ y ∈ Ioc c q, C.IsOrdered y
      (strands C (A ++ [(c, r, P, a), (c, r, Q, (ribbonSig V).dual a)] ++ B)) := fun y hy => by
    have hy' : y ∈ Icc c r := ⟨hy.1.le, hy.2.trans hq.2⟩
    exact isOrdered_append h hM hC hp hcalm ⟨(hpc.trans hy.1).le, hy'.2⟩
      (by simpa using hmax y hy')
      (by simpa using hPQ _ ⟨lt_max_of_lt_right hy.1, (hmax y hy').2⟩)
  have hl := isListed_of_isOrdered h hM hL hs hC hκ hcalm hq (hlt q ⟨hq.1, le_rfl⟩)
  rw [strands_pair hi hj] at hlt hl
  have hpt := hTi.place_eq hTj ⟨le_rfl, hcr.le⟩ ⟨le_rfl, hcr.le⟩ he
  have hlo := (end_of_place_eq h hC hκ hcalm hK ⟨hpc.le, hcr.le⟩
    ⟨hTi.lo_le, hcr.le.trans hTi.le_hi⟩ ⟨hTj.lo_le, hcr.le.trans hTj.le_hi⟩ hpt fun e =>
      (lt_of_isOrdered (hlt q ⟨hq.1, le_rfl⟩)).ne (by rw [e])).resolve_right fun h' =>
    (hcr.trans_le hTi.le_hi).ne h'.1
  exact ⟨i, j, c, ⟨hpc, hq.1⟩, hTi.strandEnd, hTj.strandEnd, hlo.1.symm, hlo.2.symm,
    hq.2.trans hTi.le_hi, hq.2.trans hTj.le_hi, hl,
    fun c' hc' => noCoupon_of_eq_empty h hκ hcalm hK c' ⟨hc'.1, hc'.2.trans hq.2⟩, hpt, hord,
    fun t ht => lt_of_isOrdered (hlt t ht)⟩

/-- A maximum of the drawing is one of the chart. -/
theorem isGenerator_cap {a : (ribbonSig V).Label} (hg : DrawsPiece N K s c d r (.cap a)) :
    C.IsGenerator L.coupon S.label p q (strands C A) (strands C B)
      (.cap (TangleEnd.flip a.down)) := by
  have hφ := exists_track_of_sliceWith h hM hL hs hC hκ
  have hlow := h.lt_low
  obtain ⟨rfl, hK, P, Q, rfl, he, hPQ⟩ := hg
  have hcr := h.top_lt
  have hi' : ((s, c, P, (ribbonSig V).dual a) : LevelStrand V) ∈
      A ++ [(s, c, P, (ribbonSig V).dual a), (s, c, Q, a)] ++ B := by simp
  have hj' : ((s, c, Q, a) : LevelStrand V) ∈
      A ++ [(s, c, P, (ribbonSig V).dual a), (s, c, Q, a)] ++ B := by simp
  obtain ⟨i, hi⟩ := hφ _ hi'
  obtain ⟨j, hj⟩ := hφ _ hj'
  have hTi := tracks_of_track hi
  have hTj := tracks_of_track hj
  have hpi := lo_le_of_mem h hM hp hcalm hi' rfl hi
  have hpj := lo_le_of_mem h hM hp hcalm hj' rfl hj
  have hmax : ∀ y ≤ c, max s y ∈ Icc s c := fun y hy => ⟨le_max_left _ _, max_le hlow.le hy⟩
  have hpc := hp.trans_lt hlow
  have hord : ∀ y ∈ Icc p c, C.IsOrdered y (strands C A ++ i :: strands C B) ∧
      C.IsOrdered y (strands C A ++ j :: strands C B) := fun y hy => by
    rw [← strands_singleton hi, ← strands_singleton hj]
    exact ⟨isOrdered_append h hM hC hp hcalm ⟨hy.1, hy.2.trans hcr.le⟩
        (by simpa using hmax y hy.2) (by simp),
      isOrdered_append h hM hC hp hcalm ⟨hy.1, hy.2.trans hcr.le⟩
        (by simpa using hmax y hy.2) (by simp)⟩
  have hlt : ∀ y ∈ Ico p c, C.IsOrdered y
      (strands C (A ++ [(s, c, P, (ribbonSig V).dual a), (s, c, Q, a)] ++ B)) := fun y hy =>
    isOrdered_append h hM hC hp hcalm ⟨hy.1, hy.2.le.trans hcr.le⟩ (by simpa using hmax y hy.2.le)
      (by simpa using hPQ _ ⟨le_max_left _ _, max_lt hlow hy.2⟩)
  have hl := isListed_of_isOrdered h hM hL hs hC hκ hcalm hq (hlt p ⟨le_rfl, hpc⟩)
  rw [strands_pair hi hj] at hlt hl
  have hpt := hTi.place_eq hTj ⟨hlow.le, le_rfl⟩ ⟨hlow.le, le_rfl⟩ he
  have hhi := (end_of_place_eq h hC hκ hcalm hK ⟨hpc.le, hcr.le⟩
    ⟨hpi.1.trans hpc.le, hTi.le_hi⟩ ⟨hpj.1.trans hpc.le, hTj.le_hi⟩ hpt fun e =>
      (lt_of_isOrdered (hlt p ⟨le_rfl, hpc⟩)).ne (by rw [e])).resolve_left fun h' =>
    (hpi.1.trans_lt hpc).ne' h'.1
  exact ⟨i, j, c, ⟨hpc, hq.1⟩, hTi.strandEnd, hTj.strandEnd.trans (TangleEnd.flip_flip _).symm,
    hhi.1.symm, hhi.2.symm, hpi.1, hpj.1, hl,
    fun c' hc' => noCoupon_of_eq_empty h hκ hcalm hK c' ⟨hc'.1, hc'.2.trans hq.2⟩, hpt, hord,
    fun t ht => lt_of_isOrdered (hlt t ht)⟩

end Slice

end Links5.SliceWord
