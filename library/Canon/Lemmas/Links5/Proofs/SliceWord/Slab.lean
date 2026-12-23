import Canon.Lemmas.Links5.Proofs.SliceWord.Figure

/-!
# The strands of a chart in a slab of a drawing

Between two heights a drawing of the figure of a layout has all strands of the chart of the layout.

## Main definitions

* `Links5.SliceWord.track`: the strand of the chart that runs along a strand of a drawing.

## Main statements

* `Links5.SliceWord.exists_eq_of_reaches`: every strand of the chart that reaches into the slab runs
  along a strand of the drawing.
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

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The strands of a layout begin and end at its nodes. -/
theorem IsStrandChart.exists_nodes {Coupon : List (TangleEnd V) → List (TangleEnd V) → Type v}
    {S : Shape V Coupon} {L : Layout S} {strand : Fin S.numSegments → Fin C.size}
    (hC : IsStrandChart L C strand) (hs : L.HasSlopes) (i : Fin C.size) :
    (∃ n, L.pos n 1 = C.lo i ∧ L.pos n = C.place i (C.lo i)) ∧
      ∃ n, L.pos n 1 = C.hi i ∧ L.pos n = C.place i (C.hi i) := by
  have hlt := (hC.lo_lt_hi i).le
  obtain ⟨k, rfl, hk⟩ := hC.exists_segment i _ (left_mem_Icc.2 hlt)
  obtain ⟨k', hk', hk₁⟩ := hC.exists_segment _ _ (right_mem_Icc.2 hlt)
  have e : L.pos (L.lowNode k) 1 = C.lo (strand k) :=
    le_antisymm ((L.reaches_iff (hs k)).1 hk).1 (hC.lo_le k)
  have e' : L.pos (L.highNode k') 1 = C.hi (strand k) :=
    le_antisymm (hk' ▸ hC.le_hi k') ((L.reaches_iff (hs k')).1 hk₁).2
  refine ⟨⟨_, e, ?_⟩, ⟨_, e', ?_⟩⟩
  · rw [← hC.place k _ hk, ← e, Layout.lowNode, point_node hs]
  · rw [← hk', ← hC.place k' _ (hk' ▸ hk₁), hk', ← e', Layout.highNode, point_node hs]

/-- A point of a strand lies on a ribbon of the figure, or in the square of a coupon where the
strand ends. -/
theorem visible_or (hL : L.IsAdmissible) (hs : L.HasSlopes) (hC : IsStrandChart L C strand)
    (hκ : IsThickening L κ ε) {i : Fin C.size} {y : ℝ} (hy : y ∈ Icc (C.lo i) (C.hi i)) :
    ((∃ z ∈ (figure L κ ε).1, z.1 = seen (C.place i y)) ∧ ∀ c, C.place i y ≠ L.coupon c) ∨
      ∃ c, |y - L.coupon c 1| < ε ∧ seen (C.place i y) ∈ range (κ c) ∧
        (C.lo i = L.coupon c 1 ∨ C.hi i = L.coupon c 1) := by
  obtain ⟨k, rfl, hk⟩ := hC.exists_segment i y hy
  have ht := L.paramAt_mem hk
  have hy1 := L.point_paramAt_one (hs k) y
  by_cases hv : ∀ b c, S.node k b = .inr (.inl c) → ε ≤ |y - L.coupon c 1|
  · rw [← hy1] at hv
    exact .inl ⟨⟨_, ⟨k, _, ht, hv, 1, one_pos, rfl⟩, by rw [← hC.place k y hk]⟩, fun c => by
      rw [← hC.place k y hk]
      exact point_ne_coupon hL hκ.pos ht hv c⟩
  · push Not at hv
    obtain ⟨b, c, hbc, hlt⟩ := hv
    refine .inr ⟨c, hlt, ?_, ?_⟩
    · rw [← hC.place k y hk]
      exact hκ.legs c k b hbc _ ht (by rw [hy1]; exact hlt.le)
    · rcases L.nodes_cases k (hs k) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> cases b
      exacts [.inl (hC.lo_coupon (h.symm.trans hbc)), .inr (hC.hi_coupon (h'.symm.trans hbc)),
        .inr (hC.hi_coupon (h.symm.trans hbc)), .inl (hC.lo_coupon (h'.symm.trans hbc))]

open scoped Classical in
variable (C) in
/-- The strand of the chart along which a strand of a drawing runs. -/
def track (a : LevelStrand V) : Option (Fin C.size) :=
  if h : ∃ i, Tracks C a i then some h.choose else none

/-- The chosen strand of the chart runs along the strand of the drawing. -/
theorem tracks_of_track {a : LevelStrand V} {i : Fin C.size} (h : track C a = some i) :
    Tracks C a i := by
  unfold track at h
  split_ifs at h with h'
  exact Option.some_injective _ h ▸ h'.choose_spec

/-- A strand of the chart along that of the drawing is chosen if there is one. -/
theorem exists_track {a : LevelStrand V} (h : ∃ i, Tracks C a i) : ∃ i, track C a = some i :=
  ⟨h.choose, dif_pos h⟩

section Drawn

variable {s t : ℝ} {N : List (LevelStrand V)} {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow V)}

/-- A visible point of a strand of the chart lies on a strand of the drawing, which runs along the
same strand of the chart or along one with the same end there. -/
theorem exists_of_visible (hC : IsStrandChart L C strand)
    (hF : IsDrawnBy (figure L κ ε) s t N K) (hφ : ∀ a ∈ N, ∃ i, track C a = some i)
    {i : Fin C.size} {y : ℝ} (hy : y ∈ Icc (C.lo i) (C.hi i)) (hst : y ∈ Icc s t)
    (hv : (∃ z ∈ (figure L κ ε).1, z.1 = seen (C.place i y)) ∧ ∀ c, C.place i y ≠ L.coupon c) :
    ∃ a ∈ N, ∃ j, track C a = some j ∧ y ∈ Icc a.lo a.hi ∧
      (j = i ∨ y = C.lo j ∧ y = C.lo i ∨ y = C.hi j ∧ y = C.hi i) := by
  obtain ⟨⟨z, hz, hzi⟩, hne⟩ := hv
  have hzy : z.1.2.2 = y := by
    rw [hzi]
    exact (hC.isGraphs i).2.2 y hy
  obtain ⟨a, ha, hay, hap, -⟩ := hF.2.1 z hz (hzy ▸ hst)
  rw [hzy] at hay hap
  obtain ⟨j, hj⟩ := hφ a ha
  have hT := tracks_of_track hj
  have e : C.place j y = C.place i y :=
    seen_injective ((hT.place y hay).trans (hap.symm.trans hzi))
  refine ⟨a, ha, j, hj, hay, ?_⟩
  rcases hC.apart ⟨hT.lo_le.trans hay.1, hay.2.trans hT.le_hi⟩ hy e with h | h | h | ⟨c, h⟩
  exacts [.inl h, .inr (.inl h), .inr (.inr h), absurd (e.symm.trans h) (hne c)]

/-- Every strand of the chart that reaches into a slab runs along a strand of the drawing. -/
theorem exists_eq_of_reaches (hL : L.IsAdmissible) (hs : L.HasSlopes)
    (hC : IsStrandChart L C strand) (hκ : IsThickening L κ ε)
    (hF : IsDrawnBy (figure L κ ε) s t N K) (hst : s < t)
    (hN : ∀ a ∈ N, a.lo < a.hi ∧ s ≤ a.lo ∧ a.hi ≤ t) (hφ : ∀ a ∈ N, ∃ i, track C a = some i)
    (hK : ∀ w ∈ K, ∀ q, (w.1 q).2.2 ∈ Ioo s t) {i : Fin C.size} (hlo : C.lo i ≤ t)
    (hhi : s ≤ C.hi i) : ∃ a ∈ N, track C a = some i := by
  have hlt := hC.lo_lt_hi i
  obtain ⟨⟨n, hn, hn'⟩, m, hm, hm'⟩ := hC.exists_nodes hs i
  -- inner visible points suffice
  have inner : ∀ y ∈ Ioo (C.lo i) (C.hi i), y ∈ Icc s t →
      (∀ c, |y - L.coupon c 1| < ε → (C.lo i = L.coupon c 1 ∨ C.hi i = L.coupon c 1) → False) →
      ∃ a ∈ N, track C a = some i := fun y hy hyst hv => by
    rcases visible_or hL hs hC hκ (Ioo_subset_Icc_self hy) with h | ⟨c, h, -, h'⟩
    · obtain ⟨a, ha, j, hj, -, h | ⟨-, h⟩ | ⟨-, h⟩⟩ :=
        exists_of_visible hC hF hφ (Ioo_subset_Icc_self hy) hyst h
      exacts [⟨a, ha, h ▸ hj⟩, absurd h hy.1.ne', absurd h hy.2.ne]
    · exact (hv c h h').elim
  have far_lo : ∀ c, C.lo i = L.coupon c 1 → 2 * ε < C.hi i - L.coupon c 1 := fun c h => by
    have := hκ.far c m fun e => hlt.ne (by rw [h, ← hm, e]; rfl)
    rwa [hm, abs_of_pos (by linarith)] at this
  have far_hi : ∀ c, C.hi i = L.coupon c 1 → 2 * ε < L.coupon c 1 - C.lo i := fun c h => by
    have := hκ.far c n fun e => hlt.ne (by rw [h, ← hn, e]; rfl)
    rwa [hn, abs_of_neg (by linarith), neg_sub] at this
  have at_end : ∀ c n, L.pos n 1 = L.coupon c 1 → L.pos n = L.coupon c := fun c n h => by
    by_contra hne
    have := hκ.far c n fun e => hne (e ▸ rfl)
    rw [h, sub_self, abs_zero] at this
    linarith [hκ.pos]
  have hy₀ : max s (C.lo i) ∈ Icc (C.lo i) (C.hi i) := ⟨le_max_right _ _, max_le hhi hlt.le⟩
  have hy₁ : max s (C.lo i) ∈ Icc s t := ⟨le_max_left _ _, max_le hst.le hlo⟩
  set y := max s (C.lo i)
  rcases visible_or hL hs hC hκ hy₀ with h | ⟨c, hc, ⟨q, hq⟩, h⟩
  · obtain ⟨a, ha, j, hj, hay, h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := exists_of_visible hC hF hφ hy₀ hy₁ h
    · exact ⟨a, ha, h' ▸ hj⟩
    · have hT := tracks_of_track hj
      obtain ⟨w, hw₁, hw₂⟩ := exists_between (show y < min (min t (C.hi i)) (y + ε) from
        lt_min (lt_min (by linarith [hN a ha, hT.lo_le, hay.1]) (h₂ ▸ hlt)) (by linarith [hκ.pos]))
      simp only [lt_min_iff] at hw₂
      refine inner w ⟨h₂ ▸ hw₁, hw₂.1.2⟩ ⟨hy₁.1.trans hw₁.le, hw₂.1.1.le⟩ fun c hc hc' => ?_
      rcases hc' with hc' | hc'
      · exact h.2 c (by rw [h₂, ← hn']; exact at_end c n (hn.trans hc'))
      · have := far_hi c hc'
        rw [abs_lt] at hc
        linarith [hc.1, hw₂.2]
    · have hT := tracks_of_track hj
      obtain ⟨w, hw₁, hw₂⟩ := exists_between (show max (max s (C.lo i)) (y - ε) < y from
        max_lt (max_lt (by linarith [hN a ha, hT.le_hi, hay.2]) (h₂ ▸ hlt)) (by linarith [hκ.pos]))
      simp only [max_lt_iff] at hw₁
      refine inner w ⟨hw₁.1.2, h₂ ▸ hw₂⟩ ⟨hw₁.1.1.le, hw₂.le.trans hy₁.2⟩ fun c hc hc' => ?_
      rcases hc' with hc' | hc'
      · have := far_lo c hc'
        rw [abs_lt] at hc
        linarith [hc.2, hw₁.2]
      · exact h.2 c (by rw [h₂, ← hm']; exact at_end c m (hm.trans hc'))
  · have hcK : (κ c, labelArrow (S.label c)) ∈ K := by
      rw [← hF.2.2]
      refine ⟨⟨c, rfl⟩, q, ?_⟩
      show (κ c q).2.2 ∈ Icc s t
      rw [hq]
      show C.place i y 1 ∈ Icc s t
      rwa [(hC.isGraphs i).2.2 y hy₀]
    have h₁ := hK _ hcK ⟨(0, 0), by simp [unitSquare]⟩
    have h₂ := hK _ hcK ⟨(0, 1), by simp [unitSquare]⟩
    rw [hκ.lower c _ rfl] at h₁
    rw [hκ.upper c _ rfl] at h₂
    have := hκ.pos
    rcases h with h | h
    · have h₃ := far_lo c h
      refine inner (L.coupon c 1 + ε) ⟨by linarith, by linarith⟩ (Ioo_subset_Icc_self h₂)
        fun c' hc hc' => ?_
      rcases hc' with hc' | hc' <;> rw [abs_lt] at hc <;> linarith
    · have h₃ := far_hi c h
      refine inner (L.coupon c 1 - ε) ⟨by linarith, by linarith⟩ (Ioo_subset_Icc_self h₁)
        fun c' hc hc' => ?_
      rcases hc' with hc' | hc' <;> rw [abs_lt] at hc <;> linarith

end Drawn

end Links5.SliceWord
