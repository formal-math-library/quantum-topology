import Canon.Lemmas.Links5.Proofs.SliceWord.CrossingPiece
import Canon.Lemmas.Links5.Proofs.SliceWord.Squares
import Canon.Lemmas.Links5.Proofs.SliceWord.Vertices
import Canon.Lemmas.Links5.Proofs.SliceWord.Word

/-!
# Every polygonal ribbon graph in general position reads as a word

## Main statements

* `Links5.SliceWord.exists_isSliceWord`: with small squares for its coupons the figure of a layout
  in general position reads as a word.
-/

noncomputable section

open CategoryTheory Set Filter Topology

namespace Links5.SliceWord

universe u v

open Canon Canon.Skein.RibbonLevel Published5 Autonomous.WordCat
open RibbonGraphB (unitSquare)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S : Shape V (CouponColour V)} {L : Layout S}
  {κ : Fin S.numCoupons → unitSquare → ℝ × ℝ × ℝ} {ε w : ℝ} {C : Chart V}
  {strand : Fin S.numSegments → Fin C.size}

/-- Words of slabs on each other are put together, where parallel strands run through the level
between them. -/
theorem Reads.trans {r s t : ℝ} (h : Reads L κ ε C r s) (h' : Reads L κ ε C s t)
    (hs : ∀ l, IsRow C s l → ∃ a b M, a < s ∧ s < b ∧ AreParallel M a b (labels C l) ∧
      IsDrawnBy (figure L κ ε) a b M ∅) : Reads L κ ε C r t := by
  obtain ⟨l, w, m, hl, hm, hw⟩ := h
  obtain ⟨m', w', l', hm', hl', hw'⟩ := h'
  obtain rfl := hm.unique hm'
  obtain ⟨a, b, M, ha, hb, hM, hF⟩ := hs m hm
  exact ⟨l, _, l', hl, hl', .append ha hb hM hF hw hw'⟩

/-- Below a level inside the box there are squares whose width does not reach other strands. -/
theorem exists_width (C : Chart V) (L : Layout S) : ∃ w > 0, ∀ c i,
    C.place i (L.coupon c 1) 0 ≠ L.coupon c 0 →
      2 * w < |C.place i (L.coupon c 1) 0 - L.coupon c 0| := by
  obtain ⟨w, h, hw⟩ := ((eventually_all.2 fun c : Fin S.numCoupons => eventually_all.2 fun i =>
    eventually_imp_distrib_left.2 fun h : C.place i (L.coupon c 1) 0 ≠ L.coupon c 0 =>
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos
        (abs_pos.2 (sub_ne_zero.2 h)))) : ∀ᶠ w in 𝓝[>] (0 : ℝ), w < _)).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  exact ⟨w, hw, fun c i hi => by linarith [h c i hi]⟩

variable (hL : L.IsAdmissible) (hreg : L.IsRegular) (hG : IsGeneral L)
  (hC : IsStrandChart L C strand)
include hL hreg hG hC

/-- There is a height for the squares that keeps them apart from everything else. -/
theorem exists_squareHeight (hw : 0 < w) (hwi : ∀ c i,
    C.place i (L.coupon c 1) 0 ≠ L.coupon c 0 →
      2 * w < |C.place i (L.coupon c 1) 0 - L.coupon c 0|) :
    ∃ ε > 0, (∀ e ∈ insert (-1) (insert 1 {e | IsEvent L e}),
        ∀ e' ∈ insert (-1) (insert 1 {e | IsEvent L e}), e ≠ e' → 4 * ε < |e - e'|) ∧
      (∀ k, ε * |L.dir k 0 / L.dir k 1| ≤ w) ∧
      ∀ c i, L.coupon c 1 ∈ Icc (C.lo i) (C.hi i) →
        ∀ y ∈ Icc (L.coupon c 1 - ε) (L.coupon c 1 + ε),
          (C.place i (L.coupon c 1) 0 < L.coupon c 0 → C.place i y 0 < L.coupon c 0 - w) ∧
          (L.coupon c 0 < C.place i (L.coupon c 1) 0 → L.coupon c 0 + w < C.place i y 0) := by
  have hfin := ((finite_isEvent hG).insert 1).insert (-1)
  have small : ∀ {a : ℝ}, 0 < a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a := fun ha =>
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ha)
  have h₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ e ∈ insert (-1) (insert 1 {e | IsEvent L e}),
      ∀ e' ∈ insert (-1) (insert 1 {e | IsEvent L e}), e ≠ e' → 4 * ε < |e - e'| :=
    (eventually_all_finite hfin).2 fun e _ => (eventually_all_finite hfin).2 fun e' _ =>
      eventually_imp_distrib_left.2 fun h => by
        filter_upwards [small (div_pos (abs_pos.2 (sub_ne_zero.2 h)) four_pos)] with ε hε
        linarith
  have h₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k, ε * |L.dir k 0 / L.dir k 1| ≤ w :=
    eventually_all.2 fun k => by
      filter_upwards [small (div_pos hw (add_pos_of_nonneg_of_pos
        (abs_nonneg (L.dir k 0 / L.dir k 1)) one_pos)), self_mem_nhdsWithin] with ε hε h0
      rw [lt_div_iff₀ (by positivity)] at hε
      nlinarith [mem_Ioi.1 h0]
  have h₃ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c i, L.coupon c 1 ∈ Icc (C.lo i) (C.hi i) →
      ∀ y ∈ Icc (L.coupon c 1 - ε) (L.coupon c 1 + ε),
        (C.place i (L.coupon c 1) 0 < L.coupon c 0 → C.place i y 0 < L.coupon c 0 - w) ∧
        (L.coupon c 0 < C.place i (L.coupon c 1) 0 → L.coupon c 0 + w < C.place i y 0) := by
    refine eventually_all.2 fun c => eventually_all.2 fun i =>
      eventually_imp_distrib_left.2 fun hi => ?_
    by_cases hx : C.place i (L.coupon c 1) 0 = L.coupon c 0
    · exact .of_forall fun ε y _ => ⟨fun h => absurd hx h.ne, fun h => absurd hx h.ne'⟩
    have hend : ¬ (C.lo i = L.coupon c 1 ∨ C.hi i = L.coupon c 1) := fun h =>
      hx ((isPiece_height hL hreg hG hC (.inr c)).of_end i h).2
    have hnhds := Icc_mem_nhds (hi.1.lt_of_ne fun h => hend (.inl h))
      (hi.2.lt_of_ne fun h => hend (.inr h.symm))
    have hcont := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).continuousAt.comp
      ((hC.isGraphs i).2.1.continuousAt hnhds)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont w hw
    filter_upwards [small hδ] with ε hε y hy
    have h := hball (x := y) (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2])
    rw [Real.dist_eq, abs_lt] at h
    change -w < C.place i y 0 - C.place i (L.coupon c 1) 0 ∧
      C.place i y 0 - C.place i (L.coupon c 1) 0 < w at h
    have h' := hwi c i hx
    constructor <;> intro hlt
    · rw [abs_of_neg (sub_neg.2 hlt)] at h'
      linarith [h.2]
    · rw [abs_of_pos (sub_pos.2 hlt)] at h'
      linarith [h.1]
  obtain ⟨ε, ⟨h₁, h₂, h₃⟩, hε⟩ := ((h₁.and (h₂.and h₃)).and self_mem_nhdsWithin).exists
  exact ⟨ε, hε, h₁, h₂, h₃⟩

/-- The strands through a coupon are its legs. -/
theorem through_coupon (c : Fin S.numCoupons) : through C (L.coupon c 1) (L.coupon c 0) =
    {i | i ∈ legsBelow strand c ∨ i ∈ legsAbove strand c} := by
  have hs := hL.hasSlopes hreg
  ext i
  refine (mem_through_iff hL hreg hG hC (a := .inr c)).trans ⟨?_, ?_⟩
  · rintro ⟨k, b, rfl, hk⟩
    have hn : L.lowNode k = .inr (.inl c) ∨ L.highNode k = .inr (.inl c) := by
      rcases L.nodes_cases k (hs k) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> cases b
      exacts [.inl (h.symm.trans hk), .inr (h'.symm.trans hk), .inr (h.symm.trans hk),
        .inl (h'.symm.trans hk)]
    rcases hn with hn | hn
    · obtain ⟨j, rfl⟩ := (exists_leg_above_iff hL hs).2 hn
      exact .inr (List.mem_ofFn.2 ⟨j, rfl⟩)
    · obtain ⟨j, rfl⟩ := (exists_leg_below_iff hL hs).2 hn
      exact .inl (List.mem_ofFn.2 ⟨j, rfl⟩)
  · rintro (h | h) <;> obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h
    exacts [⟨_, _, rfl, S.node_segmentAtStop (.inl ⟨c, .inl j⟩)⟩,
      ⟨_, _, rfl, S.node_segmentAtStop (.inl ⟨c, .inr j⟩)⟩]

/-- A slab where one thing happens reads as a word. -/
theorem reads_of_isEvent (hκ : IsThickening L κ ε)
    (hup : ∀ c, IsUprightSquare (κ c) (L.coupon c 1 - ε) (L.coupon c 1 + ε) ∧
      ∀ q, |(κ c q).2.1 - L.coupon c 0| ≤ w ∧ (κ c q).2.2 = L.coupon c 1 + ε * (2 * q.1.2 - 1))
    (hside : ∀ c i, L.coupon c 1 ∈ Icc (C.lo i) (C.hi i) →
        ∀ y ∈ Icc (L.coupon c 1 - ε) (L.coupon c 1 + ε),
          (C.place i (L.coupon c 1) 0 < L.coupon c 0 → C.place i y 0 < L.coupon c 0 - w) ∧
          (L.coupon c 0 < C.place i (L.coupon c 1) 0 → L.coupon c 0 + w < C.place i y 0))
    {s e t : ℝ} (hse : s < e) (het : e < t) (hs : -1 ≤ s) (ht : t ≤ 1)
    (h : ∀ y ∈ Icc s t, IsEvent L y → y = e) (he : IsEvent L e)
    (hcut : ∀ b, ε < |s - L.coupon b 1| ∧ ε < |t - L.coupon b 1|) : Reads L κ ε C s t := by
  have hS := isSlab_of_isEvent hL hreg hG hC hse het hs ht h
  have hε : ∀ b, L.coupon b 1 ≠ e → ∀ y ∈ Icc s t, ε < |y - L.coupon b 1| := fun b hb y hy => by
    obtain ⟨h₁, h₂⟩ := hcut b
    rcases lt_or_ge (L.coupon b 1) s with h₃ | h₃
    · rw [abs_of_pos (sub_pos.2 h₃)] at h₁
      exact lt_abs.2 (.inl (by linarith [hy.1]))
    rcases lt_or_ge t (L.coupon b 1) with h₄ | h₄
    · rw [abs_of_neg (sub_neg.2 h₄)] at h₂
      exact lt_abs.2 (.inr (by linarith [hy.2]))
    · exact absurd (h _ ⟨h₃, h₄⟩ (.inl ⟨.inr b, rfl⟩)) hb
  rcases he with ⟨v | c, he⟩ | ⟨k, l, hkl, hx⟩
  · exact reads_of_vertex hL hreg hG hC hκ (fun c => (hup c).1) hS hε he
  · subst he
    have hN := isPiece_height hL hreg hG hC (.inr c)
    change IsPiece C (L.coupon c 1) (L.coupon c 0) (through C (L.coupon c 1) (L.coupon c 0)) at hN
    rw [through_coupon hL hreg hG hC] at hN
    obtain ⟨h₁, h₂⟩ := hcut c
    change s < L.coupon c 1 at hse
    change L.coupon c 1 < t at het
    rw [abs_of_neg (sub_neg.2 hse)] at h₁
    rw [abs_of_pos (sub_pos.2 het)] at h₂
    exact reads_of_coupon hL (hL.hasSlopes hreg) hC hκ hup hS hN hε (by linarith) (by linarith)
      (hside c)
  · exact reads_of_pair hL hreg hG hC hκ (fun c => (hup c).1) hS hε hkl hx

omit hC in
/-- **Every polygonal ribbon graph in general position reads as a word**, when small squares take
the places of its coupons. -/
theorem exists_isSliceWord : ∃ (κ : Fin S.numCoupons → unitSquare → ℝ × ℝ × ℝ) (ε : ℝ)
    (X Y : List (ribbonSig V).Label) (w : List (Slab (ribbonSig V))),
    IsThickening L κ ε ∧ IsSliceWord (figure L κ ε) (-1) 1 X w Y := by
  have hs := hL.hasSlopes hreg
  obtain ⟨C, strand, hC⟩ := exists_isStrandChart hs hL
  obtain ⟨w, hw, hwi⟩ := exists_width C L
  obtain ⟨ε, hε, hgap, hleg, hside⟩ := exists_squareHeight hL hreg hG hC hw hwi
  have hcoupon : ∀ c, L.coupon c 1 ∈ insert (-1) (insert 1 {e | IsEvent L e}) := fun c =>
    .inr (.inr (.inl ⟨.inr c, rfl⟩))
  have hfar : ∀ c n, n ≠ .inr (.inl c) → 2 * ε < |L.pos n 1 - L.coupon c 1| := fun c n hn => by
    have := hgap (L.pos n 1) ?_ (L.coupon c 1) (hcoupon c) fun h => hn ?_
    · linarith
    · obtain ⟨a, rfl⟩ | ⟨i | i, rfl⟩ := S.exists_eventNode_or_end n
      exacts [.inr (.inr (.inl ⟨a, L.height_eq a⟩)), .inl rfl, .inr (.inl rfl)]
    · obtain ⟨a, rfl⟩ | ⟨i | i, rfl⟩ := S.exists_eventNode_or_end n
      · rw [← L.height_eq] at h
        rw [hreg (a₂ := .inr c) h]
        rfl
      · exact absurd h (hL.coupon_mem c).1.ne
      · exact absurd h (hL.coupon_mem c).2.ne'
  obtain ⟨κ, hκ, hup⟩ := exists_squares hL hs hε hw hfar hleg
  have key : ∀ n t, -1 < t → t ≤ 1 → (∀ e, IsEvent L e → 2 * ε < |t - e|) →
      ({e | IsEvent L e} ∩ Iio t).ncard = n → Reads L κ ε C (-1) t := by
    have hfin := finite_isEvent hG
    have hb : ∀ b, IsEvent L (L.coupon b 1) := fun b => .inl ⟨.inr b, rfl⟩
    intro n
    induction n with
    | zero =>
      intro t h1 h2 hcut hn
      have hno : ∀ y ∈ Icc (-1) t, ¬ IsEvent L y := fun y hy he => by
        have hlt : y < t := lt_of_le_of_ne hy.2 fun h => by
          have := hcut y he
          rw [h, sub_self, abs_zero] at this
          linarith
        rw [ncard_eq_zero (hfin.inter_of_left _)] at hn
        exact hn.le ⟨he, hlt⟩
      refine reads_of_calm hs hC hκ (fun c => (hup c).1) h1
        (fun i hi => hno _ (Ioc_subset_Icc_self hi) (isEvent_lo hL hreg hC hi.1))
        (fun i hi => hno _ (Ico_subset_Icc_self hi) (isEvent_hi hL hreg hC (hi.2.trans_le h2)))
        (fun y hy => isApart_of_not_isEvent hL hreg hG hC (hno y hy)) fun b y hy => ?_
      have h3 := hcut _ (hb b)
      have h4 : t < L.coupon b 1 := by
        by_contra! h
        exact hno _ ⟨(hL.coupon_mem b).1.le, h⟩ (hb b)
      rw [abs_of_neg (sub_neg.2 h4)] at h3
      exact lt_abs.2 (.inr (by linarith [hy.2]))
    | succ n ih =>
      intro t h1 h2 hcut hn
      obtain ⟨e, ⟨he, het⟩, hmax⟩ := exists_max_image _ id (hfin.inter_of_left (Iio t))
        (nonempty_of_ncard_ne_zero (by rw [hn]; exact n.succ_ne_zero))
      have he' := he.mem_Ioo hL hs
      obtain ⟨e', ⟨hF, hlt⟩, hmax'⟩ := exists_max_image _ id
        (((hfin.insert 1).insert (-1)).inter_of_left (Iio e)) ⟨-1, .inl rfl, he'.1⟩
      have hgap' := hgap e (.inr (.inr he)) e' hF hlt.ne'
      rw [abs_of_pos (sub_pos.2 hlt)] at hgap'
      have h3 : -1 ≤ e' := hmax' (-1) ⟨.inl rfl, he'.1⟩
      have hbelow : ∀ y, IsEvent L y → y < e → y ≤ e' := fun y hy hye =>
        hmax' y ⟨.inr (.inr hy), hye⟩
      have hcut' : ∀ y, IsEvent L y → 2 * ε < |(e' + e) / 2 - y| := fun y hy => by
        rcases lt_or_ge y e with h | h
        · have := hbelow y hy h
          exact lt_abs.2 (.inl (by linarith))
        · exact lt_abs.2 (.inr (by linarith))
      have hte : ∀ y ∈ Icc ((e' + e) / 2) t, IsEvent L y → y = e := fun y hy hy' => by
        have hyt : y < t := lt_of_le_of_ne hy.2 fun h => by
          have := hcut y hy'
          rw [h, sub_self, abs_zero] at this
          linarith
        refine le_antisymm (hmax y ⟨hy', hyt⟩) (not_lt.1 fun h => ?_)
        linarith [hbelow y hy' h, hy.1]
      refine (ih ((e' + e) / 2) (by linarith) (by linarith [he'.2]) hcut' ?_).trans
        (reads_of_isEvent hL hreg hG hC hκ hup hside (by linarith) het (by linarith) h2 hte he
          fun b => ⟨by linarith [hcut' _ (hb b)], by linarith [hcut _ (hb b)]⟩) fun l hl => ?_
      · have hset : {y | IsEvent L y} ∩ Iio ((e' + e) / 2) = ({y | IsEvent L y} ∩ Iio t) \ {e} := by
          ext y
          simp only [mem_inter_iff, mem_Iio, Set.mem_sdiff, mem_singleton_iff]
          refine ⟨fun ⟨hy, h⟩ => ⟨⟨hy, ?_⟩, fun h' => ?_⟩, fun ⟨⟨hy, h⟩, hne⟩ => ⟨hy, ?_⟩⟩
          · linarith [mem_Iio.1 het, mem_Iio.1 hlt]
          · linarith [mem_Iio.1 hlt]
          · linarith [hbelow y hy (lt_of_le_of_ne (hmax y ⟨hy, h⟩) hne), mem_Iio.1 hlt]
        rw [hset, ncard_sdiff_singleton_of_mem (mem_inter he het), hn, n.add_sub_cancel]
      · have hno : ∀ y ∈ Icc ((e' + e) / 2 - ε) ((e' + e) / 2 + ε), ¬ IsEvent L y := by
          intro y hy h
          have := (hcut' y h).trans_le (abs_le.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩ : _ ≤ ε)
          linarith
        obtain ⟨-, -, hM, hF⟩ := isDrawnBy_of_calm hs hC hκ (fun c => (hup c).1)
          (s := (e' + e) / 2 - ε) (t := (e' + e) / 2 + ε) (by linarith)
          (fun i hi => hno _ (Ioc_subset_Icc_self hi) (isEvent_lo hL hreg hC (by linarith [hi.1])))
          (fun i hi => hno _ (Ico_subset_Icc_self hi)
            (isEvent_hi hL hreg hC (by linarith [hi.2, he'.2])))
          (fun y hy => isApart_of_not_isEvent hL hreg hG hC (hno y hy))
          (fun b y hy => by
            rcases lt_abs.1 (hcut' _ (hb b)) with h | h
            · exact lt_abs.2 (.inl (by linarith [hy.1]))
            · exact lt_abs.2 (.inr (by linarith [hy.2]))) (r := (e' + e) / 2)
          ⟨by linarith, by linarith⟩ hl
        exact ⟨_, _, _, by linarith, by linarith, hM, hF⟩
  obtain ⟨l, v, l', -, -, h⟩ := key _ 1 (by norm_num) le_rfl (fun e he => by
    linarith [hgap 1 (.inr (.inl rfl)) e (.inr (.inr he)) (he.mem_Ioo hL hs).2.ne']) rfl
  exact ⟨κ, ε, _, _, v, hκ, h⟩

omit hC in
/-- The word of a layout in general position is read off a drawing of it, up to isotopy. -/
theorem exists_wordIsotopic (hD : L.IsFramedLeft) :
    ∃ (κ : Fin S.numCoupons → unitSquare → ℝ × ℝ × ℝ) (ε : ℝ) (X Y : List (ribbonSig V).Label)
      (w : List (Slab (ribbonSig V))), IsThickening L κ ε ∧
      IsSliceWord (figure L κ ε) (-1) 1 X w Y ∧
      SlicedTangle.WordIsotopic (levelEnds S.bottom L.bottom) (levelEnds S.top L.top) L.word
        (w.map slice) := by
  obtain ⟨κ, ε, X, Y, w, hκ, hw⟩ := exists_isSliceWord hL hreg hG
  exact ⟨κ, ε, X, Y, w, hκ, hw, wordIsotopic_of_isSliceWord hL hreg hD
    (fun a _ _ => hG.event a) hκ hw⟩

end Links5.SliceWord
