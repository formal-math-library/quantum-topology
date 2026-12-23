import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Finger

/-!
# The effect of a slide on the complexity

When a chain of squares returns to the face of the pivot at the following edge, the circle between
the two edges can be slid over. The face is cut in two of less total badness, and no other bad
face grows.
-/

open Function

noncomputable section

namespace Canon.Floer.Heegaard.SquareMap

variable {M : SquareMap} {t e : M.Dart}

attribute [local implicit_reducible] SquareMap.slide

open scoped Classical in
/-- The dart in the place of `x` after a slide over the side of `e`. -/
def slideOld (t e x : M.Dart) : SlideDart t e :=
  if h : x ∈ M.side e then .inr (⟨x, h⟩, false) else .inl x

theorem slideOld_of_mem {x : M.Dart} (hx : x ∈ M.side e) :
    slideOld t e x = .inr (⟨x, hx⟩, false) := dif_pos hx

theorem slideOld_of_notMem {x : M.Dart} (hx : x ∉ M.side e) : slideOld t e x = .inl x :=
  dif_neg hx

section Values

variable (h : M.CanSlide t e)

theorem slide_sA_old (x : M.Dart) :
    (M.slide t e h).sA (slideOld t e x) = slideOld t e (M.sA x) := by
  by_cases hx : x ∈ M.side e <;> by_cases hx' : M.sA x ∈ M.side e <;>
    simp [slideOld, hx, hx', slide, slideSA]

theorem slide_sB_old {x : M.Dart} (hx : ¬ ∃ q, betaEnd t q = x) (h₁ : x ≠ e)
    (h₂ : x ≠ M.sB e) : (M.slide t e h).sB (slideOld t e x) = slideOld t e (M.sB x) := by
  by_cases hm : x ∈ M.side e
  · rw [slideOld_of_mem hm, slideOld_of_mem ((sB_mem_side e).2 hm)]
    simp [slide, slideSB, h₁, h₂]
  · rw [slideOld_of_notMem hm, slideOld_of_notMem (mt (sB_mem_side e).1 hm)]
    simp [slide, slideSB, extend_apply' _ _ _ hx]

theorem slide_sB_inl {x : M.Dart} (hx : ¬ ∃ q, betaEnd t q = x) :
    (M.slide t e h).sB (.inl x) = .inl (M.sB x) := by
  simp [slide, slideSB, extend_apply' _ _ _ hx]

theorem slide_sB_betaEnd (b k : Bool) :
    (M.slide t e h).sB (.inl (betaEnd t (b, k))) = .inr (slideEnd e b, k) := by
  simp [slide, slideSB, (betaEnd_injective t).extend_apply]

theorem slide_sA_inl {x : M.Dart} (hx : x ∈ M.side e) :
    (M.slide t e h).sA (.inl x) = .inr (⟨x, hx⟩, true) := by
  simp [slide, slideSA, hx]

theorem slide_sB_end {x : M.Dart} (hx : x ∈ M.side e) (b : Bool) (he : x = (slideEnd e b).1)
    (k : Bool) : (M.slide t e h).sB (.inr (⟨x, hx⟩, k)) = .inl (betaEnd t (b, k)) := by
  subst he
  cases b <;> simp [slide, slideSB, slideEnd, M.sB_ne_self]

theorem slide_fB_inl (x : M.Dart) : (M.slide t e h).fB (.inl x) = .inl (M.fB x) := rfl

theorem slide_marked_old (x : M.Dart) :
    (M.slide t e h).marked (slideOld t e x) ↔ M.marked x := by
  by_cases hx : x ∈ M.side e
  · simpa [slideOld, hx, slide, slideMarked] using h.not_marked_side x hx
  · have h₁ : x ≠ e := fun hc => hx (hc ▸ self_mem_side e)
    have h₂ : x ≠ M.sB e := fun hc => hx (hc ▸ (sB_mem_side e).2 (self_mem_side e))
    simp [slideOld, hx, slide, slideMarked, h₁, h₂]

end Values

variable {j N : ℕ}

/-- The side slid over consists of an edge of the face of `t` and edges of passable faces. -/
theorem IsChain.side_cases (h : M.IsChain (M.dist t) (M.corner t j) N)
    (hret : M.fA (M.next^[N] (M.corner t j)) = M.sA (M.corner t (j + 1))) {x : M.Dart}
    (hx : x ∈ M.side (M.sA (M.corner t j))) :
    x = M.sA (M.corner t j) ∨ x = M.corner t (j + 1) ∨ M.IsPassable (M.dist t) x := by
  set p := M.corner t j
  have hp : M.sB (M.sA p) = M.corner t (j + 1) := by
    rw [← sB_corner_succ, M.sB_sB]
  have hsucc : ∀ m < N, M.sB (M.sA (M.next^[m + 1] p)) = M.fA (M.sA (M.next^[m] p)) :=
      fun m hm => by
    rw [← sA_sB_comm (h.passable_succ hm).2.1, iterate_succ_apply', next, M.sB_sB, M.sA_fA]
  have hlast : M.fA (M.sA (M.next^[N] p)) = M.sB (M.sA p) := by
    rw [← M.sA_fA, hret, M.sA_sA, hp]
  have key : ∃ m ≤ N, x = M.sA (M.next^[m] p) ∨ x = M.sB (M.sA (M.next^[m] p)) := by
    induction hx with
    | refl => exact ⟨0, N.zero_le, Or.inl rfl⟩
    | tail _ s ih =>
      obtain ⟨m, hm, rfl | rfl⟩ := ih <;> rcases s with rfl | rfl
      · exact ⟨m, hm, Or.inr rfl⟩
      · rcases hm.lt_or_eq with hlt | rfl
        exacts [⟨m + 1, hlt, Or.inr (hsucc m hlt).symm⟩, ⟨0, Nat.zero_le _, Or.inr hlast⟩]
      · exact ⟨m, hm, Or.inl (M.sB_sB _)⟩
      · obtain - | m := m
        · exact ⟨N, le_rfl, Or.inl (by rw [iterate_zero_apply, ← hlast, M.fA_fA])⟩
        · exact ⟨m, by omega, Or.inl (by rw [hsucc m (by omega), M.fA_fA])⟩
  obtain ⟨m, hm, e | e⟩ := key <;> obtain - | m := m
  · exact Or.inl e
  · exact Or.inr (Or.inr (e ▸ (sameFace_sA _).isPassable_iff.1 (h.passable_succ (by omega))))
  · exact Or.inr (Or.inl (e.trans hp))
  · refine Or.inr (Or.inr (e ▸ (sameFace_sB _).isPassable_iff.1
      ((sameFace_sA _).isPassable_iff.1 (h.passable_succ (by omega)))))

theorem IsPivot.canSlide (ht : M.IsPivot t) (h : M.IsChain (M.dist t) (M.corner t j) N)
    (hret : M.fA (M.next^[N] (M.corner t j)) = M.sA (M.corner t (j + 1)))
    (hj : j + 1 < M.half t) : M.CanSlide t (M.sA (M.corner t j)) where
  parity_eq := by simp
  sameFace := sameFace_sA_right.2 (sameFace_corner t j)
  not_marked := ht.isBad.1
  not_marked_side x hx := by
    rcases h.side_cases hret hx with rfl | rfl | hp
    · exact fun hm => ht.isBad.1 ((sameFace_sA_right.2 (sameFace_corner t j)).marked_iff.2 hm)
    · exact fun hm => ht.isBad.1 ((sameFace_corner t (j + 1)).marked_iff.2 hm)
    · exact hp.1
  ne_beyond_beta hs := ht.dist_fB_lt.ne hs.dist_eq
  notMem_side q hx := by
    obtain ⟨b, k⟩ := q
    have hcase := h.side_cases hret hx
    cases k
    · cases b <;> rcases hcase with he | he | hp
      · simpa [betaEnd] using congrArg M.parity he
      · have := (corner_inj hj (show 0 < M.half t by omega)).1 he.symm
        omega
      · exact ht.not_isPassable_betaEnd _ hp
      · have := (corner_inj (by omega) (show M.half t - 1 < M.half t by omega)).1
          (M.sA_injective (he.symm.trans (sA_corner_last t).symm))
        omega
      · simpa [betaEnd] using congrArg M.parity he
      · exact ht.not_isPassable_betaEnd _ hp
    · have hd := (sameFace_betaEnd (t := t) b true).dist_eq
      rw [if_pos rfl] at hd
      rcases hcase with he | he | hp
      · rw [he, (sameFace_sA_right.2 (sameFace_corner t j)).dist_eq] at hd
        exact ht.dist_fB_lt.ne hd.symm
      · rw [he, (sameFace_corner t (j + 1)).dist_eq] at hd
        exact ht.dist_fB_lt.ne hd.symm
      · exact ht.not_isPassable_betaEnd _ hp

section Effect

variable (ht : M.IsPivot t) (h : M.IsChain (M.dist t) (M.corner t j) N)
  (hret : M.fA (M.next^[N] (M.corner t j)) = M.sA (M.corner t (j + 1)))
  (hj : j + 1 < M.half t) (hs : M.CanSlide t (M.sA (M.corner t j)))

/-- The map after the slide over the circle through the edge that follows edge `j`. -/
abbrev slid : SquareMap := M.slide t (M.sA (M.corner t j)) hs

/-- The dart in the place of `x` after that slide. -/
abbrev kept (x : M.Dart) : (slid hs).Dart := slideOld t (M.sA (M.corner t j)) x

theorem slid_sA_kept (x : M.Dart) : (slid hs).sA (kept hs x) = kept hs (M.sA x) := slide_sA_old hs x

theorem slid_sB_kept {x : M.Dart} (hx : ¬ ∃ q, betaEnd t q = x)
    (h₁ : x ≠ M.sA (M.corner t j)) (h₂ : x ≠ M.sB (M.sA (M.corner t j))) :
    (slid hs).sB (kept hs x) = kept hs (M.sB x) := slide_sB_old hs hx h₁ h₂

theorem sB_sA_corner (t : M.Dart) (i : ℕ) :
    M.sB (M.sA (M.corner t i)) = M.corner t (i + 1) := by
  rw [← sB_corner_succ, M.sB_sB]

include h hret in
theorem IsOutside.notMem_side {x : M.Dart} (hx : M.IsOutside t x) :
    x ∉ M.side (M.sA (M.corner t j)) := fun hm => by
  rcases h.side_cases hret hm with rfl | rfl | hp
  exacts [hx.1 (sameFace_sA_right.2 (sameFace_corner t j)), hx.1 (sameFace_corner t _), hx.2 hp]

theorem ne_sA_corner {x : M.Dart} (hx : ¬ M.SameFace t x) :
    x ≠ M.sA (M.corner t j) ∧ x ≠ M.sB (M.sA (M.corner t j)) :=
  ⟨fun e => hx (e ▸ sameFace_sA_right.2 (sameFace_corner t j)),
    fun e => hx (e ▸ sameFace_sB_right.2 (sameFace_sA_right.2 (sameFace_corner t j)))⟩

theorem sameFace_kept {x y : M.Dart} (hx : M.IsOutside t x) (hxy : M.SameFace x y) :
    (slid hs).SameFace (kept hs x) (kept hs y) := by
  refine SameFace.lift (N := slid hs) _ hxy fun z hz => ?_
  have hz' := hz.isOutside_iff.1 hx
  refine ⟨slid_sA_kept hs z ▸ sameFace_sA _, ?_⟩
  by_cases hr : ∃ q, betaEnd t q = z
  swap
  · obtain ⟨h₁, h₂⟩ := ne_sA_corner (j := j) hz'.1
    exact slid_sB_kept hs hr h₁ h₂ ▸ sameFace_sB _
  obtain ⟨⟨b, k⟩, rfl⟩ := hr
  cases k
  · exact absurd (sameFace_betaEnd b false) hz'.1
  have hend : ∀ c, (slid hs).SameFace (.inl (betaEnd t (c, true)))
      (.inl (slideEnd (M.sA (M.corner t j)) c).1) := fun c => by
    have h₁ := slide_sB_betaEnd hs c true
    have h₂ := slide_sA_inl hs (slideEnd (M.sA (M.corner t j)) c).2
    rw [← sameFace_sA_right, h₂]
    exact h₁ ▸ sameFace_sB _
  simp only [kept, sB_betaEnd, slideOld_of_notMem (hs.notMem_side _)]
  refine (hend b).trans (SameFace.trans ?_ (hend !b).symm)
  have := slide_sB_inl hs (x := (slideEnd (M.sA (M.corner t j)) b).1)
    fun ⟨q, hq⟩ => hs.notMem_side q (hq ▸ (slideEnd _ b).2)
  cases b <;> simp only [slideEnd, Bool.not_false, Bool.not_true, if_true, if_false,
    Bool.false_eq_true, M.sB_sB] at this ⊢ <;> exact this ▸ sameFace_sB _

include h hret in
theorem reach_kept {k : ℕ} {x : M.Dart} (hr : M.Reach k x) :
    k ≤ M.dist t → M.IsOutside t x → (slid hs).Reach k (kept hs x) := by
  induction hr with
  | marked hm => exact fun _ _ => .marked ((slide_marked_old hs _).2 hm)
  | @face k x y _ s ih =>
    intro hk hy
    have hxy : M.SameFace x y := Relation.ReflTransGen.single s
    have hx := hxy.isOutside_iff.2 hy
    exact (ih hk hx).of_sameFace (sameFace_kept hs hx hxy)
  | @cross k x hr ih =>
    intro hk hy
    have hx := isOutside_of_dist_lt (t := t) (hr.dist_le.trans_lt (by omega))
    have := (ih (by omega) hx).cross
    rw [kept, slideOld_of_notMem (hx.notMem_side h hret), slide_fB_inl] at this
    rwa [kept, slideOld_of_notMem (hy.notMem_side h hret)]

include h hret in
theorem dist_kept_le (hcov : M.IsCovered) {x : M.Dart} (hx : M.IsOutside t x)
    (hd : M.dist x ≤ M.dist t) : (slid hs).dist (kept hs x) ≤ M.dist x :=
  (reach_kept h hret hs (hcov.reach_dist x) hd hx).dist_le

include ht h hret in
theorem dist_kept_betaEnd_le (hcov : M.IsCovered) (b : Bool) :
    (slid hs).dist (kept hs (betaEnd t (b, false))) ≤ M.dist t := by
  have hd : M.dist (betaEnd t (b, true)) = M.dist (M.fB t) :=
    (sameFace_betaEnd b true).dist_eq
  have hlt := ht.dist_fB_lt
  have hc := (reach_kept h hret hs (hcov.reach_dist (betaEnd t (b, true))) (by omega)
    (isOutside_of_dist_lt (by omega))).cross
  have hb : M.fB (betaEnd t (b, true)) = betaEnd t (b, false) := by cases b <;> simp [betaEnd]
  rw [kept, slideOld_of_notMem (hs.notMem_side _), slide_fB_inl, hb] at hc
  rw [kept, slideOld_of_notMem (hs.notMem_side _)]
  exact hc.dist_le.trans (by omega)

/-- A face that avoids the edges of `t` and of the slide keeps its size. -/
theorem half_kept_le {x : M.Dart}
    (hx : ∀ y, M.SameFace x y → (¬ ∃ q, betaEnd t q = y) ∧ ¬ M.SameFace t y) :
    (slid hs).half (kept hs x) ≤ M.half x := by
  refine half_le_of_closed (T := kept hs '' {y | M.SameFace x y}) ?_ ⟨x, .refl _, rfl⟩
    ((Set.ncard_image_le (Set.toFinite _)).trans (ncard_face x).le)
  rintro - ⟨y, hy, rfl⟩
  obtain ⟨h₁, h₂⟩ := ne_sA_corner (j := j) (hx y hy).2
  exact ⟨⟨_, sameFace_sA_right.2 hy, (slide_sA_old hs y).symm⟩,
    ⟨_, sameFace_sB_right.2 hy, (slide_sB_old hs (hx y hy).1 h₁ h₂).symm⟩⟩

include ht in
theorem half_kept_passable_le {x : M.Dart} (hx : M.IsPassable (M.dist t) x) :
    (slid hs).half (kept hs x) ≤ 2 := by
  refine (half_kept_le hs fun y hy => ⟨?_, fun hty => ?_⟩).trans hx.2.1.le
  · rintro ⟨q, rfl⟩
    exact ht.not_isPassable_betaEnd q (hy.isPassable_iff.1 hx)
  · exact ht.not_isPassable (hty.isPassable_iff.2 (hy.isPassable_iff.1 hx))

include ht in
theorem half_kept_outside_le {x : M.Dart} (hx : M.IsOutside t x) (hd : M.dist t ≤ M.dist x) :
    (slid hs).half (kept hs x) ≤ M.half x := by
  refine half_kept_le hs fun y hy => ⟨?_, (hy.isOutside_iff.1 hx).1⟩
  rintro ⟨⟨b, k⟩, rfl⟩
  cases k
  · exact (hy.isOutside_iff.1 hx).1 (sameFace_betaEnd b false)
  · have := (sameFace_betaEnd (t := t) b true).dist_eq
    rw [if_pos rfl, hy.dist_eq] at this
    exact absurd ht.dist_fB_lt (by omega)

theorem half_slide_strip_le {x : M.Dart} (hx : x ∈ M.side (M.sA (M.corner t j)))
    (h₁ : x ≠ M.sA (M.corner t j)) (h₂ : x ≠ M.sB (M.sA (M.corner t j))) :
    (slid hs).half (.inl x) ≤ 2 := by
  have hx' := (sB_mem_side _).2 hx
  have h₃ : M.sB x ≠ M.sA (M.corner t j) := fun e => h₂ (by simp [← e])
  have h₄ : M.sB x ≠ M.sB (M.sA (M.corner t j)) := fun e => h₁ (M.sB_injective e)
  have hn : ∀ y ∈ M.side (M.sA (M.corner t j)), ¬ ∃ q, betaEnd t q = y :=
    fun y hy ⟨q, hq⟩ => hs.notMem_side q (hq ▸ hy)
  let f : Bool × Bool → (slid hs).Dart
    | (false, false) => .inl x
    | (true, false) => .inl (M.sB x)
    | (false, true) => .inr (⟨x, hx⟩, true)
    | (true, true) => .inr (⟨M.sB x, hx'⟩, true)
  refine half_le_of_range f ?_ (false, false) (by simp)
  rintro ⟨_ | _, _ | _⟩
  · exact ⟨⟨(false, true), (slide_sA_inl hs hx).symm⟩,
      ⟨(true, false), (slide_sB_inl hs (hn x hx)).symm⟩⟩
  · exact ⟨⟨(false, false), rfl⟩, ⟨(true, true), by simp [f, slid, slide, slideSB, h₁, h₂]⟩⟩
  · exact ⟨⟨(true, true), (slide_sA_inl hs hx').symm⟩,
      ⟨(false, false), by simp [f, slid, slide, slideSB, extend_apply' _ _ _ (hn _ hx')]⟩⟩
  · exact ⟨⟨(true, false), rfl⟩, ⟨(false, true), by simp [f, slid, slide, slideSB, h₃, h₄]⟩⟩

include ht hj in
theorem kept_corner_maps :
    (∀ i, i + 1 < M.half t → i ≠ j →
      (slid hs).sB (kept hs (M.sA (M.corner t i))) = kept hs (M.corner t (i + 1))) ∧
      (slid hs).sB (kept hs (M.sA (M.corner t j))) = kept hs (M.sB t) ∧
      (slid hs).sB (kept hs (M.corner t (j + 1))) = kept hs t := by
  have hside := self_mem_side (M.sA (M.corner t j))
  refine ⟨fun i hi hij => ?_, ?_, ?_⟩
  · rw [← sB_sA_corner t i]
    refine slide_sB_old hs ?_ ?_ ?_
    · rintro ⟨⟨b, k⟩, hq⟩
      cases k
      · cases b
        · simpa [betaEnd] using congrArg M.parity hq
        · have := (corner_inj (by omega) (show M.half t - 1 < M.half t by omega)).1
            (M.sA_injective (hq.symm.trans (sA_corner_last t).symm))
          omega
      · refine ht.dist_fB_lt.ne ((sameFace_betaEnd b true).dist_eq.symm.trans ?_)
        rw [hq]
        exact (sameFace_sA_right.2 (sameFace_corner t i)).dist_eq
    · exact fun e => hij ((corner_inj (by omega) (by omega)).1 (M.sA_injective e))
    · exact M.ne_of_parity (by simp)
  · rw [kept, kept, slideOld_of_mem hside, slideOld_of_notMem]
    · exact slide_sB_end hs hside false rfl false
    · exact hs.notMem_side (false, false)
  · rw [kept, kept, ← sB_sA_corner, slideOld_of_mem ((sB_mem_side _).2 hside),
      slideOld_of_notMem]
    · exact slide_sB_end hs _ true rfl false
    · exact hs.notMem_side (true, false)

include ht hj in
theorem sameFace_kept_low {i : ℕ} (hi : i ≤ j) :
    (slid hs).SameFace (kept hs (M.sB t)) (kept hs (M.corner t i)) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    refine (ih (by omega)).trans ?_
    rw [← (kept_corner_maps ht hj hs).1 i (by omega) (by omega), sameFace_sB_right,
      ← slid_sA_kept hs, sameFace_sA_right]
    exact .refl _

include ht hj in
theorem sameFace_kept_high {i : ℕ} (hji : j < i) (hi : i < M.half t) :
    (slid hs).SameFace (kept hs t) (kept hs (M.corner t i)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    obtain ⟨hB, -, hB'⟩ := kept_corner_maps ht hj hs
    rcases (show j ≤ i by omega).eq_or_lt with rfl | hlt
    · rw [← hB', sameFace_sB_left]
      exact .refl _
    refine (ih hlt (by omega)).trans ?_
    rw [← hB i (by omega) hlt.ne', sameFace_sB_right, ← slid_sA_kept hs, sameFace_sA_right]
    exact .refl _

include ht hj in
theorem half_kept_low : (slid hs).half (kept hs (M.sB t)) ≤ j + 1 := by
  obtain ⟨hB, hB₀, -⟩ := kept_corner_maps ht hj hs
  let f : Fin (j + 1) × Bool → (slid hs).Dart := fun q =>
    kept hs (if q.2 then M.sA (M.corner t q.1) else M.corner t q.1)
  refine half_le_of_range f ?_ (0, false) (by simp [mul_comm])
  rintro ⟨⟨i, hi⟩, _ | _⟩
  · refine ⟨⟨(⟨i, hi⟩, true), (slide_sA_old hs _).symm⟩, ?_⟩
    rcases i with - | i
    · exact ⟨(⟨j, by omega⟩, true), ((slid hs).sB_sB _).symm.trans (congrArg _ hB₀)⟩
    · exact ⟨(⟨i, by omega⟩, true),
        ((slid hs).sB_sB _).symm.trans (congrArg _ (hB i (by omega) (by omega)))⟩
  · refine ⟨⟨(⟨i, hi⟩, false), ?_⟩, ?_⟩
    · exact (congrArg (kept hs) (M.sA_sA _).symm).trans (slide_sA_old hs _).symm
    · rcases (show i ≤ j by omega).eq_or_lt with rfl | hlt
      · exact ⟨(⟨0, by omega⟩, false), hB₀.symm⟩
      · exact ⟨(⟨i + 1, by omega⟩, false), (hB i (by omega) hlt.ne).symm⟩

include ht hj in
theorem half_kept_high : (slid hs).half (kept hs t) ≤ M.half t - (j + 1) := by
  obtain ⟨hB, -, hB'⟩ := kept_corner_maps ht hj hs
  let f : Fin (M.half t - (j + 1)) × Bool → (slid hs).Dart := fun q =>
    kept hs (if q.2 then M.sA (M.corner t (j + 1 + q.1)) else M.corner t (j + 1 + q.1))
  have hlast : f (⟨M.half t - (j + 1) - 1, by omega⟩, true) = kept hs t := by
    simp only [f, if_true]
    rw [show j + 1 + (M.half t - (j + 1) - 1) = M.half t - 1 by omega, sA_corner_last]
  refine hlast ▸ half_le_of_range (k := M.half t - (j + 1)) f ?_
    (⟨M.half t - (j + 1) - 1, by omega⟩, true) (by simp [mul_comm])
  rintro ⟨⟨i, hi⟩, _ | _⟩
  · refine ⟨⟨(⟨i, hi⟩, true), (slide_sA_old hs _).symm⟩, ?_⟩
    rcases i with - | i
    · exact ⟨_, hlast.trans hB'.symm⟩
    · exact ⟨(⟨i, by omega⟩, true), ((slid hs).sB_sB _).symm.trans
        (congrArg _ (hB (j + 1 + i) (by omega) (by omega)))⟩
  · refine ⟨⟨(⟨i, hi⟩, false), ?_⟩, ?_⟩
    · exact (congrArg (kept hs) (M.sA_sA _).symm).trans (slide_sA_old hs _).symm
    · by_cases hil : i + 1 < M.half t - (j + 1)
      · exact ⟨(⟨i + 1, hil⟩, false), (hB (j + 1 + i) (by omega) (by omega)).symm⟩
      · refine ⟨(⟨0, by omega⟩, false), ?_⟩
        simp only [f, if_true, Bool.false_eq_true, if_false, add_zero]
        rw [show j + 1 + i = M.half t - 1 by omega, sA_corner_last, ← hB', (slid hs).sB_sB]

include ht h hret hj in
/-- A slide over the circle through the following edge lowers the complexity. -/
theorem IsPivot.complexity_slide_lt (hcov : M.IsCovered) :
    (slid hs).complexity < M.complexity := by
  let part : Bool → (slid hs).Dart := fun b => kept hs (betaEnd t (b, false))
  have hR : ∀ x, M.SameFace t x → ∃ s, (slid hs).SameFace (kept hs x) (part s) := by
    intro x hx
    obtain ⟨i, hi, rfl | rfl⟩ := exists_corner hx
    · rcases le_or_gt i j with hij | hij
      · exact ⟨false, (sameFace_kept_low ht hj hs hij).symm⟩
      · exact ⟨true, (sameFace_kept_high ht hj hs hij hi).symm⟩
    · rw [← slid_sA_kept hs]
      rcases le_or_gt i j with hij | hij
      · exact ⟨false, sameFace_sA_left.2 (sameFace_kept_low ht hj hs hij).symm⟩
      · exact ⟨true, sameFace_sA_left.2 (sameFace_kept_high ht hj hs hij hi).symm⟩
  have hred : ∀ z, (slid hs).IsBad z → ∃ x, (slid hs).SameFace z (kept hs x) := by
    intro z hz
    have hinl : ∀ x, x ∈ M.side (M.sA (M.corner t j)) → (slid hs).IsBad (.inl x) →
        ∃ y, (slid hs).SameFace (.inl x) (kept hs y) := by
      intro x hx hb
      by_cases he : ∃ b, x = (slideEnd (M.sA (M.corner t j)) b).1
      · obtain ⟨b, he⟩ := he
        refine ⟨betaEnd t (b, true), ?_⟩
        rw [kept, slideOld_of_notMem (hs.notMem_side _), ← sameFace_sA_left, slide_sA_inl hs hx]
        exact slide_sB_end hs hx b he true ▸ sameFace_sB _
      · push Not at he
        exact absurd hb.2 (half_slide_strip_le hs hx (by simpa [slideEnd] using he false)
          (by simpa [slideEnd] using he true)).not_gt
    rcases z with x | ⟨⟨x, hx⟩, _ | _⟩
    · by_cases hx : x ∈ M.side (M.sA (M.corner t j))
      · exact hinl x hx hz
      · exact ⟨x, by rw [kept, slideOld_of_notMem hx]; exact .refl _⟩
    · exact ⟨x, by rw [kept, slideOld_of_mem hx]; exact .refl _⟩
    · have hzx : (slid hs).SameFace (.inr (⟨x, hx⟩, true)) (.inl x) := sameFace_sA _
      obtain ⟨y, hy⟩ := hinl x hx (hzx.isBad_iff.1 hz)
      exact ⟨y, hzx.trans hy⟩
  have key : ∀ x, (slid hs).IsBad (kept hs x) → (slid hs).dist (kept hs x) ≤ M.dist t ∧
      ((slid hs).dist (kept hs x) = M.dist t → (∃ s, (slid hs).SameFace (kept hs x) (part s)) ∨
        ∃ y, ¬ M.SameFace t y ∧ M.IsBad y ∧ M.dist y = M.dist t ∧
          ∀ w, M.SameFace y w → (slid hs).SameFace (kept hs x) (kept hs w)) := by
    intro x hb
    by_cases hx : M.SameFace t x
    · obtain ⟨s, hs'⟩ := hR x hx
      refine ⟨?_, fun _ => Or.inl ⟨s, hs'⟩⟩
      rw [← hs'.dist_eq]
      exact dist_kept_betaEnd_le ht h hret hs hcov s
    by_cases hpass : M.IsPassable (M.dist t) x
    · exact absurd hb.2 (half_kept_passable_le ht hs hpass).not_gt
    have hout : M.IsOutside t x := ⟨hx, hpass⟩
    by_cases hbad : M.IsBad x
    · have hdx := ht.dist_le x hbad
      have hle := dist_kept_le h hret hs hcov hout hdx
      exact ⟨hle.trans hdx, fun he => Or.inr ⟨x, hx, hbad, le_antisymm hdx (he ▸ hle),
        fun w hw => sameFace_kept hs hout hw⟩⟩
    have hum : ¬ M.marked x := fun hm => hb.1 ((slide_marked_old hs x).2 hm)
    have hlt : M.dist x < M.dist t := by
      by_contra hge
      have h₁ := half_kept_outside_le ht hs hout (not_lt.1 hge)
      have h₂ : M.half x ≤ 2 := not_lt.1 fun h₂ => hbad ⟨hum, h₂⟩
      have := hb.2
      omega
    have hle := dist_kept_le h hret hs hcov hout hlt.le
    exact ⟨hle.trans hlt.le, fun he => absurd he (hle.trans_lt hlt).ne⟩
  refine ht.complexity_lt t part (kept hs) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨x, hx⟩ := hred z hz
    rw [← hx.dist_eq]
    exact (key x (hx.isBad_iff.1 hz)).1
  · intro z hz hzd
    obtain ⟨x, hx⟩ := hred z hz
    rcases (key x (hx.isBad_iff.1 hz)).2 (hx.dist_eq.trans hzd) with
      ⟨s, hs'⟩ | ⟨y, h₁, h₂, h₃, h₄⟩
    exacts [Or.inl ⟨s, hx.trans hs'⟩, Or.inr ⟨y, h₁, h₂, h₃, fun w hw => hx.trans (h₄ w hw)⟩]
  · intro x hx hb hd
    have h₁ : (slid hs).badness (kept hs x) ≤ M.badness x :=
      Nat.sub_le_sub_right (half_kept_outside_le ht hs (.of_bad hx hb) hd.ge) 2
    exact ⟨h₁.trans (Nat.le_succ _), fun _ => h₁⟩
  · have h₁ := half_kept_low ht hj hs
    have h₂ := half_kept_high ht hj hs
    have := ht.isBad.2
    simp only [badness, part, betaEnd]
    omega

end Effect

end Canon.Floer.Heegaard.SquareMap

end
