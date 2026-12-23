import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockData
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Layout.Staple

/-!
# The ten arcs of a positive block

The ten arcs are staples on the ends of a positive block, deeper the wider they are among those
that are nested. The arcs `014` and `012` run in the layer `1`, the arc `123` in the layer `-1`
and the seven others in the layer `0`. Two shadows come near each other only where an upright part
of the deeper arc crosses the course of the other, and then the layers differ.

## Main definitions

* `Canon.CraneYetter.layoutStaple`: the ten staples;
* `Canon.CraneYetter.positiveArcs`: the arcs of a positive block.

## Main results

* `Canon.CraneYetter.exists_layoutMeet`: where two shadows come near each other.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The place of a strand of a finger in the row of the fingers. -/
def slotPlace (p : Fin 5 × Fin 4) : ℝ := 16 * (p.1 : ℕ) + (strandPlace p.2).1

/-- The number of a strand of a finger in the row, from the left. -/
def slotRank (p : Fin 5 × Fin 4) : ℕ := 4 * p.1 + p.2

theorem slotPlace_add_le {p q : Fin 5 × Fin 4} (h : slotRank p < slotRank q) :
    slotPlace p + 13 / 1000 ≤ slotPlace q := by
  obtain ⟨k, m⟩ := p
  obtain ⟨k', m'⟩ := q
  simp only [slotRank] at h
  rcases lt_or_ge (k : ℕ) (k' : ℕ) with c | c
  · have : ((k : ℕ) : ℝ) + 1 ≤ (k' : ℕ) := by exact_mod_cast c
    have a := abs_le.1 (abs_strandPlace_le m).1
    have b := abs_le.1 (abs_strandPlace_le m').1
    simp only [slotPlace]
    linarith
  · obtain rfl : k = k' := Fin.ext (by omega)
    simp only [slotPlace]
    fin_cases m <;> fin_cases m' <;> simp at h <;> simp [strandPlace] <;> linarith

/-- The rank of the depth of an arc. -/
def layoutRank : Fin 10 → ℕ := ![9, 6, 0, 8, 1, 2, 3, 4, 5, 7]

/-- The layer of an arc. -/
def layoutLayer : Fin 10 → ℤ := ![0, -1, 0, 0, 1, 0, 0, 0, 1, 0]

/-- Whether an arc runs to the right. -/
def layoutRight (j : Fin 10) : Bool :=
  decide (slotRank (arcEnd true j false) < slotRank (arcEnd true j true))

theorem two_le_layoutWidth (j : Fin 10) :
    2 ≤ sideSign (layoutRight j) *
      (slotPlace (arcEnd true j true) - slotPlace (arcEnd true j false)) := by
  fin_cases j <;>
    simp [layoutRight, slotRank, slotPlace, arcEnd, positiveArcEnd, strandPlace, sideSign] <;>
    norm_num

/-- The staple of an arc of a positive block. -/
def layoutStaple (j : Fin 10) : Staple where
  start := slotPlace (arcEnd true j false)
  right := layoutRight j
  width := sideSign (layoutRight j) *
    (slotPlace (arcEnd true j true) - slotPlace (arcEnd true j false))
  depth := 3 + 3 * layoutRank j
  first := (strandPlace (arcEnd true j false).2).2
  last := (strandPlace (arcEnd true j true).2).2
  layer := layoutLayer j
  two_le_width := two_le_layoutWidth j
  three_le_depth := by simp

theorem layoutStaple_start (j : Fin 10) :
    (layoutStaple j).start = slotPlace (arcEnd true j false) := rfl

theorem layoutStaple_finish (j : Fin 10) :
    (layoutStaple j).finish = slotPlace (arcEnd true j true) := by
  simp [Staple.finish, layoutStaple]
  cases layoutRight j <;> simp [sideSign]

/-! ### Where the shadows meet -/

/-- The arc with the shallower staple at a crossing. -/
def crossingShallow : Fin 10 → Fin 10 := ![1, 1, 8, 8, 7, 6, 4, 4, 4, 2]

/-- The arc with the deeper staple at a crossing. -/
def crossingDeep : Fin 10 → Fin 10 := ![3, 9, 1, 9, 8, 8, 5, 7, 3, 4]

/-- Whether the deeper arc crosses with its upright part at the last end. -/
def crossingSide : Fin 10 → Bool :=
  ![false, true, true, true, true, true, true, true, false, true]

theorem crossing_pair (c : Fin 10) :
    arcCrossing c = (crossingShallow c, crossingDeep c) ∨
      arcCrossing c = (crossingDeep c, crossingShallow c) := by
  revert c; decide

theorem layoutLayer_crossing (c : Fin 10) :
    layoutLayer (arcCrossing c).2 < layoutLayer (arcCrossing c).1 := by
  revert c; decide

theorem layoutRank_injective : Function.Injective layoutRank := by decide

theorem layoutRank_crossing (c : Fin 10) :
    layoutRank (crossingShallow c) < layoutRank (crossingDeep c) := by
  revert c; decide

theorem slotRank_end_ne (i j : Fin 10) (e e' : Bool) (h : i ≠ j) :
    slotRank (arcEnd true i e) ≠ slotRank (arcEnd true j e') := by
  revert h i j e e'; decide

/-- Only at a crossing is an end of an arc between those of a shallower one. -/
theorem exists_crossing_of_between (i j : Fin 10) (e : Bool) (h : layoutRank i < layoutRank j)
    (hb : min (slotRank (arcEnd true i false)) (slotRank (arcEnd true i true)) <
        slotRank (arcEnd true j e) ∧
      slotRank (arcEnd true j e) <
        max (slotRank (arcEnd true i false)) (slotRank (arcEnd true i true))) :
    ∃ c, crossingShallow c = i ∧ crossingDeep c = j ∧ crossingSide c = e := by
  revert hb h i j e; decide

/-- The times at which the two arcs of a crossing are over each other: the shallower on its course,
the deeper on one of its upright parts. -/
structure IsLayoutMeet (c : Fin 10) (t t' : ℝ) : Prop where
  course : t ∈ Ioo (layoutStaple (crossingShallow c)).depth
    ((layoutStaple (crossingShallow c)).depth + (layoutStaple (crossingShallow c)).width + 1 / 2)
  upright : if crossingSide c then
      (layoutStaple (crossingDeep c)).depth + (layoutStaple (crossingDeep c)).width + 1 / 2 < t' ∧
        t' ≤ (layoutStaple (crossingDeep c)).length - 1 / 2
    else 1 / 2 ≤ t' ∧ t' < (layoutStaple (crossingDeep c)).depth

theorem posX_eq_slotPlace (j : Fin 10) {t : ℝ}
    (h : t ≤ (layoutStaple j).depth ∨
      (layoutStaple j).depth + (layoutStaple j).width + 1 / 2 ≤ t) :
    ∃ e, (layoutStaple j).posX t = slotPlace (arcEnd true j e) := by
  rcases h with h | h
  · exact ⟨false, by rw [Staple.posX_of_le _ h, layoutStaple_start]⟩
  · exact ⟨true, by rw [Staple.posX_of_ge _ h, layoutStaple_finish]⟩

theorem abs_slotPlace_sub {p q : Fin 5 × Fin 4} (h : slotRank p ≠ slotRank q) :
    13 / 1000 ≤ |slotPlace p - slotPlace q| := by
  rcases h.lt_or_gt with h | h <;> have := slotPlace_add_le h
  · rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · exact le_trans (by linarith) (le_abs_self _)

theorem layoutStaple_depth_add {i j : Fin 10} (h : layoutRank i < layoutRank j) :
    (layoutStaple i).depth + 3 ≤ (layoutStaple j).depth := by
  have : (layoutRank i : ℝ) + 1 ≤ layoutRank j := by exact_mod_cast h
  simp only [layoutStaple]
  linarith

/-- Two shadows come within the width of a ribbon of each other only at a crossing. -/
theorem exists_layoutMeet {i j : Fin 10} (h : layoutRank i < layoutRank j) {t t' : ℝ}
    (hX : |(layoutStaple i).posX t - (layoutStaple j).posX t'| ≤ 12 / 1000)
    (hY : |(layoutStaple i).posY t - (layoutStaple j).posY t'| ≤ 12 / 1000) :
    ∃ c, crossingShallow c = i ∧ crossingDeep c = j ∧ IsLayoutMeet c t t' := by
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ h
  set S := layoutStaple i
  set T := layoutStaple j
  have hd : S.depth + 3 ≤ T.depth := layoutStaple_depth_add h
  obtain ⟨y1, y2⟩ := abs_le.1 hY
  have wS := S.two_le_width
  have wT := T.two_le_width
  have hl := turnLoss_mem
  have low := S.posY_ge t
  have hT : t' < T.depth ∨ T.depth + T.width + 1 / 2 < t' := by
    by_contra! c
    linarith [(T.posY_mem_band c.1 c.2).2]
  obtain ⟨e, he⟩ := posX_eq_slotPlace j (t := t') (hT.imp le_of_lt le_of_lt)
  rw [he] at hX
  have hS : t ∈ Ioo S.depth (S.depth + S.width + 1 / 2) := by
    by_contra c
    obtain ⟨e', he'⟩ := posX_eq_slotPlace i (t := t) <| by
      rcases not_and_or.1 c with c | c
      exacts [.inl (le_of_not_gt c), .inr (le_of_not_gt c)]
    rw [he'] at hX
    linarith [abs_slotPlace_sub (slotRank_end_ne i j e' e hij)]
  have hm : S.posX t ∈ uIcc (slotPlace (arcEnd true i false)) (slotPlace (arcEnd true i true)) := by
    simpa only [S, layoutStaple_start, layoutStaple_finish] using S.posX_mem t
  have hb : min (slotRank (arcEnd true i false)) (slotRank (arcEnd true i true)) <
        slotRank (arcEnd true j e) ∧
      slotRank (arcEnd true j e) <
        max (slotRank (arcEnd true i false)) (slotRank (arcEnd true i true)) := by
    obtain ⟨x1, x2⟩ := abs_le.1 hX
    rw [mem_uIcc] at hm
    constructor
    · by_contra! c
      obtain ⟨c1, c2⟩ := le_min_iff.1 c
      have a := slotPlace_add_le (c1.lt_of_ne (slotRank_end_ne j i e false hij.symm))
      have b := slotPlace_add_le (c2.lt_of_ne (slotRank_end_ne j i e true hij.symm))
      rcases hm with hm | hm <;> linarith
    · by_contra! c
      obtain ⟨c1, c2⟩ := max_le_iff.1 c
      have a := slotPlace_add_le (c1.lt_of_ne (slotRank_end_ne i j false e hij))
      have b := slotPlace_add_le (c2.lt_of_ne (slotRank_end_ne i j true e hij))
      rcases hm with hm | hm <;> linarith
  obtain ⟨c, rfl, rfl, rfl⟩ := exists_crossing_of_between i j e h hb
  refine ⟨c, rfl, rfl, hS, ?_⟩
  have high := (S.posY_mem_band hS.1.le hS.2.le).2
  have hdepth := S.three_le_depth
  have d := abs_slotPlace_sub (show slotRank (arcEnd true (crossingDeep c) false) ≠
    slotRank (arcEnd true (crossingDeep c) true) by
      generalize crossingDeep c = k; revert k; decide)
  have ep : slotPlace (arcEnd true (crossingDeep c) false) ≠
      slotPlace (arcEnd true (crossingDeep c) true) := fun e => by
    rw [e, sub_self, abs_zero] at d
    linarith
  rcases hT with hT | hT
  · have e1 := T.posX_of_le hT.le
    have e2 := T.posY_of_le hT.le
    cases hs : crossingSide c
    · simp only [Bool.false_eq_true, if_false]
      exact ⟨by linarith, hT⟩
    · rw [he, hs] at e1
      exact absurd e1.symm ep
  · have e1 := T.posX_of_ge hT.le
    have e2 := T.posY_of_ge hT.le
    cases hs : crossingSide c
    · rw [he, hs, layoutStaple_finish] at e1
      exact absurd e1 ep
    · simp only [if_true]
      exact ⟨hT, by linarith⟩

/-- At a crossing the two arcs are in their layers. -/
theorem IsLayoutMeet.posZ_eq {c : Fin 10} {t t' : ℝ} (h : IsLayoutMeet c t t') :
    (layoutStaple (crossingShallow c)).posZ t = layoutLayer (crossingShallow c) ∧
      (layoutStaple (crossingDeep c)).posZ t' = layoutLayer (crossingDeep c) := by
  set S := layoutStaple (crossingShallow c)
  set T := layoutStaple (crossingDeep c)
  obtain ⟨hl, -⟩ := turnLoss_mem
  have hS : S.length = 2 * S.depth + S.width + 2 * turnLoss := rfl
  have hT : T.length = 2 * T.depth + T.width + 2 * turnLoss := rfl
  have := S.three_le_depth
  have := T.three_le_depth
  have := T.two_le_width
  obtain ⟨⟨a, b⟩, u⟩ := h
  refine ⟨S.posZ_middle (by linarith) (by linarith), ?_⟩
  cases hs : crossingSide c <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at u <;>
    exact T.posZ_middle (by linarith [u.1, u.2]) (by linarith [u.1, u.2])

/-- The ribbons of two arcs are disjoint. -/
theorem ribbon_ne {i j : Fin 10} (h : layoutRank i < layoutRank j) {p p' : ℝ × ℂ}
    (hp : ‖p.2‖ ≤ 3 / 2) (hp' : ‖p'.2‖ ≤ 3 / 2) :
    (layoutStaple i).ribbon p ≠ (layoutStaple j).ribbon p' := fun e => by
  have bd : ∀ {a n : ℝ}, |a| ≤ 3 / 500 → |n| ≤ 1 → |a * n| ≤ 3 / 500 := fun {a n} ha hn => by
    rw [abs_mul]; exact (mul_le_mul ha hn (abs_nonneg n) (by norm_num)).trans (by norm_num)
  have e0 := congrArg (fun q : E => q 0) e
  have e1 := congrArg (fun q : E => q 1) e
  have e2 := congrArg (fun q : E => q 2) e
  simp [Staple.ribbon] at e0 e1 e2
  obtain ⟨a0, a1⟩ :=
      abs_le.1 (bd (Staple.abs_tubeRadius_mul hp) ((layoutStaple i).norm_abs_le p.1).1)
  obtain ⟨b0, b1⟩ :=
      abs_le.1 (bd (Staple.abs_tubeRadius_mul hp) ((layoutStaple i).norm_abs_le p.1).2)
  obtain ⟨c0, c1⟩ :=
    abs_le.1 (bd (Staple.abs_tubeRadius_mul hp') ((layoutStaple j).norm_abs_le p'.1).1)
  obtain ⟨d0, d1⟩ :=
    abs_le.1 (bd (Staple.abs_tubeRadius_mul hp') ((layoutStaple j).norm_abs_le p'.1).2)
  obtain ⟨c, rfl, rfl, hc⟩ := exists_layoutMeet h (t := p.1) (t' := p'.1)
    (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  rw [hc.posZ_eq.1, hc.posZ_eq.2] at e2
  have i1 := abs_le.1 ((Complex.abs_im_le_norm p.2).trans hp)
  have i2 := abs_le.1 ((Complex.abs_im_le_norm p'.2).trans hp')
  simp only [tubeRadius] at e2
  have hne := layoutLayer_crossing c
  rcases crossing_pair c with h' | h' <;> simp only [h'] at hne
  · have : (layoutLayer (crossingDeep c) : ℝ) + 1 ≤ layoutLayer (crossingShallow c) := by
      exact_mod_cast hne
    linarith
  · have : (layoutLayer (crossingShallow c) : ℝ) + 1 ≤ layoutLayer (crossingDeep c) := by
      exact_mod_cast hne
    linarith

/-- The arcs of a positive block. -/
def positiveArcs : BlockArcs where
  arc j := (layoutStaple j).curve
  endAt := arcEnd true
  bijective_endAt := bijective_arcEnd true
  contDiff_arc j := (layoutStaple j).contDiff_curve
  shadow_regular j := (layoutStaple j).shadow_regular
  arc_before j s hs := by
    have := (layoutStaple j).three_le_depth
    have ht := (layoutStaple j).time_of_nonpos hs
    simp only [Staple.curve, Staple.point, ht, Staple.posX_of_le _ (show s ≤ _ by linarith),
      Staple.posY_of_le _ (show s ≤ _ by linarith), Staple.posZ_of_nonpos _ hs]
    simp [layoutStaple, slotPlace]
  arc_after j s hs := by
    obtain ⟨hl, -⟩ := turnLoss_mem
    have hd := (layoutStaple j).three_le_depth
    have ht := (layoutStaple j).time_of_one_le hs
    have hL : (layoutStaple j).length =
        2 * (layoutStaple j).depth + (layoutStaple j).width + 2 * turnLoss := rfl
    have h1 : (layoutStaple j).depth + (layoutStaple j).width + 1 / 2 ≤
        (layoutStaple j).length + (s - 1) := by linarith
    simp only [Staple.curve, Staple.point, ht, Staple.posX_of_ge _ h1, Staple.posY_of_ge _ h1,
      Staple.posZ_of_length_le _ (show _ ≤ (layoutStaple j).length + (s - 1) by linarith),
      layoutStaple_finish]
    simp [layoutStaple, slotPlace]
  arc_mem j s hs := by
    obtain ⟨t0, t1⟩ := (layoutStaple j).time_mem hs
    simp only [Staple.curve, Staple.point, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    set t := (layoutStaple j).time s
    refine ⟨?_, ?_, ?_⟩
    · have hm := (layoutStaple j).posX_mem t
      rw [layoutStaple_start, layoutStaple_finish] at hm
      have hp : ∀ q, slotPlace q ∈ Icc (-5 : ℝ) 69 := fun q => by
        obtain ⟨a, b⟩ := abs_le.1 (abs_strandPlace_le q.2).1
        have c : ((q.1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ q.1.isLt
        have d : (0 : ℝ) ≤ ((q.1 : ℕ) : ℝ) := Nat.cast_nonneg _
        constructor <;> simp only [slotPlace] <;> linarith
      exact uIcc_subset_Icc (hp _) (hp _) hm
    · have hd : (layoutStaple j).depth ≤ 30 := by
        have : (layoutRank j : ℝ) ≤ 9 := by
          exact_mod_cast (show ∀ j, layoutRank j ≤ 9 by decide) j
        simp only [layoutStaple]
        linarith
      have hd3 := (layoutStaple j).three_le_depth
      refine ⟨by linarith [(layoutStaple j).posY_ge t], ?_⟩
      rcases le_total t (layoutStaple j).depth with h | h
      · linarith [(layoutStaple j).posY_of_le h]
      rcases le_total ((layoutStaple j).depth + (layoutStaple j).width + 1 / 2) t with h' | h'
      · linarith [(layoutStaple j).posY_of_ge h']
      · linarith [((layoutStaple j).posY_mem_band h h').2]
    · have hz := (layoutStaple j).abs_posZ_le t
      have a := (abs_strandPlace_le (arcEnd true j false).2).2
      have b := (abs_strandPlace_le (arcEnd true j true).2).2
      have c : |((layoutLayer j : ℤ) : ℝ)| ≤ 1 := by fin_cases j <;> simp [layoutLayer]
      simp only [layoutStaple] at hz
      exact abs_le.1 (le_trans hz (by linarith))
  ribbonTube_inj i j p p' hp hp' e := by
    simp only [Staple.ribbonTube_curve] at e
    rcases eq_or_ne i j with rfl | hij
    · have e0 := congrArg (fun q : E => q 0) e
      have e1 := congrArg (fun q : E => q 1) e
      have e2 := congrArg (fun q : E => q 2) e
      simp [Staple.ribbon] at e0 e1 e2
      obtain ⟨ht, hu⟩ := (layoutStaple i).shadowOffset_inj (Staple.abs_tubeRadius_mul hp)
        (Staple.abs_tubeRadius_mul hp') e0 e1
      rw [ht] at e2
      simp only [tubeRadius] at e2 hu
      exact ⟨rfl, Prod.ext ((layoutStaple i).strictMono_time.injective ht)
        (Complex.ext (by linarith) (by linarith))⟩
    · rcases (layoutRank_injective.ne hij).lt_or_gt with h | h
      · exact absurd e (ribbon_ne h (p := ((layoutStaple i).time p.1, p.2))
          (p' := ((layoutStaple j).time p'.1, p'.2)) hp hp')
      · exact absurd e.symm (ribbon_ne h (p := ((layoutStaple j).time p'.1, p'.2))
          (p' := ((layoutStaple i).time p.1, p.2)) hp' hp)
  deriv_bijective_ribbonTube j := (layoutStaple j).bijective_fderiv_ribbonTube

end Canon.CraneYetter

end
