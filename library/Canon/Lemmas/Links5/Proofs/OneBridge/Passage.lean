/-
A point of a circle that passes along a chord over the points of an arc.
-/
import Canon.Lemmas.Links5.Proofs.OneBridge.Loop
import Canon.Lemmas.Braid.ConfLoop.HolonomyCompare

/-!
# A point that passes along a chord over the points of an arc

The points of a loop lie on the lower arc of the circle, at equal steps.  During the last two
thirds of the turn the point in the slot `b` goes along the chord to the outermost place, and each
of the `b` points outside it moves in by one step.  The holonomy is the product of the first `b`
generators in decreasing order.

## Main definitions

* `Links5.passRadius`, `Links5.passHeight`: the loop.

## Main results

* `Links5.eq_descendingSegment`: its holonomy.
-/

open Set Real Braid Braid.ClosedBraid

namespace Links5

variable {m : ℕ}

/-- The word of a passage over `b` points is a word of the product of the first `b` generators in
decreasing order. -/
theorem mk_passage_word {b : ℕ} {W : List (Fin (m + 1 - 1) × Bool)}
    (hb : b ≤ m) (hW : W.map (fun l => ((l.1 : ℕ), l.2)) =
      (List.range b).map (fun c => (b - 1 - c, true))) :
    BraidGroup.mk (m + 1) (FreeGroup.mk W) = descendingSegment (m + 1) 0 b := by
  have h1 : W = (W.map Prod.fst).map fun i => (i, true) := by
    rw [List.map_map]
    refine (List.map_id W).symm.trans (List.map_congr_left fun l hl => ?_)
    have h2 : ((l.1 : ℕ), l.2) ∈ W.map (fun l => ((l.1 : ℕ), l.2)) := List.mem_map_of_mem hl
    rw [hW, List.mem_map] at h2
    obtain ⟨c, -, hc⟩ := h2
    exact Prod.ext rfl (congrArg Prod.snd hc).symm
  have h3 : (W.map Prod.fst).map Fin.val = (List.range' 0 b).reverse := by
    have h4 := congrArg (List.map Prod.fst) hW
    rw [List.map_map, List.map_map] at h4
    rw [List.map_map]
    refine h4.trans (List.ext_getElem (by simp) fun i h1 h2 => ?_)
    simp
  rw [h1, mk_map_true_eq_prod, descendingSegment_eq_prod_range' (by simpa using hb), Nat.sub_zero,
    ← h3]
  simp only [List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  simp

/-! ### The places -/

/-- The angle of the place `x`, at the `m + 1`-th part of a turn from the next place. -/
noncomputable def placeAngle (m : ℕ) (x : ℝ) : ℝ := (2 * π * x + π) / (m + 1 : ℕ)

/-- The parameter of the circle that has all places on its lower arc. -/
noncomputable def placeParam (m : ℕ) : ℝ := trackParam (torusWidth (m + 1))

/-- The parameter is one of the circles around the core of the torus. -/
theorem placeParam_mem (m : ℕ) : placeParam m ∈ Ico (0 : ℝ) 1 :=
  ⟨trackParam_nonneg (torusWidth_pos m.succ_pos).le (torusWidth_le m.succ_pos),
    trackParam_lt_one (torusWidth_pos m.succ_pos) (torusWidth_le m.succ_pos)⟩

/-- The places lie on the lower arc. -/
theorem placeAngle_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ m) :
    placeAngle m x ∈ Ioo (torusWidth (m + 1)) (2 * π - torusWidth (m + 1)) := by
  have hπ := pi_pos
  have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hw := torusWidth_pos m.succ_pos
  have h2 := two_mul_torusWidth m.succ_pos
  have e1 : π / (m + 1 : ℕ) ≤ placeAngle m x := (div_le_div_iff_of_pos_right hm).2 (by
    have := mul_nonneg hπ.le h0
    linarith)
  have e2 : placeAngle m x ≤ 2 * π - π / (m + 1 : ℕ) := by
    rw [placeAngle, le_sub_iff_add_le, ← add_div, div_le_iff₀ hm]
    push_cast
    nlinarith
  constructor <;> linarith

/-- The distance from the axis falls with the place. -/
theorem trackRadius_place_lt {x y : ℝ} (h0 : 0 ≤ x) (h : x < y) (h1 : y ≤ m) :
    trackRadius (placeParam m) (placeAngle m y) < trackRadius (placeParam m) (placeAngle m x) := by
  have hδ0 := torusWidth_pos m.succ_pos
  have hδ2 := torusWidth_le m.succ_pos
  refine strictAntiOn_trackRadius (placeParam_mem m).1 (placeParam_mem m).2 hδ0
    (by linarith [pi_pos]) (two_mul_trackParam hδ0.le hδ2)
    (Ioo_subset_Icc_self (placeAngle_mem h0 (h.le.trans h1)))
    (Ioo_subset_Icc_self (placeAngle_mem (h0.trans h.le) h1)) ?_
  have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  exact (div_lt_div_iff_of_pos_right hm).2 (by nlinarith [pi_pos])

/-- The places have negative heights. -/
theorem trackHeight_place_neg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ m) :
    trackHeight (placeParam m) (placeAngle m x) < 0 :=
  trackHeight_neg (placeParam_mem m).1 (placeParam_mem m).2 (torusWidth_pos m.succ_pos).le
    (two_mul_trackParam (torusWidth_pos m.succ_pos).le (torusWidth_le m.succ_pos))
    (placeAngle_mem h0 h1).1 (placeAngle_mem h0 h1).2

/-! ### The passage -/

/-- The place of a point other than `b`: those outside `b` move in by one step. -/
noncomputable def restPlace (b k : Fin (m + 1)) (t : ℝ) : ℝ := k + if k < b then t else 0

/-- The distances from the axis during the passage of the point `b`. -/
noncomputable def passRadius (b k : Fin (m + 1)) (θ : ℝ) : ℝ :=
  if k = b then (1 - chordPart θ) * trackRadius (placeParam m) (placeAngle m b) +
    chordPart θ * trackRadius (placeParam m) (placeAngle m 0)
  else trackRadius (placeParam m) (placeAngle m (restPlace b k (chordPart θ)))

/-- The heights during the passage of the point `b`. -/
noncomputable def passHeight (b k : Fin (m + 1)) (θ : ℝ) : ℝ :=
  if k = b then (1 - chordPart θ) * trackHeight (placeParam m) (placeAngle m b) +
    chordPart θ * trackHeight (placeParam m) (placeAngle m 0)
  else trackHeight (placeParam m) (placeAngle m (restPlace b k (chordPart θ)))

variable {b k k' : Fin (m + 1)} {t : ℝ}

/-- The places stay between the outermost and the innermost one. -/
theorem restPlace_mem (b k : Fin (m + 1)) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ restPlace b k t ∧ restPlace b k t ≤ m := by
  have hb : ((b : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 b.isLt
  have hkm : ((k : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  unfold restPlace
  split_ifs with h
  · have : ((k : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast h
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact ⟨by linarith, by linarith⟩

/-- The other points keep their order. -/
theorem restPlace_lt (hk' : k' ≠ b) (h : k < k') (ht : t ∈ Icc (0 : ℝ) 1) :
    restPlace b k t < restPlace b k' t := by
  have h' : ((k : ℕ) : ℝ) < (k' : ℕ) := by exact_mod_cast h
  unfold restPlace
  split_ifs with h1 h2 h2
  · linarith
  · have : ((k : ℕ) : ℝ) + 2 ≤ (k' : ℕ) := by
      have h3 : (b : ℕ) < k' := lt_of_le_of_ne (not_lt.1 h2) (Fin.val_ne_of_ne hk'.symm)
      have h4 : (k : ℕ) < b := h1
      exact_mod_cast (by omega : (k : ℕ) + 2 ≤ k')
    linarith [ht.2]
  · exact absurd (h.trans h2) h1
  · linarith

/-- The distances from the axis change continuously. -/
theorem continuous_passRadius (b k : Fin (m + 1)) : Continuous (passRadius b k) := by
  have h : Continuous (trackRadius (placeParam m)) :=
    (contDiff_trackRadius contDiff_const contDiff_id (fun _ => (placeParam_mem m).1)
      fun _ => (placeParam_mem m).2).continuous
  have hc := continuous_chordPart
  unfold passRadius
  split_ifs
  · fun_prop
  · refine h.comp ?_
    unfold placeAngle restPlace
    split_ifs <;> fun_prop

/-- The radius and the slot of a point other than `b`. -/
theorem passRadius_lt (hk : k ≠ b) (hk' : k' ≠ b) (h : k < k') (θ : ℝ) :
    passRadius b k' θ < passRadius b k θ := by
  rw [passRadius, passRadius, if_neg hk, if_neg hk']
  exact trackRadius_place_lt (restPlace_mem b k (chordPart_mem θ)).1
    (restPlace_lt hk' h (chordPart_mem θ)) (restPlace_mem b k' (chordPart_mem θ)).2

/-- Where another point is as far from the axis as `b`, it is lower. -/
theorem passHeight_lt (hk : k ≠ b) {θ : ℝ} (h : passRadius b k θ = passRadius b b θ) :
    passHeight b k θ < passHeight b b θ := by
  have ht := chordPart_mem θ
  have hm := restPlace_mem b k ht
  have hb : ((b : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 b.isLt
  have hb0 : (0 : ℝ) ≤ (b : ℕ) := Nat.cast_nonneg _
  have ha := placeParam_mem m
  have hneg := trackHeight_place_neg hm.1 hm.2
  have c₁ := track_circle ha.1 ha.2 (placeAngle m (restPlace b k (chordPart θ)))
  have c₂ := track_circle ha.1 ha.2 (placeAngle m b)
  have c₃ := track_circle ha.1 ha.2 (placeAngle m 0)
  rw [passRadius, passRadius, if_neg hk, if_pos rfl] at h
  rw [passHeight, passHeight, if_neg hk, if_pos rfl]
  set t := chordPart θ with htd
  set x := restPlace b k t with hx
  refine lt_of_le_of_ne ?_ fun he => ?_
  · by_contra! hlt
    have key : 0 ≤ (1 - t) * t * ((trackRadius (placeParam m) (placeAngle m b) -
        trackRadius (placeParam m) (placeAngle m 0)) ^ 2 +
        (trackHeight (placeParam m) (placeAngle m b) -
          trackHeight (placeParam m) (placeAngle m 0)) ^ 2) :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 ht.2) ht.1) (by positivity)
    rw [h] at c₁
    have h1 := mul_pos_of_neg_of_neg (sub_neg.2 hlt) (add_neg (hlt.trans hneg) hneg)
    refine lt_irrefl (0 : ℝ) ?_
    linear_combination h1 + key + (1 - t) * c₂ + t * c₃ - c₁
  · have hinj : ∀ {y : ℝ}, 0 ≤ y → y ≤ m → trackRadius (placeParam m) (placeAngle m x) =
        trackRadius (placeParam m) (placeAngle m y) → x = y := fun {y} h0 h1 h => by
      rcases lt_trichotomy x y with h2 | h2 | h2
      · exact absurd h (trackRadius_place_lt hm.1 h2 h1).ne'
      · exact h2
      · exact absurd h (trackRadius_place_lt h0 h2 hm.2).ne
    rcases eq_of_chord c₂ c₃ c₁ h.symm he.symm with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · have h3 := hinj hb0 hb h2
      rw [hx, restPlace] at h3
      split_ifs at h3 with h4
      · have h5 : ((k : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast h4
        exact h1 (by linarith [ht.2])
      · exact hk (Fin.ext (by simpa using h3))
    · have h3 := hinj le_rfl (hb0.trans hb) h2
      rw [hx, restPlace, h1] at h3
      split_ifs at h3 with h4
      · have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
        linarith
      · have h5 : (b : ℕ) < k := lt_of_le_of_ne (not_lt.1 h4) (Fin.val_ne_of_ne hk.symm)
        have h6 : ((k : ℕ) : ℝ) = 0 := by simpa using h3
        have h7 : (k : ℕ) = 0 := by exact_mod_cast h6
        omega

/-- **The holonomy of the passage** is the product of the first `b` generators in decreasing
order. -/
theorem eq_descendingSegment {g : BraidGroup (m + 1)}
    (hg : Holonomy (passRadius b) (passHeight b) (2 * π / 3) (2 * π) g) :
    g = descendingSegment (m + 1) 0 b := by
  have hπ := pi_pos
  have hlt : 2 * π / 3 < 2 * π := by linarith
  have hb : ((b : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 b.isLt
  have hstart : ∀ k, passRadius b k (2 * π / 3) = trackRadius (placeParam m) (placeAngle m k) :=
    fun k => by
      rw [passRadius, chordPart_of_le le_rfl]
      split_ifs with h
      · simp [h]
      · simp [restPlace]
  have hfall : ∀ {k k' : Fin (m + 1)}, k < k' →
      passRadius b k' (2 * π / 3) < passRadius b k (2 * π / 3) := fun {k k'} h => by
    rw [hstart, hstart]
    exact trackRadius_place_lt (Nat.cast_nonneg _) (by exact_mod_cast h)
      (by exact_mod_cast Nat.lt_succ_iff.1 k'.isLt)
  rcases Nat.eq_zero_or_pos (b : ℕ) with h0 | h0
  · -- the point does not move
    rw [h0, descendingSegment_of_le le_rfl]
    have hb0 : b = 0 := Fin.ext h0
    have hconst : ∀ k θ, passRadius b k θ = passRadius b k (2 * π / 3) := fun k θ => by
      rw [hstart, passRadius]
      split_ifs with h
      · rw [h, hb0]
        simp only [Fin.val_zero, Nat.cast_zero]
        ring
      · simp [restPlace, hb0]
    refine hg.unique (Holonomy.of_ne _ hlt.le (fun k => (continuous_passRadius b k).continuousOn)
      fun θ _ k k' hk => ?_)
    rw [hconst k θ, hconst k' θ]
    rcases lt_or_gt_of_ne hk with h | h
    · exact (hfall h).ne'
    · exact (hfall h).ne
  · have hend : trackRadius (placeParam m) (placeAngle m b) <
        trackRadius (placeParam m) (placeAngle m 0) :=
      trackRadius_place_lt le_rfl (by exact_mod_cast h0) hb
    have hpart : StrictMonoOn chordPart (Icc (2 * π / 3) (2 * π)) := fun x hx y hy hxy => by
      rw [chordPart_of_ge hx.1 hx.2, chordPart_of_ge hy.1 hy.2,
        div_lt_div_iff_of_pos_right (by positivity)]
      linarith
    obtain ⟨W, hW, hread⟩ := exists_readsOn_of_pass_over (N := m + 1) (r := passRadius b)
      (z := fun k _ => if k = b then 1 else 0) b (β := 2 * π) (continuous_passRadius b)
      (fun k hk => by
        rw [passRadius, passRadius, if_neg hk, if_pos rfl, chordPart_two_pi, sub_self, zero_mul,
          zero_add, one_mul]
        have hm := restPlace_mem b k ⟨zero_le_one, le_refl (1 : ℝ)⟩
        refine trackRadius_place_lt le_rfl (hm.1.lt_of_ne fun h => ?_) hm.2
        rw [restPlace] at h
        split_ifs at h with h1
        · have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
          linarith
        · have h5 : (b : ℕ) ≤ k := not_lt.1 h1
          have h6 : ((k : ℕ) : ℝ) = 0 := by simpa using h.symm
          have h7 : (k : ℕ) = 0 := by exact_mod_cast h6
          omega)
      (b : ℕ) (2 * π / 3) (Equiv.refl _) hlt rfl (fun k k' h => hfall h)
      (fun θ _ k k' hk hk' h => by
        rcases lt_trichotomy k k' with h1 | h1 | h1
        · exact absurd h (hfall h1).not_gt
        · exact absurd h (h1 ▸ lt_irrefl _)
        · exact passRadius_lt hk' hk h1 θ)
      (fun k hk x hx y hy hxy => by
        have ht := hpart hx hy hxy
        have h1 : passRadius b b x < passRadius b b y := by
          rw [passRadius, passRadius, if_pos rfl, if_pos rfl]
          nlinarith
        have h2 : passRadius b k y ≤ passRadius b k x := by
          rw [passRadius, passRadius, if_neg hk, if_neg hk]
          have hle : restPlace b k (chordPart x) ≤ restPlace b k (chordPart y) := by
            unfold restPlace
            split_ifs <;> linarith
          rcases hle.eq_or_lt with h | h
          · rw [h]
          · exact (trackRadius_place_lt (restPlace_mem b k (chordPart_mem x)).1 h
              (restPlace_mem b k (chordPart_mem y)).2).le
        show passRadius b b x - passRadius b k x < passRadius b b y - passRadius b k y
        linarith)
      (fun _ _ k hk => by rw [if_neg hk, if_pos rfl]; exact zero_lt_one)
    rw [← mk_passage_word (Nat.lt_succ_iff.1 b.isLt) hW]
    refine hg.eq_of_tie (continuous_passRadius b) hread.holonomy fun k k' hk θ _ h => ?_
    by_cases hkb : k = b
    · subst hkb
      rw [if_pos rfl, if_neg hk.symm]
      have := passHeight_lt hk.symm h.symm
      linarith
    · by_cases hkb' : k' = b
      · subst hkb'
        rw [if_pos rfl, if_neg hk]
        have := passHeight_lt hk h
        linarith
      · rcases lt_or_gt_of_ne hk with h1 | h1
        · exact absurd h (passRadius_lt hkb hkb' h1 θ).ne'
        · exact absurd h (passRadius_lt hkb' hkb h1 θ).ne

end Links5
