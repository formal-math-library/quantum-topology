/-
A piece with a straight cut is the square with a wall.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Bent
import Canon.Lemmas.BordismPresentation.StringNet.Value.Crossing
import Canon.Lemmas.BordismPresentation.StringNet.Value.Ends
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Cone
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Radial

/-!
# A piece with a cut as the square with a wall

A line through a convex piece cuts it into two sides. The piece is the image of the square under an
orientation-preserving homeomorphism that carries a vertical wall to the line: a radial map with
centre on the wall carries the ends of the wall and the legs to their places, a move of the points
of the verticals corrects the heights on the wall, and cones over the boundary values of the two
halves make the map linear on the segments from one point on either side.

## Main results

* `Links5.StringNet.exists_wallMap`: a map of the square that carries the wall to the line.
* `Links5.StringNet.exists_cutMap`: such a map with points of the wall and of the bottom side in
  given places, a cone on either side.
-/

open Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (Leg)
open BordismPresentation.StringNets (IsPiece IsCcwList Ccw IsCutLegs IsMarkedLine lowerSide
  upperSide cross ccw_of_cross exists_markedLine isCompact_unitSquare isPiece_unitSquare
  re_conj_mul_combo cross_pos_iff mem_frontier_inter_lowerSide mem_frontier_inter_upperSide
  mem_segment_iff_exists)
open Canon.StringNet (unitSquare)

universe u

/-! ### A vertical wall in the square -/

section Wall

variable {c : ℝ}

/-- The sides of a box of height one are on its frontier. -/
theorem mem_frontier_sides {a b : ℝ} {z : ℂ} (hz : z ∈ Icc a b ×ℂ Icc (0 : ℝ) 1)
    (h : z.re = a ∨ z.re = b ∨ z.im = 0 ∨ z.im = 1) : z ∈ frontier (Icc a b ×ℂ Icc (0 : ℝ) 1) := by
  refine ⟨subset_closure hz, fun hi => ?_⟩
  rw [Complex.interior_reProdIm, interior_Icc, interior_Icc] at hi
  rcases h with h | h | h | h
  exacts [hi.1.1.ne' h, hi.1.2.ne h, hi.2.1.ne' h, hi.2.2.ne h]

/-- The vertical at `c` with its ends. -/
theorem isMarkedLine_wall (hc : c ∈ Ioo (0 : ℝ) 1) :
    IsMarkedLine unitSquare 1 c ⟨c, 1 / 2⟩ ⟨c, 1⟩ ⟨c, 0⟩ := by
  refine ⟨one_ne_zero, ?_, ?_, mem_frontier_sides ⟨Ioo_subset_Icc_self hc, ?_⟩ (by simp),
    mem_frontier_sides ⟨Ioo_subset_Icc_self hc, ?_⟩ (by simp), ?_, ?_, ?_, ?_⟩
  · rw [unitSquare, Complex.interior_reProdIm, interior_Icc]
    exact ⟨hc, by norm_num, by norm_num⟩
  all_goals norm_num [Complex.mul_re, Complex.mul_im]

/-- The upper end of the wall and the points of the bottom side are counterclockwise. -/
theorem isCcwList_wall {l : List ℂ} (h0 : ∀ z ∈ l, z.im = 0)
    (hl : l.Pairwise fun z w => z.re < w.re) : IsCcwList ⟨c, 1 / 2⟩ id ((⟨c, 1⟩ : ℂ) :: l) := by
  refine IsCcwList.of_pairwise (hl.imp_of_mem fun {z w} hz hw h => ?_)
  have hz0 := h0 z hz
  have hw0 := h0 w hw
  have h1 : 0 < cross (z - ⟨c, 1 / 2⟩) (w - ⟨c, 1 / 2⟩) := by
    simp only [cross, Complex.sub_re, Complex.sub_im, hz0, hw0]
    linarith
  rcases lt_or_ge z.re c with hzc | hzc
  · refine ccw_of_cross ?_ h1
    simp only [cross, Complex.sub_re, Complex.sub_im, hz0, id]
    linarith
  · refine .inr (.inl ⟨h1, ?_⟩)
    simp only [cross, Complex.sub_re, Complex.sub_im, hw0, id]
    linarith

/-- The positions with the ends of the interval. -/
def wallKnots (k : ℕ) (y : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = k + 1 then 1 else y (j - 1)

/-- They increase. -/
theorem wallKnots_lt {k : ℕ} {y : ℕ → ℝ} (hy : IsRow k y) {j : ℕ} (hj : j < k + 1) :
    wallKnots k y j < wallKnots k y (j + 1) := by
  unfold wallKnots
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · simpa [hk.ne'] using (hy.1 0 hk).1
  · rw [if_neg h0.ne', if_neg hj.ne, if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
    split_ifs with h
    · exact (hy.1 _ (by omega)).2
    · exact hy.2 _ _ (by omega) (by omega)

/-- Points of the verticals are moved to given places, at all verticals alike. -/
theorem exists_verticalShift {k : ℕ} {y y' : ℕ → ℝ} (hy : IsRow k y) (hy' : IsRow k y') :
    ∃ T : ℂ → ℂ, IsPlateMap T unitSquare unitSquare ∧ (∀ z, (T z).re = z.re) ∧
      (∀ x, T ⟨x, 0⟩ = ⟨x, 0⟩) ∧ ∀ i < k, ∀ x, T ⟨x, y i⟩ = ⟨x, y' i⟩ := by
  have h : Canon.IsKnotPair (k + 1) (fun j (_ : ℝ) => wallKnots k y j)
      fun j _ => wallKnots k y' j :=
    ⟨fun _ _ => continuous_const, fun _ _ => continuous_const, fun _ => by simp [wallKnots],
      fun _ => by simp [wallKnots], fun j hj _ => .inl ⟨wallKnots_lt hy hj, wallKnots_lt hy' hj⟩⟩
  refine ⟨fun z => ⟨z.re, Canon.knotShift (k + 1) _ _ z.re z.im⟩, ⟨?_, ?_, ?_, fun z _ =>
    Canon.IsKnotPair.isPlaneOrientationPreservingAt_shiftIm h z⟩, fun _ => rfl, fun x => ?_,
    fun i hi x => ?_⟩
  · have := h.continuous_knotShift
    exact (Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk
      (this.comp (Complex.continuous_re.prodMk Complex.continuous_im)))).continuousOn
  · intro z _ w _ e
    obtain ⟨h1, h2⟩ := Complex.ext_iff.1 e
    simp only at h1 h2
    rw [h1] at h2
    exact Complex.ext h1 ((h.knotShift_strictMono _).injective h2)
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨hz.1, (h.knotShift_image z.re).subset ⟨z.im, hz.2, rfl⟩⟩
    · obtain ⟨v, hv, e⟩ := (h.knotShift_image z.re).symm.subset hz.2
      exact ⟨⟨z.re, v⟩, ⟨hz.1, hv⟩, Complex.ext rfl e⟩
  · have := h.knotShift_knot x (Nat.zero_le _)
    simpa [wallKnots] using this
  · have := h.knotShift_knot x (j := i + 1) (by omega)
    simpa [wallKnots, hi.ne] using this

end Wall

section Cut

variable {Q : Set ℂ} {n : ℂ} {b' : ℝ} {C : Type u} {V X W : List (Leg C)} {c : ℝ} {y b : ℕ → ℝ}

/-- The legs of a piece with a cut at given points of the bottom side, the cut at a wall. -/
theorem exists_wallMap (hQ : IsPiece Q) (hc : IsCutLegs Q n b' V X W)
    (hfr : ∀ x ∈ V ++ W, x.point ∈ frontier Q) (hnd : ((V ++ W).map Leg.point).Nodup)
    (hl : ∃ m ∈ interior Q, (conj n * m).re = b') (hc' : c ∈ Ioo (0 : ℝ) 1)
    (hb : IsRow (V.length + W.length) b) (hbV : ∀ i < V.length, b i < c)
    (hbW : ∀ i < W.length, c < b (V.length + i)) :
    ∃ F : ℂ → ℂ, IsPlateMap F unitSquare Q ∧
      (List.range (V.length + W.length)).map (fun i => F ⟨b i, 0⟩) = (V ++ W).map Leg.point ∧
      (∀ z ∈ unitSquare, (z.re < c → (conj n * F z).re < b') ∧ (c < z.re → b' < (conj n * F z).re) ∧
        (z.re = c → (conj n * F z).re = b')) ∧
      IsMarkedLine Q n b' (F ⟨c, 1 / 2⟩) (F ⟨c, 1⟩) (F ⟨c, 0⟩) := by
  obtain ⟨m, s, t, H⟩ := exists_markedLine hQ hc.ne_zero hl
  have K := isMarkedLine_wall hc'
  have hord := hc.isCcwList hQ hfr hnd H H.mem_interior
  set l₁ := (List.range V.length).map fun i => (⟨b i, 0⟩ : ℂ) with hl₁
  set l₂ := (List.range W.length).map fun i => (⟨b (V.length + i), 0⟩ : ℂ) with hl₂
  have h₁ : ∀ z ∈ l₁, z.re ∈ Ioo (0 : ℝ) c ∧ z.im = 0 := List.forall_mem_map.2 fun i hi => by
    rw [List.mem_range] at hi
    exact ⟨⟨(hb.1 i (by omega)).1, hbV i hi⟩, rfl⟩
  have h₂ : ∀ z ∈ l₂, z.re ∈ Ioo c (1 : ℝ) ∧ z.im = 0 := List.forall_mem_map.2 fun i hi => by
    rw [List.mem_range] at hi
    exact ⟨⟨hbW i hi, (hb.1 _ (by omega)).2⟩, rfl⟩
  have hlt : (l₁ ++ ⟨c, 0⟩ :: l₂).Pairwise fun z w => z.re < w.re := by
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem
      fun {i j} _ hj hij => ?_), List.pairwise_cons.2 ⟨fun w hw => (h₂ w hw).1.1,
      List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {i j} _ hj hij => ?_)⟩,
      fun z hz w hw => ?_⟩
    · rw [List.mem_range] at hj
      exact hb.2 i j hij (by omega)
    · rw [List.mem_range] at hj
      exact hb.2 _ _ (by omega) (by omega)
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact (h₁ z hz).1.2
      · exact (h₁ z hz).1.2.trans (h₂ w hw).1.1
  have him : ∀ z ∈ l₁ ++ ⟨c, 0⟩ :: l₂, z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im = 0 := fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · exact ⟨⟨(h₁ z hz).1.1, (h₁ z hz).1.2.trans hc'.2⟩, (h₁ z hz).2⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨hc', rfl⟩
      · exact ⟨⟨hc'.1.trans (h₂ z hz).1.1, (h₂ z hz).1.2⟩, (h₂ z hz).2⟩
  have hoff : ∀ w ∈ (V ++ W).map Leg.point, w ∈ frontier Q ∧ (conj n * w).re ≠ b' :=
    List.forall_mem_map.2 fun x hx => ⟨hfr x hx, hc.off_line x hx⟩
  have hall : ∀ w ∈ V.map Leg.point ++ t :: W.map Leg.point, w ∈ frontier Q ∧ s ≠ w := by
    intro w hw
    rcases List.mem_append.1 (List.perm_middle.mem_iff.1 hw |> List.mem_cons.1 |>.elim
      (fun h => h ▸ List.mem_append_left _ (List.mem_singleton_self _))
      fun h => List.mem_append_right [t] h) with hw | hw
    · exact List.mem_singleton.1 hw ▸ ⟨H.lower_mem, H.ne⟩
    · rw [← List.map_append] at hw
      exact ⟨(hoff w hw).1, fun e => (hoff w hw).2 (e ▸ H.upper_line)⟩
  obtain ⟨F, hF, hlin, hmark, hccw⟩ := exists_radialMap isCompact_unitSquare
    isPiece_unitSquare.convex hQ.isCompact hQ.convex K.mem_interior H.mem_interior
    (p := ⟨c, 1⟩ :: (l₁ ++ ⟨c, 0⟩ :: l₂)) (q := s :: (V.map Leg.point ++ t :: W.map Leg.point))
    (fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ K.upper_mem) fun hz =>
      mem_frontier_sides ⟨Ioo_subset_Icc_self (him z hz).1, by simp [(him z hz).2]⟩
        (by simp [(him z hz).2]))
    (fun w hw => (List.mem_cons.1 hw).elim (fun e => e ▸ H.upper_mem) fun hw => (hall w hw).1)
    (List.nodup_cons.2 ⟨fun h => by simpa using (him _ h).2,
      hlt.imp fun h e => h.ne (congrArg _ e)⟩)
    (List.nodup_cons.2 ⟨fun h => (hall s h).2 rfl, List.nodup_middle.2 (List.nodup_cons.2
      ⟨fun h => (hoff t (by rwa [List.map_append])).2 H.lower_line, by rwa [← List.map_append]⟩)⟩)
    (isCcwList_wall (fun z hz => (him z hz).2) hlt) hord
  have hmap : ((⟨c, 1⟩ : ℂ) :: (l₁ ++ ⟨c, 0⟩ :: l₂)).map F =
      s :: (V.map Leg.point ++ t :: W.map Leg.point) :=
    List.ext_getElem (by simp [hl₁, hl₂]) fun i h1 h2 => by
      rw [List.getElem_map]
      exact hmark i _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
  simp only [List.map_cons, List.map_append, List.cons.injEq] at hmap
  obtain ⟨hs, hmap⟩ := hmap
  obtain ⟨hV, hmap⟩ := List.append_inj hmap (by simp [hl₁])
  obtain ⟨ht, hW⟩ := List.cons.inj hmap
  have hn := H.ne_zero
  have hline : ∀ {w w' : ℂ}, (conj n * w).re = b' → (conj n * w').re = b' →
      ¬ 0 < cross (w - m) (w' - m) := fun h h' hpos => by
    rw [cross_pos_iff hn, h, h', H.mem_line] at hpos
    simp at hpos
  have hcon : ∀ {w : ℂ}, Ccw m s w t ∨ Ccw m s t w → (conj n * w).re ≠ b' := fun {w} h e => by
    rcases h with (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) | (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact hline H.upper_line e h
    · exact hline e H.lower_line h
    · exact hline H.lower_line H.upper_line h
    · exact hline H.upper_line H.lower_line h
    · exact hline H.lower_line e h
    · exact hline e H.upper_line h
  have hmem : ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) 1 → (⟨c, v⟩ : ℂ) ∈ unitSquare := fun hv =>
    ⟨Ioo_subset_Icc_self hc', hv⟩
  have hm : F ⟨c, 1 / 2⟩ = m := by
    simpa using hlin _ K.upper_mem 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨F, hF, ?_, fun z hz => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, by rwa [hm, hs, ht]⟩
  · rw [List.map_append, ← hV, ← hW, List.range_add, List.map_append, hl₁, hl₂]
    simp only [List.map_map]
    rfl
  · have h' := hccw _ (hmem ⟨zero_le_one, le_rfl⟩) z hz _ (hmem ⟨le_rfl, zero_le_one⟩)
      (K.ccw_lower (by simpa using h))
    rw [hs, ht] at h'
    exact (lt_or_gt_of_ne (hcon (.inl h'))).resolve_right fun hb' => h'.asymm (H.ccw_upper hb')
  · have h' := hccw _ (hmem ⟨zero_le_one, le_rfl⟩) _ (hmem ⟨le_rfl, zero_le_one⟩) z hz
      (K.ccw_upper (by simpa using h))
    rw [hs, ht] at h'
    exact (lt_or_gt_of_ne (hcon (.inr h'))).resolve_left fun hb' => h'.asymm (H.ccw_lower hb')
  · have hv : z.im ∈ Icc (0 : ℝ) 1 := hz.2
    rcases le_total z.im (1 / 2) with h2 | h2
    · have e : z = (1 - (1 - 2 * z.im) : ℝ) * (⟨c, 1 / 2⟩ : ℂ) +
          ((1 - 2 * z.im : ℝ) : ℂ) * (⟨c, 0⟩ : ℂ) := by
        apply Complex.ext <;> simp [h] <;> ring
      rw [e, hlin _ K.lower_mem _ ⟨by linarith, by linarith [hv.1]⟩, ht, re_conj_mul_combo,
        H.mem_line, H.lower_line]
      ring
    · have e : z = (1 - (2 * z.im - 1) : ℝ) * (⟨c, 1 / 2⟩ : ℂ) +
          ((2 * z.im - 1 : ℝ) : ℂ) * (⟨c, 1⟩ : ℂ) := by
        apply Complex.ext <;> simp [h] <;> ring
      rw [e, hlin _ K.upper_mem _ ⟨by linarith, by linarith [hv.2]⟩, hs, re_conj_mul_combo,
        H.mem_line, H.upper_line]
      ring

/-- Points of the cut in ascending order are images of points of the wall in ascending order. -/
theorem exists_wallHeights (hQ : IsPiece Q) {F : ℂ → ℂ} (hF : IsPlateMap F unitSquare Q)
    (hc' : c ∈ Ioo (0 : ℝ) 1) (H : IsMarkedLine Q n b' (F ⟨c, 1 / 2⟩) (F ⟨c, 1⟩) (F ⟨c, 0⟩))
    (hline : ∀ v ∈ Icc (0 : ℝ) 1, (conj n * F ⟨c, v⟩).re = b')
    (hX : ∀ x ∈ X, x.point ∈ interior Q ∧ (conj n * x.point).re = b')
    (hasc : X.Pairwise fun x y => (conj n * x.point).im < (conj n * y.point).im) :
    ∃ y : ℕ → ℝ, IsRow X.length y ∧
      (List.range X.length).map (fun i => F ⟨c, y i⟩) = X.map Leg.point := by
  have hn : conj n ≠ 0 := by simpa using H.ne_zero
  have hmem : MapsTo (fun v : ℝ => (⟨c, v⟩ : ℂ)) (Icc 0 1) unitSquare := fun v hv =>
    ⟨Ioo_subset_Icc_self hc', hv⟩
  have hcont : ContinuousOn (fun v : ℝ => (conj n * F ⟨c, v⟩).im) (Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn (continuousOn_const.mul (hF.continuousOn.comp
      (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn hmem))
  have heq : ∀ {v : ℝ} {w : ℂ}, v ∈ Icc (0 : ℝ) 1 → (conj n * w).re = b' →
      (conj n * F ⟨c, v⟩).im = (conj n * w).im → F ⟨c, v⟩ = w := fun hv hw e =>
    mul_left_cancel₀ hn (Complex.ext ((hline _ hv).trans hw.symm) e)
  have hmono : StrictMonoOn (fun v : ℝ => (conj n * F ⟨c, v⟩).im) (Icc 0 1) :=
    hcont.strictMonoOn_of_injOn_Icc zero_le_one (H.lower_lt.trans H.lt_upper).le
      fun v hv w hw e => congrArg Complex.im
        (hF.injOn (hmem hv) (hmem hw) (heq hv (hline _ hw) e))
  have key : ∀ i : ℕ, ∃ v ∈ Icc (0 : ℝ) 1, ∀ h : i < X.length, F ⟨c, v⟩ = X[i].point := fun i => by
    by_cases h : i < X.length
    · obtain ⟨h1, h2⟩ := hX _ (List.getElem_mem h)
      obtain ⟨h3, h4⟩ := H.between hQ h1 h2
      obtain ⟨v, hv, e⟩ := intermediate_value_Icc zero_le_one hcont ⟨h3.le, h4.le⟩
      exact ⟨v, hv, fun _ => heq hv h2 e⟩
    · exact ⟨0, left_mem_Icc.2 zero_le_one, fun h' => absurd h' h⟩
  choose y hy hyX using key
  refine ⟨y, ⟨fun i hi => ?_, fun i j hij hj => ?_⟩, List.ext_getElem (by simp) fun i h1 h2 => ?_⟩
  · obtain ⟨h1, h2⟩ := hX _ (List.getElem_mem hi)
    obtain ⟨h3, h4⟩ := H.between hQ h1 h2
    rw [← hyX i hi] at h3 h4
    exact ⟨(hmono.lt_iff_lt (left_mem_Icc.2 zero_le_one) (hy i)).1 h3,
      (hmono.lt_iff_lt (hy i) (right_mem_Icc.2 zero_le_one)).1 h4⟩
  · have h := List.pairwise_iff_getElem.1 hasc i j (hij.trans hj) hj hij
    rw [← hyX i (hij.trans hj), ← hyX j hj] at h
    exact (hmono.lt_iff_lt (hy i) (hy j)).1 h
  · simp only [List.getElem_map, List.getElem_range]
    exact hyX i _

/-- **A piece with a cut is the square with a wall**: the legs and the points of the cut are at
given places, and on each side the map is linear on the segments from a given point. -/
theorem exists_cutMap (hQ : IsPiece Q) (hc : IsCutLegs Q n b' V X W)
    (hfr : ∀ x ∈ V ++ W, x.point ∈ frontier Q) (hnd : ((V ++ W).map Leg.point).Nodup)
    (hl : ∃ m ∈ interior Q, (conj n * m).re = b') {z₁ z₂ a₁ a₂ : ℂ}
    (hz₁ : z₁ ∈ interior (Q ∩ lowerSide n b')) (hz₂ : z₂ ∈ interior (Q ∩ upperSide n b'))
    (ha₁ : a₁ ∈ Ioo 0 c ×ℂ Ioo (0 : ℝ) 1) (ha₂ : a₂ ∈ Ioo c 1 ×ℂ Ioo (0 : ℝ) 1)
    (hy : IsRow X.length y) (hb : IsRow (V.length + W.length) b) (hbV : ∀ i < V.length, b i < c)
    (hbW : ∀ i < W.length, c < b (V.length + i)) :
    ∃ F : ℂ → ℂ, IsPlateMap F unitSquare Q ∧
      (List.range (V.length + W.length)).map (fun i => F ⟨b i, 0⟩) = (V ++ W).map Leg.point ∧
      (List.range X.length).map (fun i => F ⟨c, y i⟩) = X.map Leg.point ∧
      F '' (Icc 0 c ×ℂ Icc (0 : ℝ) 1) = Q ∩ lowerSide n b' ∧
      F '' (Icc c 1 ×ℂ Icc (0 : ℝ) 1) = Q ∩ upperSide n b' ∧
      (∀ p ∈ frontier (Icc 0 c ×ℂ Icc (0 : ℝ) 1), ∀ t ∈ Icc (0 : ℝ) 1,
        F ((1 - t : ℝ) * a₁ + (t : ℝ) * p) = (1 - t : ℝ) * z₁ + (t : ℝ) * F p) ∧
      ∀ p ∈ frontier (Icc c 1 ×ℂ Icc (0 : ℝ) 1), ∀ t ∈ Icc (0 : ℝ) 1,
        F ((1 - t : ℝ) * a₂ + (t : ℝ) * p) = (1 - t : ℝ) * z₂ + (t : ℝ) * F p := by
  have hc' : c ∈ Ioo (0 : ℝ) 1 := ⟨ha₁.1.1.trans ha₁.1.2, ha₂.1.1.trans ha₂.1.2⟩
  obtain ⟨F₁, hF₁, hb₁, hside, H⟩ := exists_wallMap hQ hc hfr hnd hl hc' hb hbV hbW
  obtain ⟨y', hy', hX'⟩ := exists_wallHeights hQ hF₁ hc' H
    (fun v hv => (hside ⟨c, v⟩ ⟨Ioo_subset_Icc_self hc', hv⟩).2.2 rfl) hc.interior_line hc.ascending
  obtain ⟨T, hT, hTre, hT0, hTy⟩ := exists_verticalShift hy hy'
  have hF := hF₁.comp hT
  set F₂ := F₁ ∘ T with hF₂
  have hside₂ : ∀ z ∈ unitSquare, (z.re < c → (conj n * F₂ z).re < b') ∧
      (c < z.re → b' < (conj n * F₂ z).re) ∧ (z.re = c → (conj n * F₂ z).re = b') := fun z hz => by
    have := hside (T z) (hT.mapsTo hz)
    rwa [hTre] at this
  -- the two halves of the square
  set A₁ := Icc 0 c ×ℂ Icc (0 : ℝ) 1 with hA₁
  set A₂ := Icc c 1 ×ℂ Icc (0 : ℝ) 1 with hA₂
  have hu : A₁ ∪ A₂ = unitSquare := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact ⟨⟨hz.1.1, hz.1.2.trans hc'.2.le⟩, hz.2⟩
      · exact ⟨⟨hc'.1.le.trans hz.1.1, hz.1.2⟩, hz.2⟩
    · intro hz
      exact (le_total z.re c).imp (fun h => ⟨⟨hz.1.1, h⟩, hz.2⟩) fun h => ⟨⟨h, hz.1.2⟩, hz.2⟩
  have hs₁ : A₁ ⊆ unitSquare := hu ▸ subset_union_left
  have hs₂ : A₂ ⊆ unitSquare := hu ▸ subset_union_right
  have hp₁ : IsPiece A₁ := ⟨(isCompact_Icc.reProdIm isCompact_Icc).isClosed,
    ((convex_Icc 0 c).linear_preimage Complex.reLm).inter
      ((convex_Icc 0 1).linear_preimage Complex.imLm), hs₁⟩
  have hp₂ : IsPiece A₂ := ⟨(isCompact_Icc.reProdIm isCompact_Icc).isClosed,
    ((convex_Icc c 1).linear_preimage Complex.reLm).inter
      ((convex_Icc 0 1).linear_preimage Complex.imLm), hs₂⟩
  have hi₁ : interior A₁ = Ioo 0 c ×ℂ Ioo (0 : ℝ) 1 := by
    rw [hA₁, Complex.interior_reProdIm, interior_Icc, interior_Icc]
  have hi₂ : interior A₂ = Ioo c 1 ×ℂ Ioo (0 : ℝ) 1 := by
    rw [hA₂, Complex.interior_reProdIm, interior_Icc, interior_Icc]
  have him₁ : F₂ '' A₁ = Q ∩ lowerSide n b' := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨hF.mapsTo (hs₁ hz), ?_⟩
      exact hz.1.2.lt_or_eq.elim (fun h => ((hside₂ z (hs₁ hz)).1 h).le)
        fun h => ((hside₂ z (hs₁ hz)).2.2 h).le
    · obtain ⟨z, hz, rfl⟩ := hF.image_eq.symm.subset hw.1
      exact ⟨z, ⟨⟨hz.1.1, not_lt.1 fun h => ((hside₂ z hz).2.1 h).not_ge hw.2⟩, hz.2⟩, rfl⟩
  have him₂ : F₂ '' A₂ = Q ∩ upperSide n b' := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨hF.mapsTo (hs₂ hz), ?_⟩
      exact hz.1.1.lt_or_eq.elim (fun h => ((hside₂ z (hs₂ hz)).2.1 h).le)
        fun h => ((hside₂ z (hs₂ hz)).2.2 h.symm).ge
    · obtain ⟨z, hz, rfl⟩ := hF.image_eq.symm.subset hw.1
      exact ⟨z, ⟨⟨not_lt.1 fun h => ((hside₂ z hz).1 h).not_ge hw.2, hz.1.2⟩, hz.2⟩, rfl⟩
  obtain ⟨G₁, hG₁, e₁, l₁⟩ := exists_coneExtension hp₁.isCompact hp₁.convex
    (hQ.inter_lowerSide n b').isCompact (hQ.inter_lowerSide n b').convex (him₁ ▸ hF.mono hs₁)
    (hi₁ ▸ ha₁) hz₁
  obtain ⟨G₂, hG₂, e₂, l₂⟩ := exists_coneExtension hp₂.isCompact hp₂.convex
    (hQ.inter_upperSide n b').isCompact (hQ.inter_upperSide n b').convex (him₂ ▸ hF.mono hs₂)
    (hi₂ ▸ ha₂) hz₂
  -- on the bottom side and on the wall nothing changes
  have fr₁ : ∀ z ∈ A₁, z.im = 0 ∨ z.re = c → z ∈ frontier A₁ := fun z hz h =>
    mem_frontier_sides hz (by tauto)
  have fr₂ : ∀ z ∈ A₂, z.im = 0 ∨ z.re = c → z ∈ frontier A₂ := fun z hz h =>
    mem_frontier_sides hz (by tauto)
  set F : ℂ → ℂ := fun z => if z.re ≤ c then G₁ z else G₂ z with hFd
  have f₁ : EqOn F G₁ A₁ := fun z hz => if_pos hz.1.2
  have f₂ : EqOn F G₂ A₂ := fun z hz => by
    rcases hz.1.1.eq_or_lt with h | h
    · have hz₁ : z ∈ A₁ := ⟨⟨hc'.1.le.trans hz.1.1, h.ge⟩, hz.2⟩
      rw [f₁ hz₁, e₁ (fr₁ z hz₁ (.inr h.symm)), e₂ (fr₂ z hz (.inr h.symm))]
    · exact if_neg h.not_ge
  have f₀ : ∀ z ∈ unitSquare, z.im = 0 ∨ z.re = c → F z = F₂ z := fun z hz h => by
    rcases hu.symm.subset hz with hz | hz
    · rw [f₁ hz, e₁ (fr₁ z hz h)]
    · rw [f₂ hz, e₂ (fr₂ z hz h)]
  have hmix : ∀ z ∈ A₁, ∀ w ∈ A₂, F z = F w → z = w := fun z hz w hw e => by
    rw [f₁ hz, f₂ hw] at e
    have hv₁ := hG₁.mapsTo hz
    have hv₂ := hG₂.mapsTo hw
    have hb' : (conj n * G₁ z).re = b' := le_antisymm hv₁.2 (e ▸ hv₂.2)
    have h₁ := (hG₁.mem_frontier_iff hp₁.isCompact hz).1
      (mem_frontier_inter_lowerSide hc.ne_zero hv₁.1 hb')
    have h₂ := (hG₂.mem_frontier_iff hp₂.isCompact hw).1
      (mem_frontier_inter_upperSide hc.ne_zero hv₂.1 (e ▸ hb'))
    rw [e₁ h₁, e₂ h₂] at e
    exact hF.injOn (hs₁ hz) (hs₂ hw) e
  have ha₁' : a₁ ∈ interior A₁ := hi₁ ▸ ha₁
  refine ⟨F, IsPlateMap.of_isPreconnected ?_ ?_ ?_ isPiece_unitSquare.convex.interior.isPreconnected
    (interior_mono hs₁ ha₁') ((hG₁.positive a₁ ha₁').congr
      (f₁.symm.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 ha₁'))), ?_, ?_,
    f₁.image_eq.trans hG₁.image_eq, f₂.image_eq.trans hG₂.image_eq, fun p hp t ht => ?_,
    fun p hp t ht => ?_⟩
  · exact hu ▸ (hG₁.continuousOn.congr f₁).union_of_isClosed (hG₂.continuousOn.congr f₂)
      hp₁.isClosed hp₂.isClosed
  · intro z hz w hw e
    rcases hu.symm.subset hz with hz | hz <;> rcases hu.symm.subset hw with hw | hw
    · exact hG₁.injOn hz hw (by rwa [f₁ hz, f₁ hw] at e)
    · exact hmix z hz w hw e
    · exact (hmix w hw z hz e.symm).symm
    · exact hG₂.injOn hz hw (by rwa [f₂ hz, f₂ hw] at e)
  · rw [← hu, image_union, f₁.image_eq, f₂.image_eq, hG₁.image_eq, hG₂.image_eq,
      ← inter_union_distrib_left]
    exact inter_eq_left.2 fun w _ => le_total (conj n * w).re b'
  · rw [← hb₁]
    refine List.map_congr_left fun i hi => ?_
    rw [f₀ ⟨b i, 0⟩ ⟨Ioo_subset_Icc_self (hb.1 i (List.mem_range.1 hi)), by simp⟩ (.inl rfl)]
    exact congrArg F₁ (hT0 _)
  · rw [← hX']
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [f₀ ⟨c, y i⟩ ⟨Ioo_subset_Icc_self hc', Ioo_subset_Icc_self (hy.1 i hi)⟩ (.inr rfl)]
    exact congrArg F₁ (hTy i hi _)
  · have hp' := hp₁.frontier_subset hp
    rw [f₁ (hp₁.segment_subset ha₁' hp (mem_segment_iff_exists.2 ⟨t, ht, rfl⟩)), f₁ hp', e₁ hp]
    exact l₁ p hp t ht
  · have hp' := hp₂.frontier_subset hp
    rw [f₂ (hp₂.segment_subset (hi₂ ▸ ha₂) hp (mem_segment_iff_exists.2 ⟨t, ht, rfl⟩)), f₂ hp',
      e₂ hp]
    exact l₂ p hp t ht

end Cut

end Links5.StringNet
