/-
The transverse Markov theorem for polygonal links: existence of transverse resolutions.
-/
import Canon.Lemmas.PLMarkov.Transverse.Freeness
import Canon.Lemmas.PLMarkov.Transverse.Steps

/-!
# Existence of transverse resolutions

An unshaded negative edge of a transverse polygonal link is cut at finitely many points into
short cells, and every cell carries a tooth whose apex lies just beyond the axis at a height
inside the cell.  Since a negative transverse edge rises, the upper edges of such a
tooth are transverse for every position of the apex, and the teeth of different cells have
different heights.

* `PolyLink.cells`, `PolyLink.cellTooth`: the cells of a subdivision and their teeth, with the
  apexes at given levels inside the cells.
* `PolyLink.exists_clear_subdivision`, `PolyLink.exists_isTransSawtooth_cells`: short clear cells
  exist, and free teeth on them form a transverse sawtooth.
* `PolyLink.exists_isTransSawtooth`: a transverse sawtooth on an unshaded negative edge, with
  prescribed base points, that keeps prescribed clear points clear.
* `PolyLink.TStep.ncard_negEdges`: a transverse sawtooth step removes a negative edge.
* `PolyLink.exists_tResolves`: every admissible link has a transverse resolution that keeps
  finitely many given clear points clear.
-/

open Filter Set Topology

namespace PolyLink

variable {n : ℕ}

/-! ### Cells and their teeth -/

/-- The cells of the subdivision of `[s, 1]` at the points of a list. -/
def cells : ℝ → List ℝ → List (ℝ × ℝ)
  | s, [] => [(s, 1)]
  | s, t :: L => (s, t) :: cells t L

/-- The tooth on a cell with the apex just beyond the axis at the level `lev c`. -/
noncomputable def cellTooth (A B : R3) (η : ℝ) (lev : ℝ × ℝ → ℝ) (c : ℝ × ℝ) : R3 × R3 × R3 :=
  (AffineMap.lineMap A B c.1, apexAt η (AffineMap.lineMap A B (lev c)), AffineMap.lineMap A B c.2)

/-- The list of apexes and ends of the cells is the data of a sawtooth with these teeth. -/
theorem exists_sawTeeth_eq_map (A B : R3) (η : ℝ) (lev : ℝ × ℝ → ℝ) : ∀ (L : List ℝ) (s : ℝ),
    ∃ (ts : List (R3 × ℝ)) (D : R3), ts.map Prod.snd = L ∧
      sawTeeth A B (AffineMap.lineMap A B s) ts D = (cells s L).map (cellTooth A B η lev)
  | [], s => ⟨[], apexAt η (AffineMap.lineMap A B (lev (s, 1))), rfl,
      by simp [cells, cellTooth, sawTeeth]⟩
  | t :: L, s => by
    obtain ⟨ts, D, hts, h⟩ := exists_sawTeeth_eq_map A B η lev L t
    exact ⟨(apexAt η (AffineMap.lineMap A B (lev (s, t))), t) :: ts, D, by simp [hts], by
      simp [cells, cellTooth, sawTeeth, h]⟩

/-- A cell of a subdivision has no point of the list inside. -/
theorem cells_spec : ∀ {L : List ℝ} {s : ℝ}, L.Pairwise (· < ·) → (∀ u ∈ L, s < u ∧ u < 1) →
    s < 1 → ∀ c ∈ cells s L,
      s ≤ c.1 ∧ c.1 < c.2 ∧ c.2 ≤ 1 ∧ ∀ u, (u ∈ L ∨ u = 1) → u ≤ c.1 ∨ c.2 ≤ u
  | [], s, _, _, hs, c, hc => by
    simp only [cells, List.mem_singleton] at hc
    subst hc
    exact ⟨le_rfl, hs, le_rfl, fun u hu => Or.inr (hu.resolve_left List.not_mem_nil).ge⟩
  | t :: L, s, hL, hmem, hs, c, hc => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.1 hL
    obtain ⟨hst, ht⟩ := hmem t List.mem_cons_self
    rcases List.mem_cons.1 hc with rfl | hc
    · refine ⟨le_rfl, hst, ht.le, fun u hu => Or.inr ?_⟩
      rcases hu with hu | rfl
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact le_rfl
        · exact (hhead u hu).le
      · exact ht.le
    · obtain ⟨h1, h2, h3, h4⟩ := cells_spec htail
        (fun u hu => ⟨hhead u hu, (hmem u (List.mem_cons_of_mem _ hu)).2⟩) ht c hc
      refine ⟨hst.le.trans h1, h2, h3, fun u hu => ?_⟩
      rcases hu with hu | rfl
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact Or.inl h1
        · exact h4 u (Or.inl hu)
      · exact h4 1 (Or.inr rfl)

/-- The cells of a subdivision follow one another. -/
theorem cells_pairwise : ∀ {L : List ℝ} {s : ℝ}, L.Pairwise (· < ·) →
    (∀ u ∈ L, s < u ∧ u < 1) → (cells s L).Pairwise fun c c' => c.2 ≤ c'.1
  | [], _, _, _ => List.pairwise_singleton _ _
  | t :: L, s, hL, hmem => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.1 hL
    have hmem' : ∀ u ∈ L, t < u ∧ u < 1 :=
      fun u hu => ⟨hhead u hu, (hmem u (List.mem_cons_of_mem _ hu)).2⟩
    exact List.pairwise_cons.2 ⟨fun c hc =>
      (cells_spec htail hmem' (hmem t List.mem_cons_self).2 c hc).1, cells_pairwise htail hmem'⟩

/-! ### The geometry of a tooth on a rising edge -/

variable {A B : R3}

/-- The triangle of a tooth reaches the height of an end of its base only at that end, and lies
between these heights. -/
theorem eq_of_mem_cellTooth {η : ℝ} {lev : ℝ × ℝ → ℝ} (hz : A 2 < B 2) {c : ℝ × ℝ}
    (hl : lev c ∈ Ioo c.1 c.2) {x : R3}
    (hx : x ∈ triangle (cellTooth A B η lev c).1 (cellTooth A B η lev c).2.2
      (cellTooth A B η lev c).2.1) :
    x = AffineMap.lineMap A B c.1 ∨ x = AffineMap.lineMap A B c.2 ∨
      ((AffineMap.lineMap A B c.1 : R3) 2 < x 2 ∧ x 2 < (AffineMap.lineMap A B c.2 : R3) 2) := by
  obtain ⟨a, b, d, ha, hb, hd, hsum, rfl⟩ := hx
  rcases (show a ≤ 1 by linarith).eq_or_lt with rfl | ha1
  · obtain ⟨rfl, rfl⟩ : b = 0 ∧ d = 0 := ⟨by linarith, by linarith⟩
    exact Or.inl (by simp [cellTooth])
  rcases (show b ≤ 1 by linarith).eq_or_lt with rfl | hb1
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ d = 0 := ⟨by linarith, by linarith⟩
    exact Or.inr (Or.inl (by simp [cellTooth]))
  refine Or.inr (Or.inr ?_)
  have hl0 : 0 < lev c - c.1 := sub_pos.2 hl.1
  have hl1 : 0 < c.2 - lev c := sub_pos.2 hl.2
  have hc : 0 < c.2 - c.1 := by linarith
  have hd' : 0 < B 2 - A 2 := sub_pos.2 hz
  obtain rfl : a = 1 - b - d := by linarith
  have h1 : 0 < b * (c.2 - c.1) + d * (lev c - c.1) := by
    rcases hb.eq_or_lt with rfl | hb0
    · nlinarith
    · nlinarith [mul_nonneg hd hl0.le, mul_pos hb0 hc]
  have h2 : 0 < (1 - b - d) * (c.2 - c.1) + d * (c.2 - lev c) := by
    rcases hd.eq_or_lt with rfl | hd0
    · nlinarith
    · nlinarith [mul_nonneg ha hc.le, mul_pos hd0 hl1]
  simp only [cellTooth, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, apexAt_two_apply,
    lineMap_height]
  constructor
  · nlinarith [mul_pos h1 hd']
  · nlinarith [mul_pos h2 hd']

/-! ### Transverse sawteeth -/

/-- The teeth over the cells of a subdivision, with apexes at levels inside the cells, form a
transverse sawtooth as soon as each of them meets the link in its base only. -/
theorem exists_isTransSawtooth_cells {Q : PolyLink n} (hI : 0 < Knot.contactIncrement A B)
    (hAB : cross2 A B < 0) {η : ℝ} (hη : 0 < η) {L : List ℝ} (hsort : L.Pairwise (· < ·))
    (hmem : ∀ u ∈ L, 0 < u ∧ u < 1) {lev : ℝ × ℝ → ℝ}
    (hlev : ∀ c ∈ cells 0 L, lev c ∈ Ioo c.1 c.2)
    (hfree : ∀ c ∈ cells 0 L, ∀ x ∈ triangle (AffineMap.lineMap A B c.1) (AffineMap.lineMap A B c.2)
      (apexAt η (AffineMap.lineMap A B (lev c))), x ∈ Q.carrier →
        x ∈ segment ℝ (AffineMap.lineMap A B c.1 : R3) (AffineMap.lineMap A B c.2)) :
    ∃ (ts : List (R3 × ℝ)) (D : R3), IsTransSawtooth Q A B ts D ∧ ts.map Prod.snd = L ∧
      sawTeeth A B A ts D = (cells 0 L).map (cellTooth A B η lev) := by
  have hspec := cells_spec hsort hmem zero_lt_one
  obtain ⟨ts, D, hts, hteeth⟩ := exists_sawTeeth_eq_map A B η lev L 0
  rw [AffineMap.lineMap_apply_zero] at hteeth
  refine ⟨ts, D, ⟨⟨hts ▸ hsort, fun p hp => hmem p.2 (hts ▸ List.mem_map_of_mem hp), ?_, ?_, ?_⟩,
    ?_⟩, hts, hteeth⟩
  · rw [hteeth]
    rintro T hT
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hT
    exact (pos_standardTooth hI hAB hη (hlev c hc).1 (hlev c hc).2).1
  · rw [hteeth]
    rintro T hT x hx hxQ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hT
    exact hfree c hc x hx hxQ
  · rw [hteeth, List.pairwise_map]
    refine (cells_pairwise hsort hmem).imp_of_mem fun {c c'} hc hc' hcc x hx hx' =>
      mem_segment_of_standard_teeth hAB.ne (height_lt_of_clockwise hI hAB.le) hη hη ?_ hx hx'
    linarith [(hlev c hc).2, (hlev c' hc').1]
  · rw [hteeth]
    rintro T hT
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hT
    exact (pos_standardTooth hI hAB hη (hlev c hc).1 (hlev c hc).2).2

/-- An unshaded negative edge is cut, also at prescribed points, into short cells without blocked
points inside. -/
theorem exists_clear_subdivision {Q : PolyLink n} (hT : Q.Transverse) (hg : Q.AxisGeneric)
    (hAB : (A, B) ∈ Q.negEdges) (hU : Q.Unshaded (A, B)) {w : ℝ} (hw : 0 < w) (pts : Finset ℝ)
    (hpts : ∀ τ ∈ pts, τ ∈ Ioo (0 : ℝ) 1) :
    ∃ L : List ℝ, L.Pairwise (· < ·) ∧ (∀ u ∈ L, 0 < u ∧ u < 1) ∧ (∀ τ ∈ pts, τ ∈ L) ∧
      ∀ c ∈ cells 0 L, c.2 - c.1 < w ∧
        ∀ r ∈ Ioo c.1 c.2, Q.Clear (AffineMap.lineMap A B r) := by
  classical
  have hfin := finite_not_clear hT hg hAB hU
  set P : Finset ℝ := pts ∪ hfin.toFinset.filter (· ∈ Ioo (0 : ℝ) 1) with hP
  obtain ⟨L, hsort, hmem, hdense, hLpts, -⟩ := exists_subdivision hw P ∅ fun τ hτ => by
    rcases Finset.mem_union.1 hτ with h | h
    · exact hpts τ h
    · exact (Finset.mem_filter.1 h).2
  refine ⟨L, hsort, hmem, fun τ hτ => hLpts τ (Finset.mem_union_left _ hτ), fun c hc => ?_⟩
  obtain ⟨h0, hlt, h1, hgap⟩ := cells_spec hsort hmem zero_lt_one c hc
  refine ⟨?_, fun r hr => by_contra fun hblocked => ?_⟩
  · obtain ⟨g, hg, hg1, hg2⟩ := hdense c.1 h0 (lt_of_lt_of_le hlt h1)
    rcases hgap g hg with h | h <;> linarith
  have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt hr.1, hr.2.trans_le h1⟩
  rcases hgap r (Or.inl (hLpts r (Finset.mem_union_right _ (Finset.mem_filter.2
    ⟨hfin.mem_toFinset.2 ⟨⟨hr01.1.le, hr01.2.le⟩, hblocked⟩, hr01⟩)))) with h | h <;>
    linarith [hr.1, hr.2]

/-- **An unshaded negative edge carries a transverse sawtooth**, with prescribed base points,
whose triangles meet the needles of prescribed clear points only in these points. -/
theorem exists_isTransSawtooth {Q : PolyLink n} (hQ : Q.Embedded) (hT : Q.Transverse)
    (hg : Q.AxisGeneric) (he : (A, B) ∈ Q.edges) (hAB : cross2 A B < 0)
    (hU : Q.Unshaded (A, B)) (pts : Finset ℝ) (hpts : ∀ τ ∈ pts, τ ∈ Ioo (0 : ℝ) 1)
    (C : Finset R3) (hC : ∀ c ∈ C, Q.Clear c) :
    ∃ (ts : List (R3 × ℝ)) (D : R3), IsTransSawtooth Q A B ts D ∧
      (∀ τ ∈ pts, τ ∈ ts.map Prod.snd) ∧
      ∀ c ∈ C, ∀ T ∈ sawTeeth A B A ts D, ∀ x ∈ needle c,
        x ∈ triangle T.1 T.2.2 T.2.1 → x = c := by
  classical
  have hct : 0 < Knot.contactIncrement A B := hT (A, B) he
  have hz := height_lt_of_clockwise hct hAB.le
  obtain ⟨w, hw, hfree⟩ := exists_width hQ hT hg ⟨he, hAB⟩ hU
  -- the heights of the points to keep clear are base points as well
  obtain ⟨L, hsort, hmem, hLpts, hcell⟩ := exists_clear_subdivision hT hg ⟨he, hAB⟩ hU hw
    (pts ∪ (C.image fun c => (c 2 - A 2) / (B 2 - A 2)).filter (· ∈ Ioo (0 : ℝ) 1))
    fun τ hτ => by
      rcases Finset.mem_union.1 hτ with h | h
      · exact hpts τ h
      · exact (Finset.mem_filter.1 h).2
  have hspec := cells_spec hsort hmem zero_lt_one
  set lev : ℝ × ℝ → ℝ := fun c => (c.1 + c.2) / 2 with hlevdef
  have hlev : ∀ c ∈ cells 0 L, lev c ∈ Ioo c.1 c.2 := fun c hc =>
    ⟨left_lt_add_div_two.2 (hspec c hc).2.1, add_div_two_lt_right.2 (hspec c hc).2.1⟩
  obtain ⟨η, hη, hη0⟩ := (((eventually_all_finite (cells 0 L).finite_toSet).2 fun c hc =>
    (hfree c.1 c.2 (hspec c hc).1 (hspec c hc).2.1 (hspec c hc).2.2.1 (hcell c hc).1 (hcell c hc).2
      (lev c) (lev c) (hlev c hc).1 le_rfl (hlev c hc).2).mono
      fun η hη => hη (lev c) (right_mem_Icc.2 le_rfl)).and self_mem_nhdsWithin).exists
  obtain ⟨ts, D, hs, hts, hteeth⟩ :=
    exists_isTransSawtooth_cells hct hAB hη0 hsort hmem hlev hη
  refine ⟨ts, D, hs, fun τ hτ => hts ▸ hLpts τ (Finset.mem_union_left _ hτ), ?_⟩
  intro p hp T hT' x hxn hxe
  rw [hteeth] at hT'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hT'
  obtain ⟨h0, hlt, h1, hgap⟩ := hspec c hc
  have hxz : x 2 = p 2 := by
    obtain ⟨u, -, -, rfl⟩ := mem_segment_iff.1 hxn
    simp
  have hend : x = AffineMap.lineMap A B c.1 ∨ x = AffineMap.lineMap A B c.2 := by
    rcases eq_of_mem_cellTooth hz (hlev c hc) hxe with h | h | ⟨ha, hb⟩
    · exact Or.inl h
    · exact Or.inr h
    exfalso
    rw [hxz, lineMap_height] at ha hb
    have hd : 0 < B 2 - A 2 := sub_pos.2 hz
    set r := (p 2 - A 2) / (B 2 - A 2) with hr
    have hrd : r * (B 2 - A 2) = p 2 - A 2 := div_mul_cancel₀ _ hd.ne'
    have hr1 : c.1 < r := lt_of_mul_lt_mul_right (by linarith) hd.le
    have hr2 : r < c.2 := lt_of_mul_lt_mul_right (by linarith) hd.le
    rcases hgap r (Or.inl (hLpts r (Finset.mem_union_right _ (Finset.mem_filter.2
      ⟨Finset.mem_image_of_mem _ hp, h0.trans_lt hr1, hr2.trans_le h1⟩)))) with h | h <;> linarith
  refine hC p hp x hxn ⟨(A, B), he, ?_⟩
  rw [segment_eq_image_lineMap]
  rcases hend with rfl | rfl
  exacts [⟨c.1, ⟨h0, hlt.le.trans h1⟩, rfl⟩, ⟨c.2, ⟨h0.trans hlt.le, h1⟩, rfl⟩]

/-! ### Resolutions -/

/-- A transverse sawtooth step removes one negative edge. -/
theorem TStep.ncard_negEdges {Q Q' : PolyLink n} (h : Q.TStep Q') (hQ : Q.Embedded) :
    Q'.negEdges.ncard + 1 = Q.negEdges.ncard :=
  h.sawStep.ncard_negEdges hQ

/-- **Existence of transverse resolutions.** An admissible link has a transverse resolution in
which finitely many given clear points are still clear. -/
theorem exists_tResolves {Q : PolyLink n} (hQ : Q.Admissible) (C : Finset R3)
    (hC : ∀ c ∈ C, Q.Clear c) : ∃ R, Q.TResolves R ∧ ∀ c ∈ C, R.Clear c := by
  induction hm : Q.negEdges.ncard generalizing Q with
  | zero =>
    exact ⟨Q, Positive.tResolves
      ((negEdges_eq_empty_iff hQ.axisGeneric).1 ((ncard_eq_zero Q.finite_negEdges).1 hm)), hC⟩
  | succ m ih =>
    obtain ⟨rank, hrank⟩ := hQ.acyclic
    have hne : Q.negEdges.Nonempty := nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨⟨A, B⟩, hU, hmin⟩ := Q.finite_negEdges.exists_minimalFor rank _ hne
    have hu : Q.Unshaded (A, B) := fun V hV hs =>
      (hrank _ hU V hV hs).not_ge (hmin hV (hrank _ hU V hV hs).le)
    obtain ⟨i, l, hrot⟩ := hQ.embedded.exists_isRotated hU.1
    obtain ⟨ts, D, hs, -, hclear⟩ := exists_isTransSawtooth hQ.embedded hQ.transverse
      hQ.axisGeneric hU.1 hU.2 hu ∅ (by simp) C hC
    have hstep : Q.TStep (Function.update Q i (A :: (sawInner A B ts D ++ B :: l))) :=
      ⟨i, A, B, l, ts, D, hrot, hU.2, hs, hu, rfl⟩
    obtain ⟨R, hR, hRC⟩ := ih (hstep.admissible hQ)
      (fun c hc x hxn => fun ⟨e, he, hxe⟩ => by
        rw [hs.isSawtooth.edges_update hQ.embedded hrot hU.2] at he
        rcases he with he | he
        · obtain ⟨T, hT, hTe⟩ := he
          refine hclear c hc T hT x hxn ?_
          rcases hTe with rfl | rfl
          exacts [segment_left_subset_triangle _ _ _ hxe, segment_right_subset_triangle _ _ _ hxe]
        · exact hC c hc x hxn ⟨e, he.1, hxe⟩)
      (by have := hstep.ncard_negEdges hQ.embedded; omega)
    exact ⟨R, hR.head hstep, hRC⟩

end PolyLink
