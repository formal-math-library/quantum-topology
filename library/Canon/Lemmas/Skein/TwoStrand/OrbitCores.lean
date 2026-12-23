/-
The centre lines of the orbit picture with both crossings turned back.
-/
import Canon.Lemmas.Skein.TwoStrand.Cores
import Canon.Lemmas.Skein.TwoStrand.CrossCharts
import Canon.Lemmas.Skein.TwoStrand.Smoothings

/-!
# The centre lines of the orbit picture with both crossings turned back

Smoothing both crossings of the orbit picture of two strands so that the strands turn back gives
the two turn-backs and a rounded square loop (`Skein.TwoStrand.smoothPair_one_one`).  This file
proves the same for the centre lines of the bands: the centre lines of the two strands outside
the boxes of the two crossings, together with the cores of the standard smoothings inside, are
the centre lines of the two turn-backs and the centre line of the loop.

## Main results

* `Skein.TwoStrand.refill_orbitCores`: the centre lines of the orbit picture
  (`Skein.TwoStrand.orbitCores`), refilled in the two boxes with the cores of the smoothings
  which turn the strands back, are the centre lines of the turn-backs
  (`Skein.TwoStrand.capCores`) and of the loop (`Skein.TwoStrand.loopCore`).
* `Skein.TwoStrand.loopCore_subset_diamondLoop`: the centre line of the loop lies in the loop.
-/

open Set

noncomputable section

namespace Skein

namespace TwoStrand

open KauffmanSphere

/-- The centre line of the loop lies in the loop. -/
theorem loopCore_subset_diamondLoop : loopCore ⊆ diamondLoop := fun p hp =>
  ⟨hp.1, by rw [hp.2, sub_self, abs_zero]; norm_num⟩

/-! ### The centre lines in coordinates -/

/-- The centre lines of the strands of the orbit picture in coordinates. -/
private theorem mem_orbitCores_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ orbitCores ↔ ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ |p 0| ≤ 3 ∧ p 1 = ς * profile (p 0) ∧
      p 2 = ς * (hill (8 * (p 0 + 1)) - hill (8 * (p 0 - 1))) := by
  have e : ∀ ς u : ℝ, orbitStrip 1 (-1) ς (u, 0) =
      !₂[u, ς * profile u, ς * (hill (8 * (u + 1)) - hill (8 * (u - 1)))] := fun ς u => by
    rw [orbitStrip_eq, pairStrip_zero]
    simp [sub_eq_add_neg]
  constructor
  · rintro (⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩ | ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩)
    · obtain rfl : s = 0 := hs
      rw [e]
      exact ⟨1, Or.inl rfl, abs_le.2 hu, rfl, rfl⟩
    · obtain rfl : s = 0 := hs
      rw [e]
      exact ⟨-1, Or.inr rfl, abs_le.2 hu, rfl, rfl⟩
  · rintro ⟨ς, hς, h0, h1, h2⟩
    have hp : orbitStrip 1 (-1) ς (p 0, 0) = p := by
      rw [e]
      ext k
      fin_cases k
      exacts [rfl, h1.symm, h2.symm]
    have hm : ((p 0, 0) : ℝ × ℝ) ∈ Icc (-3 : ℝ) 3 ×ˢ ({0} : Set ℝ) := ⟨abs_le.1 h0, rfl⟩
    rcases hς with rfl | rfl
    · exact Or.inl ⟨_, hm, hp⟩
    · exact Or.inr ⟨_, hm, hp⟩

/-- The cores of the smoothing which turns the strands back, in the box of a crossing. -/
private theorem mem_image_inftyArcs {u₀ : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ crossChart u₀ 1 '' (inftyArcs ∩ crossBox) ↔
      q 2 = 0 ∧ |q 0 - u₀| + |q 1| ≤ 5 / 8 ∧ |q 0 - u₀| = corner (1 / 8) (q 1) := by
  rw [mem_image_crossChart_inter_crossBox (Or.inl rfl)]
  show (q 2 = 0 ∧ |4 * (q 0 - u₀) - 4 * 1 * q 1 + (4 * 1 * (q 0 - u₀) + 4 * q 1)| =
    smoothAbs (4 * 1 * (q 0 - u₀) + 4 * q 1 - (4 * (q 0 - u₀) - 4 * 1 * q 1))) ∧ _ ↔ _
  rw [show 4 * 1 * (q 0 - u₀) + 4 * q 1 - (4 * (q 0 - u₀) - 4 * 1 * q 1) = 8 * q 1 by ring,
    show 4 * (q 0 - u₀) - 4 * 1 * q 1 + (4 * 1 * (q 0 - u₀) + 4 * q 1) = 8 * (q 0 - u₀) by ring,
    smoothAbs_eight_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  constructor
  · rintro ⟨⟨h2, h⟩, hb, -⟩
    exact ⟨h2, hb, by linarith⟩
  · rintro ⟨h2, hb, h⟩
    exact ⟨⟨h2, by rw [h]⟩, hb, by rw [h2]; norm_num⟩

/-! ### The centre lines outside the boxes -/

/-- A point of one of the curves `v = ± profile u` which is in neither box stays away from the
two crossings. -/
private theorem le_abs_of_not_box {u v : ℝ} (hv : |v| = |profile u|)
    (hl : ¬|u + 1| + |v| ≤ 5 / 8) (hr : ¬|u - 1| + |v| ≤ 5 / 8) :
    1 / 8 ≤ |u + 1| ∧ 1 / 8 ≤ |u - 1| := by
  constructor
  · by_contra hc
    have hu := abs_lt.1 (not_le.1 hc)
    apply hl
    rw [hv, profile_near_neg_one (by linarith) (by linarith), show -u - 1 = -(u + 1) by ring,
      abs_neg]
    linarith [not_le.1 hc]
  · by_contra hc
    have hu := abs_lt.1 (not_le.1 hc)
    apply hr
    rw [hv, profile_near_one (by linarith) (by linarith)]
    linarith [not_le.1 hc]

/-- Outside the boxes of the two crossings the centre lines of the orbit picture are the curves
`v = ± profile u` in the plane `z = 0`. -/
private theorem mem_orbitCores_iff_of_not_box {p : EuclideanSpace ℝ (Fin 3)}
    (hl : ¬(|p 0 + 1| + |p 1| ≤ 5 / 8 ∧ |p 2| ≤ 5 / 2))
    (hr : ¬(|p 0 - 1| + |p 1| ≤ 5 / 8 ∧ |p 2| ≤ 5 / 2)) :
    p ∈ orbitCores ↔
      p 2 = 0 ∧ |p 0| ≤ 3 ∧ (p 1 = profile (p 0) ∨ p 1 = -profile (p 0)) := by
  have hz : ∀ x : ℝ, 1 / 8 ≤ |x| → hill (8 * x) = 0 := fun x hx =>
    hill_of_one_le (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
  rw [mem_orbitCores_iff]
  constructor
  · rintro ⟨ς, hς, h0, h1, h2⟩
    have hς' : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
    have a0 := hill_nonneg (8 * (p 0 + 1))
    have a1 := hill_le_one (8 * (p 0 + 1))
    have b0 := hill_nonneg (8 * (p 0 - 1))
    have b1 := hill_le_one (8 * (p 0 - 1))
    have hp2 : |p 2| ≤ 5 / 2 := by
      rw [h2, abs_mul, hς', one_mul, abs_le]
      constructor <;> linarith
    have hv : |p 1| = |profile (p 0)| := by rw [h1, abs_mul, hς', one_mul]
    obtain ⟨n1, n2⟩ := le_abs_of_not_box hv (fun h => hl ⟨h, hp2⟩) (fun h => hr ⟨h, hp2⟩)
    refine ⟨by rw [h2, hz _ n1, hz _ n2]; ring, h0, ?_⟩
    rcases hς with rfl | rfl
    · exact Or.inl (by rw [h1, one_mul])
    · exact Or.inr (by rw [h1, neg_one_mul])
  · rintro ⟨h2, h0, hf⟩
    have hp2 : |p 2| ≤ 5 / 2 := by rw [h2]; norm_num
    have hv : |p 1| = |profile (p 0)| := by
      rcases hf with hf | hf
      · rw [hf]
      · rw [hf, abs_neg]
    obtain ⟨n1, n2⟩ := le_abs_of_not_box hv (fun h => hl ⟨h, hp2⟩) (fun h => hr ⟨h, hp2⟩)
    rcases hf with hf | hf
    · exact ⟨1, Or.inl rfl, h0, by rw [hf, one_mul], by rw [h2, hz _ n1, hz _ n2]; ring⟩
    · exact ⟨-1, Or.inr rfl, h0, by rw [hf, neg_one_mul], by rw [h2, hz _ n1, hz _ n2]; ring⟩

/-! ### The case analysis in the plane -/

/-- A point of the curves `v = ± profile u` outside the boxes lies on the centre line of a
turn-back or on the centre line of the rounded square. -/
private theorem turn_or_loop_of_flat {u v : ℝ} (hf : v = profile u ∨ v = -profile u)
    (hl : ¬|u + 1| + |v| ≤ 5 / 8) (hr : ¬|u - 1| + |v| ≤ 5 / 8) :
    (1 ≤ |u| ∧ profile u = corner (1 / 8) v) ∨ corner (1 / 8) u + corner (1 / 8) v = 1 := by
  have hv : |v| = |profile u| := by
    rcases hf with hf | hf
    · rw [hf]
    · rw [hf, abs_neg]
  have c1 := corner_le (l := 1 / 8) (by norm_num) u
  -- the point is at least `3/16` away from the axis `v = 0`
  have hv3 : 3 / 16 ≤ |v| := by
    by_contra hc
    have hc' := not_le.1 hc
    rw [hv] at hc'
    rcases le_total |u| (29 / 16) with h | h
    · rcases lt_or_ge |u| (3 / 16) with h3 | h3
      · rw [profile_of_abs_le h, abs_of_nonpos (by linarith : corner (1 / 8) u - 1 ≤ 0)] at hc'
        linarith
      · rw [profile_eq_abs h3 h] at hc' hv
        have hc'' := abs_lt.1 hc'
        rcases le_total 0 u with hu | hu
        · rw [abs_of_nonneg hu] at hc'' hv
          apply hr
          rw [hv]
          linarith
        · rw [abs_of_nonpos hu] at hc'' hv
          apply hl
          rw [hv, show u + 1 = -(-u - 1) by ring, abs_neg]
          linarith
    · have := (profile_mem_of_le_abs h).1
      rw [abs_of_nonneg (by linarith : 0 ≤ profile u)] at hc'
      linarith
  rw [corner_eq_abs (by norm_num) (U := v) (by linarith), hv]
  rcases le_or_gt 1 |u| with h1 | h1
  · refine Or.inl ⟨h1, ?_⟩
    have hp : 0 ≤ profile u := by
      rcases le_total |u| (29 / 16) with h | h
      · rw [profile_eq_abs (by linarith) h]
        linarith
      · have := (profile_mem_of_le_abs h).1
        linarith
    rw [abs_of_nonneg hp]
  · refine Or.inr ?_
    have hp : profile u = corner (1 / 8) u - 1 := profile_of_abs_le (by linarith)
    have hc : corner (1 / 8) u ≤ 1 := by
      rcases lt_or_ge |u| (3 / 16) with h3 | h3
      · linarith
      · rw [corner_eq_abs (by norm_num) (by linarith)]
        exact h1.le
    rw [hp, abs_of_nonpos (by linarith : corner (1 / 8) u - 1 ≤ 0)]
    ring

/-- In the box of the crossing over `u = 1` the cores of the turned-back strands are the centre
line of a turn-back for `1 ≤ u` and a part of the centre line of the rounded square for
`u ≤ 1`. -/
private theorem turn_or_loop_of_turn_one {u v : ℝ} (hb : |u - 1| + |v| ≤ 5 / 8)
    (hc : |u - 1| = corner (1 / 8) v) :
    (1 ≤ |u| ∧ |u| ≤ 3 ∧ profile u = corner (1 / 8) v) ∨
      corner (1 / 8) u + corner (1 / 8) v = 1 := by
  have hu := abs_le.1 (by linarith [abs_nonneg v] : |u - 1| ≤ 5 / 8)
  have hu0 : |u| = u := abs_of_nonneg (by linarith)
  have hp : profile u = u - 1 := profile_near_one (by linarith) (by linarith)
  rcases le_total 1 u with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ u - 1)] at hc
    exact Or.inl ⟨by rw [hu0]; exact h, by rw [hu0]; linarith, by rw [hp]; exact hc⟩
  · rw [abs_of_nonpos (by linarith : u - 1 ≤ 0)] at hc
    refine Or.inr ?_
    rw [corner_eq_abs (by norm_num) (U := u) (by rw [hu0]; linarith), hu0]
    linarith

/-- In the box of the crossing over `u = -1` the cores of the turned-back strands are the centre
line of a turn-back for `u ≤ -1` and a part of the centre line of the rounded square for
`-1 ≤ u`. -/
private theorem turn_or_loop_of_turn_neg_one {u v : ℝ} (hb : |u + 1| + |v| ≤ 5 / 8)
    (hc : |u + 1| = corner (1 / 8) v) :
    (1 ≤ |u| ∧ |u| ≤ 3 ∧ profile u = corner (1 / 8) v) ∨
      corner (1 / 8) u + corner (1 / 8) v = 1 := by
  have e : |(-u) - 1| = |u + 1| := by rw [show -u - 1 = -(u + 1) by ring, abs_neg]
  have h := turn_or_loop_of_turn_one (u := -u) (v := v) (by rw [e]; exact hb)
    (by rw [e]; exact hc)
  rwa [abs_neg, profile_neg, corner_neg] at h

/-- A point of the centre line of a turn-back outside the boxes lies on one of the curves
`v = ± profile u`. -/
private theorem flat_of_turn {u v : ℝ} (h1 : 1 ≤ |u|) (hc : profile u = corner (1 / 8) v)
    (hl : ¬|u + 1| + |v| ≤ 5 / 8) (hr : ¬|u - 1| + |v| ≤ 5 / 8) :
    v = profile u ∨ v = -profile u := by
  have c1 := corner_le (l := 1 / 8) (by norm_num) v
  have hv3 : 3 / 16 ≤ |v| := by
    by_contra hv
    have hv' := not_le.1 hv
    rcases le_total |u| (29 / 16) with h | h
    · rw [profile_eq_abs (by linarith) h] at hc
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu] at hc h1
        apply hr
        rw [abs_of_nonneg (by linarith : 0 ≤ u - 1)]
        linarith
      · rw [abs_of_nonpos hu] at hc h1
        apply hl
        rw [abs_of_nonpos (by linarith : u + 1 ≤ 0)]
        linarith
    · have := (profile_mem_of_le_abs h).1
      linarith
  rw [corner_eq_abs (by norm_num) (U := v) (by linarith)] at hc
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv] at hc
    exact Or.inl hc.symm
  · rw [abs_of_nonpos hv] at hc
    exact Or.inr (by linarith)

/-- A point of the centre line of a turn-back in the box of the crossing over `u = 1` lies on
the cores of the turned-back strands there. -/
private theorem turn_one_of_turn {u v : ℝ} (h1 : 1 ≤ |u|) (hc : profile u = corner (1 / 8) v)
    (hb : |u - 1| + |v| ≤ 5 / 8) : |u - 1| = corner (1 / 8) v := by
  have hu := abs_le.1 (by linarith [abs_nonneg v] : |u - 1| ≤ 5 / 8)
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ u)] at h1
  rw [profile_near_one (by linarith) (by linarith)] at hc
  rwa [abs_of_nonneg (by linarith : 0 ≤ u - 1)]

/-- A point of the centre line of a turn-back in the box of the crossing over `u = -1` lies on
the cores of the turned-back strands there. -/
private theorem turn_neg_one_of_turn {u v : ℝ} (h1 : 1 ≤ |u|)
    (hc : profile u = corner (1 / 8) v) (hb : |u + 1| + |v| ≤ 5 / 8) :
    |u + 1| = corner (1 / 8) v := by
  have e : |(-u) - 1| = |u + 1| := by rw [show -u - 1 = -(u + 1) by ring, abs_neg]
  have h := turn_one_of_turn (u := -u) (v := v) (by rwa [abs_neg])
    (by rwa [profile_neg]) (by rw [e]; exact hb)
  rwa [e] at h

/-- The centre line of the rounded square lies over `|u| ≤ 7/8`. -/
private theorem abs_le_of_loop {u v : ℝ} (h : corner (1 / 8) u + corner (1 / 8) v = 1) :
    |u| ≤ 7 / 8 := by
  have c1 := abs_le_corner (l := 1 / 8) (by norm_num) u
  have c2 := le_corner (l := 1 / 8) (by norm_num) v
  linarith

/-- A point of the centre line of the rounded square outside the boxes lies on one of the curves
`v = ± profile u`. -/
private theorem flat_of_loop {u v : ℝ} (h : corner (1 / 8) u + corner (1 / 8) v = 1)
    (hl : ¬|u + 1| + |v| ≤ 5 / 8) (hr : ¬|u - 1| + |v| ≤ 5 / 8) :
    v = profile u ∨ v = -profile u := by
  have hu := abs_le_of_loop h
  have c1 := corner_le (l := 1 / 8) (by norm_num) v
  have c2 := corner_le (l := 1 / 8) (by norm_num) u
  have hv3 : 3 / 16 ≤ |v| := by
    by_contra hv
    have hv' := not_le.1 hv
    have h3 : 3 / 16 ≤ |u| := by
      by_contra h3
      linarith [not_le.1 h3]
    rw [corner_eq_abs (by norm_num) (U := u) (by linarith)] at h
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0] at h hu
      apply hr
      rw [abs_of_nonpos (by linarith : u - 1 ≤ 0)]
      linarith
    · rw [abs_of_nonpos hu0] at h hu
      apply hl
      rw [abs_of_nonneg (by linarith : 0 ≤ u + 1)]
      linarith
  rw [corner_eq_abs (by norm_num) (U := v) (by linarith)] at h
  rw [profile_of_abs_le (by linarith)]
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv] at h
    exact Or.inr (by linarith)
  · rw [abs_of_nonpos hv] at h
    exact Or.inl (by linarith)

/-- A point of the centre line of the rounded square in the box of the crossing over `u = 1`
lies on the cores of the turned-back strands there. -/
private theorem turn_one_of_loop {u v : ℝ} (h : corner (1 / 8) u + corner (1 / 8) v = 1)
    (hb : |u - 1| + |v| ≤ 5 / 8) : |u - 1| = corner (1 / 8) v := by
  have hu1 := abs_le_of_loop h
  have hu := abs_le.1 (by linarith [abs_nonneg v] : |u - 1| ≤ 5 / 8)
  have hu0 : |u| = u := abs_of_nonneg (by linarith)
  rw [hu0] at hu1
  rw [corner_eq_abs (by norm_num) (U := u) (by rw [hu0]; linarith), hu0] at h
  rw [abs_of_nonpos (by linarith : u - 1 ≤ 0)]
  linarith

/-- A point of the centre line of the rounded square in the box of the crossing over `u = -1`
lies on the cores of the turned-back strands there. -/
private theorem turn_neg_one_of_loop {u v : ℝ} (h : corner (1 / 8) u + corner (1 / 8) v = 1)
    (hb : |u + 1| + |v| ≤ 5 / 8) : |u + 1| = corner (1 / 8) v := by
  have e : |(-u) - 1| = |u + 1| := by rw [show -u - 1 = -(u + 1) by ring, abs_neg]
  have h' := turn_one_of_loop (u := -u) (v := v) (by rwa [corner_neg]) (by rw [e]; exact hb)
  rwa [e] at h'

/-! ### The centre lines of the turn-backs and of the loop -/

/-- **The centre lines of the two turn-backs and of the loop.**  Smoothing the two crossings
of the orbit picture so that both strands turn back, on the centre lines: the centre lines of
the orbit picture outside the boxes of the two crossings, together with the cores of the two
smoothings inside the boxes, are the centre lines of the two turn-backs and of the loop. -/
theorem refill_orbitCores :
    (orbitCores \ (crossChart (-1) 1 '' crossBox ∪ crossChart 1 1 '' crossBox)) ∪
        crossChart (-1) 1 '' (inftyArcs ∩ crossBox) ∪ crossChart 1 1 '' (inftyArcs ∩ crossBox) =
      capCores ∪ loopCore := by
  ext p
  simp only [mem_union, mem_sdiff, mem_image_crossChart_crossBox (Or.inl rfl),
    mem_image_inftyArcs, not_or, sub_neg_eq_add]
  have hz : p 2 = 0 → |p 2| ≤ 5 / 2 := fun h => by rw [h]; norm_num
  constructor
  · rintro ((⟨hp, hnl, hnr⟩ | ⟨h2, hb, ht⟩) | ⟨h2, hb, ht⟩)
    · obtain ⟨h2, h0, hf⟩ := (mem_orbitCores_iff_of_not_box hnl hnr).1 hp
      rcases turn_or_loop_of_flat hf (fun h => hnl ⟨h, hz h2⟩) (fun h => hnr ⟨h, hz h2⟩) with
        ⟨h1, hc⟩ | hc
      · exact Or.inl ⟨h2, h1, h0, hc⟩
      · exact Or.inr ⟨h2, hc⟩
    · rcases turn_or_loop_of_turn_neg_one hb ht with ⟨h1, h0, hc⟩ | hc
      · exact Or.inl ⟨h2, h1, h0, hc⟩
      · exact Or.inr ⟨h2, hc⟩
    · rcases turn_or_loop_of_turn_one hb ht with ⟨h1, h0, hc⟩ | hc
      · exact Or.inl ⟨h2, h1, h0, hc⟩
      · exact Or.inr ⟨h2, hc⟩
  · rintro (⟨h2, h1, h0, hc⟩ | ⟨h2, hc⟩)
    · by_cases hbl : |p 0 + 1| + |p 1| ≤ 5 / 8
      · exact Or.inl (Or.inr ⟨h2, hbl, turn_neg_one_of_turn h1 hc hbl⟩)
      by_cases hbr : |p 0 - 1| + |p 1| ≤ 5 / 8
      · exact Or.inr ⟨h2, hbr, turn_one_of_turn h1 hc hbr⟩
      · have hnl : ¬(|p 0 + 1| + |p 1| ≤ 5 / 8 ∧ |p 2| ≤ 5 / 2) := fun h => hbl h.1
        have hnr : ¬(|p 0 - 1| + |p 1| ≤ 5 / 8 ∧ |p 2| ≤ 5 / 2) := fun h => hbr h.1
        exact Or.inl (Or.inl ⟨(mem_orbitCores_iff_of_not_box hnl hnr).2
          ⟨h2, h0, flat_of_turn h1 hc hbl hbr⟩, hnl, hnr⟩)
    · by_cases hbl : |p 0 + 1| + |p 1| ≤ 5 / 8
      · exact Or.inl (Or.inr ⟨h2, hbl, turn_neg_one_of_loop hc hbl⟩)
      by_cases hbr : |p 0 - 1| + |p 1| ≤ 5 / 8
      · exact Or.inr ⟨h2, hbr, turn_one_of_loop hc hbr⟩
      · have hnl : ¬(|p 0 + 1| + |p 1| ≤ 5 / 8 ∧ |p 2| ≤ 5 / 2) := fun h => hbl h.1
        have hnr : ¬(|p 0 - 1| + |p 1| ≤ 5 / 8 ∧ |p 2| ≤ 5 / 2) := fun h => hbr h.1
        have hu := abs_le_of_loop hc
        exact Or.inl (Or.inl ⟨(mem_orbitCores_iff_of_not_box hnl hnr).2
          ⟨h2, by linarith, flat_of_loop hc hbl hbr⟩, hnl, hnr⟩)

end TwoStrand

end Skein
