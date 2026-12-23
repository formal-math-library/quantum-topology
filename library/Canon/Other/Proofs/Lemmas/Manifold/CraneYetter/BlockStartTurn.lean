import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockStartMid

/-!
# From the middle stage to the first waypoint

With the axes fixed the cross sections of the middle stage mix with the turned frames of the eye.
Near the ends, where the axes are straight, the mixed volume is affine in the speed, in the share
of the middle cross sections and in that of the middle turn, so that it is enough to look at the
corners of two boxes; elsewhere its sign is evident.

## Main definitions

* `Canon.CraneYetter.turnMargin`: the mixed volume along a straight piece, divided by the speed.

## Main results

* `Canon.CraneYetter.startStage_carried_firstWaypoint`: the first stage is carried to the first
  waypoint.
-/

open Set Filter Real
open scoped ContDiff Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The vector to the eye of length one. -/
private abbrev eyeUnit : E := EuclideanSpace.single 2 1

/-! ### The mixed volume on a straight piece -/

/-- The mixed volume of cross sections and the frame of a number along a velocity of given speed and
direction, divided by the speed. -/
def turnMargin (u : E) (W : E × E) (g : ℂ) (l : ℝ) : ℝ :=
  g.re * (eyeHeight * tripleVolume u W.1 eyeUnit + l * tripleVolume u (shadowLeft u) W.2) +
    g.im * (eyeHeight * tripleVolume u eyeUnit W.2 - l * tripleVolume u W.1 (shadowLeft u))

theorem mixedVolume_smul (u : E) (W : E × E) (g : ℂ) (l : ℝ) :
    mixedVolume (l • u) W.1 W.2 g = l * turnMargin u W g l := by
  simp [mixedVolume, turnMargin, eyeFrame, shadowLeft, tripleVolume]
  ring

/-- Between two values of each of three shares an affine margin is not negative when it is not at
the eight corners. -/
theorem turnMargin_nonneg_of_corners {u : E} {A A' : E × E} {g g' : ℂ} {l l' : ℝ}
    (h : ∀ W ∈ [A, A'], ∀ z ∈ [g, g'], ∀ m ∈ [l, l'], 0 ≤ turnMargin u W z m) {a b c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    0 ≤ turnMargin u ((1 - a) • A + a • A') ((1 - b) • g + b • g') ((1 - c) * l + c * l') := by
  have e : turnMargin u ((1 - a) • A + a • A') ((1 - b) • g + b • g') ((1 - c) * l + c * l') =
      (1 - a) * ((1 - b) * ((1 - c) * turnMargin u A g l + c * turnMargin u A g l') +
        b * ((1 - c) * turnMargin u A g' l + c * turnMargin u A g' l')) +
      a * ((1 - b) * ((1 - c) * turnMargin u A' g l + c * turnMargin u A' g l') +
        b * ((1 - c) * turnMargin u A' g' l + c * turnMargin u A' g' l')) := by
    simp [turnMargin, tripleVolume]
    ring
  rw [e]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩ := h
  have := sub_nonneg.2 ha.2
  have := sub_nonneg.2 hb.2
  have := sub_nonneg.2 hc.2
  have := ha.1
  have := hb.1
  have := hc.1
  positivity

/-- The weights of the corners of a piece serve the places and the turns alike. -/
theorem exists_roundedPolygon_piece_pair {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) :
    ∃ (i : ℕ) (l : Fin 3 → ℝ), i ≤ 16 ∧ |x - i| ≤ 1 / 2 ∧ (∀ a, 0 ≤ l a) ∧ ∑ a, l a = 1 ∧
      (∀ Q : ℕ → E, roundedPolygon Q 16 x = ∑ a, l a • pieceCorner Q i a) ∧
      ∀ Q : ℕ → ℂ, roundedPolygon Q 16 x = ∑ a, l a • pieceCorner Q i a := by
  obtain ⟨i, l, hi, hix, hl, hsum, he⟩ := exists_roundedPolygon_piece (V := E × ℂ) hx
  have hc : ∀ (P : ℕ → E) (Q : ℕ → ℂ) a,
      pieceCorner (fun k => (P k, Q k)) i a =
        (pieceCorner P i a, pieceCorner Q i a) := fun P Q a => by
    fin_cases a <;> simp [pieceCorner]
    split_ifs <;> simp
  refine ⟨i, l, hi, hix, hl, hsum, fun Q => ?_, fun Q => ?_⟩
  · have h := congrArg Prod.fst (he fun k => (Q k, 0))
    simpa [roundedPolygon, Prod.fst_sum, hc] using h
  · have h := congrArg Prod.snd (he fun k => (0, Q k))
    simpa [roundedPolygon, Prod.snd_sum, hc] using h

/-- Shares at the vertices of a piece give shares at its corners. -/
theorem pieceCorner_affine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : ℕ → V}
    {A B : V} {S : ℕ → ℝ} {i : ℕ} (hi : i ≤ 16)
    (h : ∀ k ≤ 16, i ≤ k + 1 ∧ k ≤ i + 1 → P k = (1 - S k) • A + S k • B) (a : Fin 3) :
    pieceCorner P i a = (1 - pieceCorner S i a) • A + pieceCorner S i a • B := by
  have m := h (i - 1) (by omega) (by omega)
  have n := h i hi (by omega)
  by_cases h16 : i < 16
  · have p := h (i + 1) (by omega) (by omega)
    fin_cases a <;> simp [pieceCorner, h16, m, n, p] <;> module
  · fin_cases a <;> simp [pieceCorner, h16, m, n]
    all_goals module

/-! ### The ends -/

/-- The direction of a tube of the first waypoint near an end, off the centroid. -/
def endHeading (j : Fin 10) (e : Bool) : E := armPlane j (if e then (-3, -2) else (2, 3))

/-- The cross sections at a share of the way from those of an end to those of the middle. -/
def endSections (j : Fin 10) (e : Bool) (t : ℝ) : E × E :=
  (1 - t) • (firstWaypoint.endField j e 1, firstWaypoint.endField j e Complex.I) +
    t • (coreField j 1, coreField j Complex.I)

theorem endSections_mix (j : Fin 10) (e : Bool) (a t t' : ℝ) :
    endSections j e ((1 - a) * t + a * t') =
      (1 - a) • endSections j e t + a • endSections j e t' := by
  simp only [endSections]
  module

/-- The cross sections at an end, off the centroid, in the plane of the arc and across it. -/
theorem endField_triangle {j : Fin 10} (hj : ¬ThroughCentre j) (e : Bool) :
    firstWaypoint.endField j e 1 =
        (1 / 75 : ℝ) • armPlane j (if e then (-1, 7 / 3) else (7 / 3, -1)) ∧
      firstWaypoint.endField j e Complex.I = (1 / 75 : ℝ) • sectionI j := by
  obtain ⟨ha, hb⟩ := not_or.1 hj
  have hd : chordDepth j (if e then 1 else 0) = 15 := by
    cases e <;> simp [chordDepth, centreDir, Ne.symm ha, Ne.symm hb,
      show chordWidth 1 = 20 by
        rw [show (1 : ℝ) = 1 - 0 by norm_num, chordWidth_one_sub, chordWidth_zero],
      chordWidth_zero] <;> norm_num
  rw [endField_firstWaypoint, endField_firstWaypoint, sectionJet_one, sectionJet_I, if_neg hj, hd]
  refine ⟨?_, by rw [smul_smul, startScale]; norm_num⟩
  cases e <;> simp [armPlane, startScale] <;> module

/-- The corners of the two boxes at the first end. -/
theorem turnMargin_corners_false {j : Fin 10} (hj : ¬ThroughCentre j) :
    0 ≤ turnMargin (endHeading j false) (endSections j false 0) (firstTurnEnd j false) (2 / 75) ∧
      ∀ W ∈ [endSections j false (1 / 4), endSections j false 1],
        ∀ z ∈ [firstTurnEnd j false, (-1 : ℂ)], ∀ m ∈ [(2 / 75 : ℝ), 9 / 75],
          0 ≤ turnMargin (endHeading j false) W z m := by
  have h1 : (1732 / 1000 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : √3 ≤ (1733 / 1000 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  obtain ⟨eA, eB⟩ := endField_triangle hj false
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    endSections, eA, eB, coreField, if_neg hj, sectionI_eq]
  rw [throughCentre_iff] at hj
  fin_cases j <;> first
    | exact absurd (by decide) hj
    | (simp [turnMargin, endHeading, armPlane, nodeArm_eq, tripleVolume, shadowLeft, eyeHeight,
          firstTurnEnd, arcTriangle, startFace, fingerFace, arcEnd, positiveArcEnd]
       ring_nf
       (repeat' apply And.intro) <;> linarith)

/-- The corners of the two boxes at the last end. -/
theorem turnMargin_corners_true {j : Fin 10} (hj : ¬ThroughCentre j) :
    0 ≤ turnMargin (endHeading j true) (endSections j true 0) (firstTurnEnd j true) (2 / 75) ∧
      ∀ W ∈ [endSections j true (1 / 4), endSections j true 1],
        ∀ z ∈ [firstTurnEnd j true, (-1 : ℂ)], ∀ m ∈ [(2 / 75 : ℝ), 9 / 75],
          0 ≤ turnMargin (endHeading j true) W z m := by
  have h1 : (1732 / 1000 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : √3 ≤ (1733 / 1000 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  obtain ⟨eA, eB⟩ := endField_triangle hj true
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    endSections, eA, eB, coreField, if_neg hj, sectionI_eq]
  rw [throughCentre_iff] at hj
  fin_cases j <;> first
    | exact absurd (by decide) hj
    | (simp [turnMargin, endHeading, armPlane, nodeArm_eq, tripleVolume, shadowLeft, eyeHeight,
          firstTurnEnd, arcTriangle, startFace, fingerFace, arcEnd, positiveArcEnd]
       ring_nf
       (repeat' apply And.intro) <;> linarith)

/-- The corners of the two boxes. -/
theorem turnMargin_corners {j : Fin 10} (hj : ¬ThroughCentre j) (e : Bool) :
    0 ≤ turnMargin (endHeading j e) (endSections j e 0) (firstTurnEnd j e) (2 / 75) ∧
      ∀ W ∈ [endSections j e (1 / 4), endSections j e 1], ∀ z ∈ [firstTurnEnd j e, (-1 : ℂ)],
        ∀ m ∈ [(2 / 75 : ℝ), 9 / 75], 0 ≤ turnMargin (endHeading j e) W z m := by
  cases e
  exacts [turnMargin_corners_false hj, turnMargin_corners_true hj]

/-- The turn at an end is `1`, `-1`, `i` or `-i`, and the turn towards the middle avoids `0`. -/
theorem turn_mix_ne_zero {j : Fin 10} (hj : ¬ThroughCentre j) (e : Bool) {r : ℝ} :
    (1 - r) • firstTurnEnd j e + r • (-1 : ℂ) ≠ 0 := by
  rw [throughCentre_iff] at hj
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  fin_cases j <;> first
    | exact absurd (by decide) hj
    | (cases e <;> simp [firstTurnEnd] at h1 h2 <;> linarith)

/-- The share of the middle in the cross sections at a vertex, counted from an end. -/
def sectionShare (k : ℕ) : ℝ := if k ≤ 1 then 0 else if k = 2 then 1 / 2 else 1

/-- The share of the middle in the turn at a vertex, counted from an end. -/
def turnShare (k : ℕ) : ℝ := if k ≤ 2 then 0 else 1

/-- Near an end the cross sections and the turn go from those of the end to those of the middle. -/
theorem exists_shares {j : Fin 10} (hj : ¬ThroughCentre j) (e : Bool) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 16) (hnear : if e then 25 / 2 ≤ x else x ≤ 7 / 2) :
    ∃ t r : ℝ, (midAcross j 1 x, midAcross j Complex.I x) = endSections j e t ∧
      firstWaypoint.turnAt j x = (1 - r) • firstTurnEnd j e + r • (-1 : ℂ) ∧ r ∈ Icc (0 : ℝ) 1 ∧
      t ∈ Icc (0 : ℝ) 1 ∧ (t < 1 / 4 → r = 0 ∧ if e then 29 / 2 ≤ x else x ≤ 3 / 2) := by
  obtain ⟨i, l, hi, hix, hl, hsum, heE, heC⟩ := exists_roundedPolygon_piece_pair hx
  obtain ⟨hx1, hx2⟩ := abs_le.1 hix
  set from' : ℕ → ℕ := fun k => if e then 16 - k else k
  set T : ℕ → ℝ := fun k => sectionShare (from' k) with hT
  set R : ℕ → ℝ := fun k => turnShare (from' k) with hR
  have hrange : if e then 12 ≤ i else i ≤ 4 := by
    cases e <;> simp at hnear ⊢
    · have : (i : ℝ) < 5 := by linarith
      have : i < 5 := by exact_mod_cast this
      omega
    · have : (11 : ℝ) < i := by linarith
      have : 11 < i := by exact_mod_cast this
      omega
  -- on the vertices that count
  have hvert : ∀ k, k ≤ 16 → (i ≤ k + 1 ∧ k ≤ i + 1) →
      (∀ w, midVertex j w k = (1 - T k) • firstWaypoint.endField j e w + T k • coreField j w) ∧
        firstTurn j k = (1 - R k) • firstTurnEnd j e + R k • (-1 : ℂ) := fun k hk hki => by
    have hj1 : j ≠ 1 := fun h => hj ((throughCentre_iff j).2 (.inl h))
    cases e
    · have hk5 : k ≤ 5 := by simp at hrange; omega
      refine ⟨fun w => ?_, ?_⟩ <;> interval_cases k
      all_goals simp [T, R, from', sectionShare, turnShare, midVertex, firstTurn, hj1]
      all_goals module
    · have hk11 : 11 ≤ k := by simp at hrange; omega
      refine ⟨fun w => ?_, ?_⟩ <;> interval_cases k
      all_goals simp [T, R, from', sectionShare, turnShare, midVertex, firstTurn, hj1]
      all_goals module
  have hcorner : ∀ a, (∀ w, pieceCorner (midVertex j w) i a =
      (1 - pieceCorner T i a) • firstWaypoint.endField j e w + pieceCorner T i a • coreField j w) ∧
      pieceCorner (firstTurn j) i a =
        (1 - pieceCorner R i a) • firstTurnEnd j e + pieceCorner R i a • (-1 : ℂ) := fun a =>
    ⟨fun w => pieceCorner_affine hi (fun k hk hki => (hvert k hk hki).1 w) a,
      pieceCorner_affine hi (fun k hk hki => (hvert k hk hki).2) a⟩
  have hbounds : ∀ a, pieceCorner T i a ∈ Icc (0 : ℝ) 1 ∧ pieceCorner R i a ∈ Icc (0 : ℝ) 1 ∧
      (if from' i ≤ 1 then pieceCorner R i a = 0 else 1 / 4 ≤ pieceCorner T i a) := fun a => by
    cases e
    · have hi4 : i ≤ 4 := by simpa using hrange
      interval_cases i <;> fin_cases a <;>
        norm_num [T, R, from', pieceCorner, sectionShare, turnShare]
    · have hi12 : 12 ≤ i := by simpa using hrange
      interval_cases i <;> fin_cases a <;>
        norm_num [T, R, from', pieceCorner, sectionShare, turnShare]
  have affine : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : ℕ → V) (A B : V)
      (S : ℕ → ℝ), (∀ a, pieceCorner P i a =
        (1 - pieceCorner S i a) • A + pieceCorner S i a • B) →
      ∑ a, l a • pieceCorner P i a = (1 - ∑ a, l a * pieceCorner S i a) • A +
        (∑ a, l a * pieceCorner S i a) • B := fun P A B S h => by
    simp only [h, Fin.sum_univ_three]
    rw [Fin.sum_univ_three] at hsum
    rw [show l 2 = 1 - l 0 - l 1 by linarith]
    module
  refine ⟨∑ a, l a * pieceCorner T i a, ∑ a, l a * pieceCorner R i a, ?_, ?_, ?_, ?_, fun hlt => ?_⟩
  · simp only [endSections, Prod.smul_mk, Prod.mk_add_mk, midAcross, heE,
      affine _ _ _ _ fun a => (hcorner a).1 1, affine _ _ _ _ fun a => (hcorner a).1 Complex.I]
  · rw [BlockWaypoint.turnAt, heC]
    exact affine _ _ _ _ fun a => (hcorner a).2
  · exact (convex_Icc (0 : ℝ) 1).sum_mem (fun a _ => hl a) hsum fun a _ => (hbounds a).2.1
  · exact (convex_Icc (0 : ℝ) 1).sum_mem (fun a _ => hl a) hsum fun a _ => (hbounds a).1
  · have hsmall : from' i ≤ 1 := by
      by_contra h
      have h4 : ∀ a, pieceCorner T i a ∈ Ici (1 / 4 : ℝ) := fun a => by
        have := (hbounds a).2.2
        rwa [if_neg h] at this
      have := (convex_Ici (1 / 4 : ℝ)).sum_mem (fun a _ => hl a) hsum fun a _ => h4 a
      simp only [smul_eq_mul, mem_Ici] at this
      linarith
    refine ⟨Finset.sum_eq_zero fun a _ => ?_, ?_⟩
    · have := (hbounds a).2.2
      rw [if_pos hsmall] at this
      rw [this, mul_zero]
    · cases e <;> simp [from'] at hsmall ⊢
      · have : (i : ℝ) ≤ 1 := by exact_mod_cast hsmall
        linarith
      · have : (15 : ℝ) ≤ i := by exact_mod_cast (show 15 ≤ i by omega)
        linarith

/-- Near an end the axis is straight, at a speed between `2/75` and `9/75`. -/
theorem exists_speed {j : Fin 10} (hj : ¬ThroughCentre j) (e : Bool) {x : ℝ}
    (hnear : if e then 25 / 2 ≤ x else x ≤ 7 / 2) :
    ∃ c : ℝ, deriv (firstWaypoint.axis j) x = ((1 - c) * (2 / 75) + c * (9 / 75)) • endHeading j e ∧
      c ∈ Icc (0 : ℝ) 1 ∧ ((if e then 29 / 2 ≤ x else x ≤ 3 / 2) → c = 0) := by
  obtain ⟨ha, hb⟩ := not_or.1 hj
  have hd : deriv (firstWaypoint.axis j) x = armPlane j (deriv (firstPath j) x) :=
    (hasDerivAt_firstAxis j x).2.deriv
  have hF : deriv (firstPath j) x = _ := (hasDerivAt_roundedPolygon (firstCoord j) 16 x).deriv
  rw [hd, hF]
  cases e <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnear ⊢
  · refine ⟨cornerSlope (x - 3), ?_, cornerSlope_mem _,
      fun h => cornerSlope_of_le (by linarith)⟩
    simp [Finset.sum_range_succ, firstCoord, ha, hb, triangleShare, endHeading, armPlane]
    norm_num [cornerSlope_of_le (x := x - 4) (by linarith),
      cornerSlope_of_le (x := x - 8) (by linarith), cornerSlope_of_le (x := x - 12) (by linarith),
      cornerSlope_of_le (x := x - 13) (by linarith)]
    module
  · refine ⟨1 - cornerSlope (x - 13), ?_, ⟨by linarith [(cornerSlope_mem (x - 13)).2],
      by linarith [(cornerSlope_mem (x - 13)).1]⟩,
      fun h => by rw [cornerSlope_of_ge (by linarith), sub_self]⟩
    simp [Finset.sum_range_succ, firstCoord, ha, hb, triangleShare, endHeading, armPlane]
    norm_num [cornerSlope_of_ge (x := x - 3) (by linarith),
      cornerSlope_of_ge (x := x - 4) (by linarith), cornerSlope_of_ge (x := x - 8) (by linarith),
      cornerSlope_of_ge (x := x - 12) (by linarith)]
    module

/-- Near an end the turned frame of the eye mixes with the middle cross sections. -/
theorem mixedVolume_end_nonneg {j : Fin 10} (hj : ¬ThroughCentre j) (e : Bool) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 16) (hnear : if e then 25 / 2 ≤ x else x ≤ 7 / 2) :
    0 ≤ mixedVolume (deriv (firstWaypoint.axis j) x) (midAcross j 1 x) (midAcross j Complex.I x)
        (firstWaypoint.turnAt j x) ∧ firstWaypoint.turnAt j x ≠ 0 := by
  obtain ⟨t, r, eW, eg, hr, ht, hsmall⟩ := exists_shares hj e hx hnear
  obtain ⟨c, ec, hc, hslow⟩ := exists_speed hj e hnear
  obtain ⟨h0, hbox⟩ := turnMargin_corners hj e
  refine ⟨?_, eg ▸ turn_mix_ne_zero hj e⟩
  rw [ec, eg, show (midAcross j 1 x) = (midAcross j 1 x, midAcross j Complex.I x).1 from rfl,
    show (midAcross j Complex.I x) = (midAcross j 1 x, midAcross j Complex.I x).2 from rfl, eW,
    mixedVolume_smul]
  refine mul_nonneg (by linarith [hc.1, hc.2]) ?_
  rcases lt_or_ge t (1 / 4) with h | h
  · obtain ⟨hr0, hxs⟩ := hsmall h
    subst hr0
    obtain rfl := hslow hxs
    rw [show t = (1 - 4 * t) * 0 + 4 * t * (1 / 4) by ring, endSections_mix]
    simp only [sub_zero, zero_smul, add_zero, one_smul, one_mul, zero_mul]
    have := turnMargin_nonneg_of_corners (u := endHeading j e) (A := endSections j e 0)
      (A' := endSections j e (1 / 4)) (g := firstTurnEnd j e) (g' := firstTurnEnd j e)
      (l := 2 / 75) (l' := 2 / 75) ?_ (a := 4 * t) (b := 0) (c := 0)
      ⟨by linarith [ht.1], by linarith⟩ ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
    · simpa using this
    · have := hbox _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) _ (List.mem_cons_self ..)
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨⟨⟨h0, h0⟩, h0, h0⟩, ⟨this, this⟩, this, this⟩
  · rw [show t = (1 - (4 * t - 1) / 3) * (1 / 4) + (4 * t - 1) / 3 * 1 by ring, endSections_mix]
    exact turnMargin_nonneg_of_corners hbox ⟨by linarith, by linarith [ht.2]⟩ hr hc

/-! ### The whole tube -/

/-- A forward velocity has a regular shadow. -/
theorem shadow_of_isForward {j : Fin 10} {x : ℝ} {c : E} (hc : c ∈ IsForward j x) :
    c 0 ≠ 0 ∨ c 1 ≠ 0 := by
  obtain ⟨α, β, rfl, hlt, h⟩ := hc
  by_contra! hz
  by_cases hj : ThroughCentre j
  · rw [if_pos hj] at h
    obtain rfl : α = -β := by linarith
    rw [throughCentre_iff] at hj
    rcases hj with rfl | rfl | rfl | rfl <;>
      simp [armPlane, nodeArm_eq, startFace, fingerFace, arcEnd, positiveArcEnd] at hz <;>
      linarith
  · rw [throughCentre_iff] at hj
    fin_cases j <;> first
      | exact absurd (by decide) hj
      | (simp [armPlane, nodeArm_eq, startFace, fingerFace, arcEnd, positiveArcEnd] at hz
         linarith [hz.1, hz.2])

/-- Away from the ends, off the centroid, both terms of the mixed volume have their sign. -/
theorem mixedVolume_core_nonneg {j : Fin 10} (hj : ¬ThroughCentre j) {x : ℝ}
    (hx : x ∈ Ioo (7 / 2 : ℝ) (25 / 2)) :
    0 ≤ mixedVolume (deriv (firstWaypoint.axis j) x) (midAcross j 1 x) (midAcross j Complex.I x)
        (firstWaypoint.turnAt j x) ∧ firstWaypoint.turnAt j x ≠ 0 := by
  have hx' : x ∈ Icc (0 : ℝ) 16 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hconst : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : ℕ → V) (v : V),
      (∀ k, 3 ≤ k → k ≤ 13 → P k = v) → roundedPolygon P 16 x = v := fun {V} _ _ P v hP => by
    obtain ⟨i, l, -, hix, -, hsum, he⟩ := exists_roundedPolygon_piece (V := V) hx'
    obtain ⟨h1, h2⟩ := abs_le.1 hix
    have hi : 4 ≤ i := by
      have : (3 : ℝ) < i := by linarith [hx.1]
      exact_mod_cast this
    have hi' : i ≤ 12 := by
      have : (i : ℝ) < 13 := by linarith [hx.2]
      have : i < 13 := by exact_mod_cast this
      omega
    have hc : ∀ a, pieceCorner P i a = v := fun a => by
      fin_cases a <;> simp [pieceCorner, show i < 16 by omega, hP (i - 1) (by omega) (by omega),
        hP i (by omega) (by omega), hP (i + 1) (by omega) (by omega)] <;> module
    rw [he, Finset.sum_congr rfl fun a _ => by rw [hc a], ← Finset.sum_smul, hsum, one_smul]
  have hj1 : j ≠ 1 := fun h => hj ((throughCentre_iff j).2 (.inl h))
  have hA : ∀ w, midAcross j w x = coreField j w := fun w => hconst _ _ fun k h3 h13 => by
    simp [midVertex, show ¬k ≤ 1 by omega, show k ≠ 2 by omega, h13]
  have hg : firstWaypoint.turnAt j x = -1 := hconst _ _ fun k h3 h13 => by
    show firstTurn j k = -1
    simp [firstTurn, show ¬k ≤ 2 by omega, show ¬14 ≤ k by omega, hj1]
  refine ⟨?_, by rw [hg]; norm_num⟩
  obtain ⟨hlt, -⟩ := isForward_firstPath j hx'
  rw [hA, hA, hg, (hasDerivAt_firstAxis j x).2.deriv]
  set d := deriv (firstPath j) x
  set c := armPlane j d with hc
  have e : mixedVolume c (coreField j 1) (coreField j Complex.I) (-1) =
      3 / 1000 * eyeHeight * (d.2 - d.1) *
          tripleVolume (nodeArm (startFace j false)) (nodeArm (startFace j true)) eyeUnit +
        10 * (c 0 ^ 2 + c 1 ^ 2) := by
    simp [mixedVolume, eyeFrame, shadowLeft, coreField, hj, tripleVolume, hc, armPlane]
    ring
  have hz : 0 < tripleVolume (nodeArm (startFace j false)) (nodeArm (startFace j true))
      eyeUnit := by
    rw [throughCentre_iff] at hj
    fin_cases j <;> first
      | exact absurd (by decide) hj
      | (simp [nodeArm_eq, tripleVolume, startFace, fingerFace, arcEnd, positiveArcEnd]; norm_num)
  rw [e]
  have : 0 < d.2 - d.1 := sub_pos.2 hlt
  have : 0 ≤ eyeHeight := by norm_num [eyeHeight]
  positivity

/-- The two margins at an arc through the centroid. -/
theorem turn_centre_margins {j : Fin 10} (hj : ThroughCentre j) :
    let u := nodeArm (startFace j true) - nodeArm (startFace j false)
    let g : ℂ := if j = 1 then 1 else -1
    0 ≤ g.re * (eyeHeight * tripleVolume u (sectionOne j) eyeUnit +
        3 / 100 * tripleVolume u (shadowLeft u) (sectionI j)) ∧
      0 ≤ g.re * tripleVolume u (shadowLeft u) (sectionI j) := by
  have h1 : (1732 / 1000 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [sectionOne_eq, sectionI_eq]
  rcases (throughCentre_iff j).1 hj with rfl | rfl | rfl | rfl <;>
    simp [nodeArm_eq, tripleVolume, shadowLeft, eyeHeight, arcTriangle, startFace, fingerFace,
      arcEnd, positiveArcEnd] <;> ring_nf <;> constructor <;> linarith

/-- Through the centroid every edge is straight on, of speed at least `3/100`. -/
theorem firstCoord_edge_centre {j : Fin 10} (hj : ThroughCentre j) {k : ℕ} (hk : k < 16) :
    (firstCoord j (k + 1) - firstCoord j k).1 = -(firstCoord j (k + 1) - firstCoord j k).2 ∧
      3 / 100 ≤ (firstCoord j (k + 1) - firstCoord j k).2 := by
  refine ⟨by linarith [(firstCoord_edge j hk).2 hj], ?_⟩
  rcases hj with ha | hb
  · simp only [firstCoord, if_pos ha]
    interval_cases k <;> norm_num [segmentShare]
  · have ha : startFace j false ≠ 0 := fun h => (startFace_spec j).1 (h.trans hb.symm)
    simp only [firstCoord, if_neg ha, if_pos hb]
    interval_cases k <;> norm_num [segmentShare]

/-- Through the centroid the middle cross sections keep their directions, in one size. -/
theorem exists_midAcross_centre {j : Fin 10} (hj : ThroughCentre j) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 16) :
    ∃ α : ℝ, 0 < α ∧ midAcross j 1 x = α • sectionOne j ∧
      midAcross j Complex.I x = α • sectionI j := by
  obtain ⟨a, ha, hend⟩ : ∃ a : Bool → ℝ, (∀ e, 0 < a e) ∧ ∀ e,
      firstWaypoint.endField j e 1 = a e • sectionOne j ∧
        firstWaypoint.endField j e Complex.I = a e • sectionI j := by
    refine ⟨fun e => 20 * startScale * (chordDepth j (if e then 1 else 0))⁻¹, fun e =>
      mul_pos (by norm_num [startScale]) (inv_pos.2 (chordDepth_pos j _)), fun e => ?_⟩
    rw [endField_firstWaypoint, endField_firstWaypoint, sectionJet_one, sectionJet_I, if_pos hj,
      smul_smul, smul_smul]
    exact ⟨rfl, rfl⟩
  obtain ⟨A, hA0, hA, hB⟩ : ∃ A : ℕ → ℝ, (∀ k, 0 < A k) ∧
      (∀ k, midVertex j 1 k = A k • sectionOne j) ∧
      ∀ k, midVertex j Complex.I k = A k • sectionI j := by
    refine ⟨fun k => if k ≤ 13 then a false else if k = 14 then (a true + a false) / 2 else a true,
      fun k => ?_, fun k => ?_, fun k => ?_⟩
    · dsimp only; split_ifs <;> linarith [ha false, ha true]
    all_goals
      simp only [midVertex, coreField, if_pos hj, (hend false).1, (hend false).2, (hend true).1,
        (hend true).2]
      split_ifs <;> first | omega | module
  obtain ⟨i, l, hi, -, hl, hsum, he⟩ := exists_roundedPolygon_piece (V := E) hx
  have hpos : 0 < ∑ b, l b * pieceCorner A i b := by
    refine (convex_Ioi (0 : ℝ)).sum_mem (fun b _ => hl b) hsum fun b _ => ?_
    by_cases h16 : i < 16 <;> fin_cases b <;> simp [pieceCorner, h16] <;>
      linarith [hA0 (i - 1), hA0 i, hA0 (i + 1)]
  have hscale : ∀ (P : ℕ → E) (v : E), (∀ k, P k = A k • v) →
      roundedPolygon P 16 x = (∑ b, l b * pieceCorner A i b) • v := fun P v hP => by
    rw [he, Finset.sum_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pieceCorner_affine hi (A := 0) (B := v) (S := A)
      (fun k _ _ => by rw [hP, smul_zero, zero_add]) b, smul_zero, zero_add, smul_smul]
  exact ⟨_, hpos, hscale _ _ hA, hscale _ _ hB⟩

/-- At an arc through the centroid the cross sections keep their directions and the turn is
constant. -/
theorem mixedVolume_centre_nonneg {j : Fin 10} (hj : ThroughCentre j) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 16) :
    0 ≤ mixedVolume (deriv (firstWaypoint.axis j) x) (midAcross j 1 x) (midAcross j Complex.I x)
        (firstWaypoint.turnAt j x) ∧ firstWaypoint.turnAt j x ≠ 0 := by
  obtain ⟨α, hα, hmA, hmB⟩ := exists_midAcross_centre hj hx
  have hturn : firstWaypoint.turnAt j x = if j = 1 then 1 else -1 := by
    have hc : ∀ k, firstTurn j k = if j = 1 then 1 else -1 := fun k => by
      have hj' := (throughCentre_iff j).1 hj
      rcases hj' with rfl | rfl | rfl | rfl <;> simp [firstTurn, firstTurnEnd]
    show roundedPolygon (firstTurn j) 16 x = _
    simp [roundedPolygon, hc]
  refine ⟨?_, by rw [hturn]; split_ifs <;> norm_num⟩
  obtain ⟨k, σ, hk, -, hσ, hv⟩ := exists_roundedPolygon_velocity (firstCoord j) hx
  set s := (deriv (firstPath j) x).2
  have hs : deriv (firstPath j) x = (-s, s) ∧ 3 / 100 ≤ s := by
    obtain ⟨h1, h2⟩ := firstCoord_edge_centre hj (k := k) (by omega)
    obtain ⟨h3, h4⟩ := firstCoord_edge_centre hj (k := k + 1) (by omega)
    have e : deriv (firstPath j) x = _ := hv
    simp only [s, e, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    refine ⟨⟨by rw [h1, h3]; ring, trivial⟩, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hσ.2),
      mul_le_mul_of_nonneg_left h4 hσ.1]
  set u := nodeArm (startFace j true) - nodeArm (startFace j false) with hu
  have hc : deriv (firstWaypoint.axis j) x = s • u := by
    rw [(hasDerivAt_firstAxis j x).2.deriv, hs.1, hu, armPlane]
    module
  rw [hc, hturn, hmA, hmB,
    show mixedVolume (s • u) (α • sectionOne j) (α • sectionI j) _ =
      mixedVolume (s • u) (α • (sectionOne j, sectionI j)).1 (α • (sectionOne j, sectionI j)).2 _
      from rfl, mixedVolume_smul]
  refine mul_nonneg (by linarith [hs.2]) ?_
  set g : ℂ := if j = 1 then 1 else -1 with hg
  have e : turnMargin u (α • (sectionOne j, sectionI j)) g s =
      α * (g.re * (eyeHeight * tripleVolume u (sectionOne j) eyeUnit +
        3 / 100 * tripleVolume u (shadowLeft u) (sectionI j)) +
        (s - 3 / 100) * (g.re * tripleVolume u (shadowLeft u) (sectionI j))) := by
    have : g.im = 0 := by rw [hg]; split_ifs <;> simp
    simp [turnMargin, this, tripleVolume]
    ring
  rw [e]
  have key := turn_centre_margins hj
  rw [← hg, ← hu] at key
  exact mul_nonneg hα.le (add_nonneg key.1 (mul_nonneg (by linarith [hs.2]) key.2))

/-- The frame of the eye mixes with the middle cross sections all along. -/
theorem mixedVolume_midAcross_nonneg (j : Fin 10) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) :
    0 ≤ mixedVolume (deriv (firstWaypoint.axis j) x) (midAcross j 1 x) (midAcross j Complex.I x)
        (firstWaypoint.turnAt j x) ∧ firstWaypoint.turnAt j x ≠ 0 := by
  by_cases hj : ThroughCentre j
  · exact mixedVolume_centre_nonneg hj hx
  rcases le_or_gt x (7 / 2) with h | h
  · exact mixedVolume_end_nonneg hj false hx (by simpa using h)
  rcases le_or_gt (25 / 2) x with h' | h'
  · exact mixedVolume_end_nonneg hj true hx (by simpa using h')
  exact mixedVolume_core_nonneg hj ⟨h, h'⟩

/-- A vector across a tube of the first waypoint, from that of the middle stage. -/
theorem across_firstWaypoint (j : Fin 10) (x : ℝ) :
    ∃ τ ∈ Icc (0 : ℝ) 1, ∀ w, firstWaypoint.across j w x = (1 - τ) • midAcross j w x +
      τ • eyeFrame (firstWaypoint.turnAt j x * w) (deriv (firstWaypoint.axis j) x) := by
  rcases le_or_gt x (1 / 2) with h | h
  · refine ⟨endFade x, endFade_mem x, fun w => ?_⟩
    simp [BlockWaypoint.across, midAcross_first j w (show x ≤ 3 / 4 by linarith),
      endFade_of_ge (show 1 / 2 ≤ 16 - x by linarith)]
  rcases le_or_gt x (15 + 1 / 2) with h' | h'
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun w => ?_⟩
    simp [BlockWaypoint.across, endFade_of_ge h.le,
      endFade_of_ge (show 1 / 2 ≤ 16 - x by linarith)]
  · refine ⟨endFade (16 - x), endFade_mem _, fun w => ?_⟩
    simp [BlockWaypoint.across, midAcross_last j w (show 15 + 1 / 4 ≤ x by linarith),
      endFade_of_ge h.le]

/-- The middle stage is carried to the first waypoint. -/
theorem midStage_carried_firstWaypoint : midStage.Carried firstWaypoint.stage := by
  refine BlockStage.carried_of_interpolate (fun v _ k => ?_) (fun v hv j x hx => ?_)
    fun v _ i j x hx y hy he => ?_
  · show Function.Injective ((1 - v) • fderiv ℝ (midStage.node k) 0 +
      v • fderiv ℝ (midStage.node k) 0)
    rw [show (1 - v) • fderiv ℝ (midStage.node k) 0 + v • fderiv ℝ (midStage.node k) 0 =
      fderiv ℝ (midStage.node k) 0 by module]
    exact (fderiv_node_start k).2
  · obtain ⟨f0, f1, f2⟩ := axisDeriv_midStage j x
    obtain ⟨g0, g1, g2⟩ := axisDeriv_of_tube_eq (S := firstWaypoint.stage) (j := j) rfl
      (firstWaypoint.contDiff_axis j) (firstWaypoint.contDiff_across j _)
      (firstWaypoint.contDiff_across j _) x
    obtain ⟨τ, hτ, hac⟩ := across_firstWaypoint j x
    obtain ⟨hM, hg⟩ := mixedVolume_midAcross_nonneg j hx
    have hF := (isForward_firstPath j hx).2
    rw [← (hasDerivAt_firstAxis j x).2.deriv] at hF
    have hS := tripleVolume_pos hF (isSection_midAcross j hx)
    have hvτ : v * τ ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hv.1 hτ.1, mul_le_one₀ hv.2 hτ.1 hτ.2⟩
    have := tripleVolume_blend_pos hvτ hS hM hg (shadow_of_isForward hF)
    simp only [f0, f1, f2, g0, g1, g2, hac, mul_one]
    convert this using 2 <;> module
  · have e : ∀ j x, (1 - v) • midStage.tube j (tubeAxis x) +
        v • firstWaypoint.stage.tube j (tubeAxis x) =
          stereoNode baseNodes 0 + armPlane j (firstPath j x) := fun j x => by
      rw [show firstWaypoint.stage.tube j (tubeAxis x) = firstWaypoint.axis j x from
        axisChart_axis _ _ _ x, (hasDerivAt_firstAxis j x).1,
        show midStage.tube j (tubeAxis x) = _ from midTube_axis j x]
      module
    rw [e, e] at he
    refine mixedPath_meet (v := 1) ⟨zero_le_one, le_rfl⟩ hx hy ?_
    simpa using add_left_cancel he

/-- The first stage is carried to the first waypoint. -/
theorem startStage_carried_firstWaypoint : startStage.Carried firstWaypoint.stage :=
  startStage_carried_midStage.trans midStage_carried_firstWaypoint

end Canon.CraneYetter

end
