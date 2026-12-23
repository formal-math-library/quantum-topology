import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockStart

/-!
# Coordinates and cross sections along the arcs of the first stage

Each arc of the first stage lies in the plane through the centroid and its two nodes. In the
coordinates along the two vectors to the nodes it moves steadily from one node to the other, and
off the centroid it rises in the sum of the coordinates up to the middle and falls after it. Of the
two cross sections the first is in this plane, except at an arc through the centroid, and the
second is across it.

## Main definitions

* `Canon.CraneYetter.nodeArm`, `armPlane`: the vectors from the centroid to the nodes, and the
  plane of two of them;
* `Canon.CraneYetter.chordCoord`: the coordinates of the arc of a chord;
* `Canon.CraneYetter.sectionJet`: the cross sections of the picture of a chord;
* `Canon.CraneYetter.IsForward`, `IsSection`: the velocities and cross sections that make
  positively oriented frames.

## Main results

* `Canon.CraneYetter.tripleVolume_pos`, `isForward_startTime`, `isSection_sectionJet`;
* `Canon.CraneYetter.endField_firstWaypoint`.
-/

open Set Filter Finset Real
open scoped Topology ContDiff

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ### The plane of an arc -/

/-- The vector from the centroid to a node. -/
def nodeArm (k : Fin 5) : E := stereoNode baseNodes k - stereoNode baseNodes 0

theorem nodeArm_eq (k : Fin 5) : nodeArm k =
    ![0, !₂[-32, -3, -37 / 4], !₂[96, -9, -41 / 4], !₂[-16, 21, 199 / 4],
      !₂[-48, -9, -121 / 4]] k := by
  have hB : ∀ i, baseNodes i = baseNodePoints i := fun _ => rfl
  induction k using Fin.cases with
  | zero => simp [nodeArm]
  | succ i =>
    rw [nodeArm, stereoNode_succ, stereoNode_zero, hB, Fin.sum_univ_four]
    ext l
    fin_cases i <;> fin_cases l <;> simp [hB, baseNodePoints] <;> norm_num

theorem baseNodes_sub (i : Fin 4) : baseNodes i - stereoNode baseNodes 0 = nodeArm i.succ := by
  rw [nodeArm, stereoNode_succ]

/-- The plane of two nodes. -/
def armPlane (j : Fin 10) (c : ℝ × ℝ) : E :=
  c.1 • nodeArm (startFace j false) + c.2 • nodeArm (startFace j true)

theorem armPlane_mix (j : Fin 10) (c c' : ℝ × ℝ) (s t : ℝ) :
    armPlane j (s • c + t • c') = s • armPlane j c + t • armPlane j c' := by
  simp [armPlane]
  module

/-- An arc through the centroid. -/
abbrev ThroughCentre (j : Fin 10) : Prop := startFace j false = 0 ∨ startFace j true = 0

instance (j : Fin 10) : Decidable (ThroughCentre j) := inferInstanceAs (Decidable (_ ∨ _))

theorem throughCentre_iff (j : Fin 10) : ThroughCentre j ↔ j = 1 ∨ j = 6 ∨ j = 7 ∨ j = 9 := by
  revert j; unfold ThroughCentre startFace; decide

/-- Off the centroid the first vertex of the triangle of an arc is `0`. -/
theorem arcTriangle_zero_iff (j : Fin 10) : (arcTriangle j 0 = 0 ↔ ¬ThroughCentre j) ∧
    arcTriangle j 1 ≠ 0 ∧ arcTriangle j 2 ≠ 0 := by
  revert j; unfold ThroughCentre startFace; decide

/-- The image of the first cross section. -/
def sectionOne (j : Fin 10) : E := stereoLinear baseNodes (triangleShift (arcTriangle j) 1)

/-- The image of the second cross section. -/
def sectionI (j : Fin 10) : E := stereoLinear baseNodes (triangleShift (arcTriangle j) Complex.I)

theorem sectionOne_eq (j : Fin 10) : sectionOne j = (-2 : ℝ) • nodeArm (arcTriangle j 0) +
    nodeArm (arcTriangle j 1) + nodeArm (arcTriangle j 2) := by
  simp only [sectionOne, stereoLinear_apply, baseNodes_sub]
  fin_cases j <;> simp [arcTriangle, triangleShift, Fin.sum_univ_four, nodeArm_eq 0] <;> module

theorem sectionI_eq (j : Fin 10) :
    sectionI j = (-√3) • (nodeArm (arcTriangle j 1) - nodeArm (arcTriangle j 2)) := by
  have h : (√3)⁻¹ = √3 / 3 := by
    rw [inv_eq_one_div, div_eq_div_iff (by positivity) (by norm_num), one_mul, mul_self_sqrt]
    norm_num
  simp only [sectionI, stereoLinear_apply, baseNodes_sub]
  fin_cases j <;> simp [arcTriangle, triangleShift, Fin.sum_univ_four, h] <;> module

/-- Off the centroid the first cross section is in the plane of the arc. -/
theorem sectionOne_eq_armPlane {j : Fin 10} (hj : ¬ThroughCentre j) :
    sectionOne j = armPlane j (-1, -1) := by
  rw [throughCentre_iff] at hj
  rw [sectionOne_eq]
  ext i
  fin_cases j <;> first
    | exact absurd (by decide) hj
    | (fin_cases i <;>
        simp [armPlane, nodeArm_eq, arcTriangle, startFace, fingerFace, arcEnd, positiveArcEnd,
          Matrix.cons_val] <;> norm_num)

theorem stereoLinear_centreDir_eq (k : Fin 5) :
    stereoLinear baseNodes (centreDir k) = (15 : ℝ) • nodeArm k := by
  rw [stereoLinear_centreDir, nodeArm]

/-! ### Velocities and cross sections -/

/-- Up to the middle a quantity is not negative, after it not positive. -/
def IsRising (x a : ℝ) : Prop := (x ≤ 8 → 0 ≤ a) ∧ (8 ≤ x → a ≤ 0)

/-- A velocity towards the far node, rising up to the middle off the centroid. -/
def IsForward (j : Fin 10) (x : ℝ) : Set E :=
  {c | ∃ α β : ℝ, c = armPlane j (α, β) ∧ α < β ∧
    if ThroughCentre j then α + β = 0 else IsRising x (α + β)}

/-- Cross sections that make positively oriented frames with such velocities. -/
def IsSection (j : Fin 10) (x : ℝ) : Set (E × E) :=
  {W | if ThroughCentre j then
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ W = (α • sectionOne j, β • sectionI j)
    else (∃ p q : ℝ, W.1 = armPlane j (p, q) ∧ 0 < p + q ∧
        (x < 8 → q ≤ p) ∧ (8 < x → p ≤ q)) ∧
      0 < tripleVolume (nodeArm (startFace j true)) (nodeArm (startFace j false)) W.2}

theorem convex_isForward (j : Fin 10) (x : ℝ) : Convex ℝ (IsForward j x) := by
  rintro _ ⟨α, β, rfl, h, h'⟩ _ ⟨α', β', rfl, k, k'⟩ s t hs ht hst
  refine ⟨s * α + t * α', s * β + t * β', ?_, ?_, ?_⟩
  · rw [← armPlane_mix]; simp
  · rcases eq_or_lt_of_le hs with rfl | hs'
    · rw [zero_add] at hst; subst hst; linarith
    · nlinarith [mul_lt_mul_of_pos_left h hs', mul_le_mul_of_nonneg_left k.le ht]
  · have e : s * α + t * α' + (s * β + t * β') = s * (α + β) + t * (α' + β') := by ring
    by_cases hj : ThroughCentre j
    · rw [if_pos hj] at h' k' ⊢; rw [e, h', k']; ring
    · rw [if_neg hj] at h' k' ⊢
      rw [e]
      exact ⟨fun hx => add_nonneg (mul_nonneg hs (h'.1 hx)) (mul_nonneg ht (k'.1 hx)),
        fun hx => by nlinarith [h'.2 hx, k'.2 hx]⟩

theorem tripleVolume_add_smul (a b c c' : E) (s t : ℝ) :
    tripleVolume a b (s • c + t • c') = s * tripleVolume a b c + t * tripleVolume a b c' := by
  simp [tripleVolume]; ring

theorem pos_mix {s t a b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (ha : 0 < a)
    (hb : 0 < b) : 0 < s * a + t * b := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · rw [zero_add] at hst; subst hst; linarith
  · linarith [mul_pos hs' ha, mul_nonneg ht hb.le]

theorem convex_isSection (j : Fin 10) (x : ℝ) : Convex ℝ (IsSection j x) := by
  intro W hW W' hW' s t hs ht hst
  simp only [IsSection, mem_ofPred_eq] at hW hW' ⊢
  by_cases hj : ThroughCentre j
  · rw [if_pos hj] at hW hW' ⊢
    obtain ⟨α, β, hα, hβ, rfl⟩ := hW
    obtain ⟨α', β', hα', hβ', rfl⟩ := hW'
    exact ⟨_, _, pos_mix hs ht hst hα hα', pos_mix hs ht hst hβ hβ', by
      simp [add_smul, mul_smul]⟩
  · rw [if_neg hj] at hW hW' ⊢
    obtain ⟨⟨p, q, e, h, hl, hr⟩, hν⟩ := hW
    obtain ⟨⟨p', q', e', h', hl', hr'⟩, hν'⟩ := hW'
    refine ⟨⟨s * p + t * p', s * q + t * q', ?_, ?_, fun hx => ?_, fun hx => ?_⟩, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, e, e', ← armPlane_mix]; simp
    · linarith [pos_mix hs ht hst h h']
    · nlinarith [hl hx, hl' hx]
    · nlinarith [hr hx, hr' hx]
    · simp only [Prod.snd_add, Prod.smul_snd, tripleVolume_add_smul]
      exact pos_mix hs ht hst hν hν'

theorem tripleVolume_section_pos (j : Fin 10) (hj : ThroughCentre j) :
    0 < tripleVolume (nodeArm (startFace j true) - nodeArm (startFace j false)) (sectionOne j)
      (sectionI j) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [throughCentre_iff] at hj
  rcases hj with rfl | rfl | rfl | rfl <;>
    simp [sectionOne_eq, sectionI_eq, nodeArm_eq, tripleVolume, arcTriangle, startFace,
      fingerFace, arcEnd, positiveArcEnd] <;> nlinarith [h3]

/-- Such velocities and cross sections make positively oriented frames. -/
theorem tripleVolume_pos {j : Fin 10} {x : ℝ} {c : E} {W : E × E} (hc : c ∈ IsForward j x)
    (hW : W ∈ IsSection j x) : 0 < tripleVolume c W.1 W.2 := by
  obtain ⟨α, β, rfl, hαβ, h⟩ := hc
  simp only [IsSection, mem_ofPred_eq] at hW
  by_cases hj : ThroughCentre j
  · rw [if_pos hj] at h hW
    obtain ⟨a, b, ha, hb, rfl⟩ := hW
    obtain rfl : α = -β := by linarith
    have e : tripleVolume (armPlane j (-β, β)) (a • sectionOne j) (b • sectionI j) =
        β * a * b * tripleVolume (nodeArm (startFace j true) - nodeArm (startFace j false))
          (sectionOne j) (sectionI j) := by
      simp [tripleVolume, armPlane]; ring
    rw [e]
    exact mul_pos (mul_pos (mul_pos (by linarith) ha) hb) (tripleVolume_section_pos j hj)
  · rw [if_neg hj] at h hW
    obtain ⟨⟨p, q, e, hpq, hl, hr⟩, hν⟩ := hW
    rw [e]
    have e' : tripleVolume (armPlane j (α, β)) (armPlane j (p, q)) W.2 =
        ((β - α) * (p + q) / 2 + (α + β) * (p - q) / 2) *
          tripleVolume (nodeArm (startFace j true)) (nodeArm (startFace j false)) W.2 := by
      simp [tripleVolume, armPlane]; ring
    have hT : 0 ≤ (α + β) * (p - q) := by
      rcases lt_trichotomy x 8 with hx | rfl | hx
      · exact mul_nonneg (h.1 hx.le) (by linarith [hl hx])
      · rw [le_antisymm (h.2 le_rfl) (h.1 le_rfl)]; simp
      · exact mul_nonneg_of_nonpos_of_nonpos (h.2 hx.le) (by linarith [hr hx])
    rw [e']
    refine mul_pos ?_ hν
    linarith [mul_pos (sub_pos.2 hαβ) hpq]

/-! ### The coordinates of the arc of a chord -/

/-- The share of the segment from the centroid that the picture of a chord has covered. -/
def chordShare (s : ℝ) : ℝ := 15 * s / (chordWidth s + 20 - 25 * s)

theorem chordShare_den_pos (s : ℝ) : 0 < chordWidth s + 20 - 25 * s := by
  linarith [(le_chordWidth s).2]

theorem hasDerivAt_chordShare (s : ℝ) : ∃ g > 0, HasDerivAt chordShare g s := by
  have hd := (((hasDerivAt_id' s).const_mul (15 : ℝ)).fun_div
    (((hasDerivAt_chordWidth s).add_const 20).fun_sub ((hasDerivAt_id' s).const_mul (25 : ℝ)))
    (chordShare_den_pos s).ne')
  refine ⟨_, ?_, hd⟩
  refine div_pos ?_ (pow_pos (chordShare_den_pos s) 2)
  have hR := chordWidth_pos s
  have key : 0 < chordWidth s ^ 2 + 20 * chordWidth s - s * (500 * (2 * s - 1)) := by
    nlinarith [sq_chordWidth s, twelve_le_chordWidth s, (le_chordWidth s).2]
  have : s * (500 * (2 * s - 1) / chordWidth s) < chordWidth s + 20 := by
    rw [← mul_div_assoc, div_lt_iff₀ hR]
    linarith
  linarith

theorem chordWidth_one_sub (s : ℝ) : chordWidth (1 - s) = chordWidth s := by
  rw [chordWidth, chordWidth]; congr 1; ring

theorem chordWidth_zero : chordWidth 0 = 20 := by
  rw [chordWidth, Real.sqrt_eq_iff_eq_sq] <;> norm_num

theorem chordShare_zero : chordShare 0 = 0 := by simp [chordShare]

theorem chordShare_one : chordShare 1 = 1 := by
  rw [chordShare, show (1 : ℝ) = 1 - 0 by norm_num, chordWidth_one_sub, chordWidth_zero]
  norm_num

/-- The coordinates of the picture of a chord in the plane of its nodes. -/
def chordCoord (j : Fin 10) (s : ℝ) : ℝ × ℝ :=
  if startFace j false = 0 then (1 - chordShare s, chordShare s)
  else if startFace j true = 0 then (chordShare (1 - s), 1 - chordShare (1 - s))
  else (15 * (1 - s) / (chordWidth s - 5), 15 * s / (chordWidth s - 5))

/-- The picture of a chord in its coordinates. -/
theorem stereoMap_chordDir_coord (j : Fin 10) (s : ℝ) :
    stereoMap baseNodes (chordDir (startFace j false) (startFace j true) (arcTriangle j) (s, 0)) =
      stereoNode baseNodes 0 + armPlane j (chordCoord j s) := by
  obtain ⟨hab, -⟩ := startFace_spec j
  rw [stereoMap_chordDir_zero baseNodes hab]
  rw [chordCoord]
  split_ifs with ha hb
  · have hb : startFace j true ≠ 0 := fun h => hab (ha.trans h.symm)
    simp only [armPlane, ha, nodeArm, centreDir, ↓reduceIte, if_neg (Ne.symm hb), sub_self,
      smul_zero, zero_add, smul_smul, chordShare]
    rw [show chordWidth s - 5 * ((1 - s) * -4 + s * 1) = chordWidth s + 20 - 25 * s by ring]
    module
  · simp only [armPlane, hb, nodeArm, centreDir, ↓reduceIte, if_neg (Ne.symm ha), sub_self,
      smul_zero, add_zero, smul_smul, chordShare, chordWidth_one_sub]
    rw [show chordWidth s - 5 * ((1 - s) * 1 + s * -4) = chordWidth s + 20 - 25 * (1 - s) by ring]
    module
  · simp only [armPlane, nodeArm, centreDir, if_neg (Ne.symm ha), if_neg (Ne.symm hb)]
    rw [show chordWidth s - 5 * ((1 - s) * 1 + s * 1) = chordWidth s - 5 by ring]
    module

/-- The coordinates move forward, rising up to the middle off the centroid. -/
theorem hasDerivAt_chordCoord (j : Fin 10) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ d : ℝ × ℝ, HasDerivAt (chordCoord j) d s ∧ d.1 < d.2 ∧
      (ThroughCentre j → d.1 + d.2 = 0) ∧
      (¬ThroughCentre j → ∃ k > 0, d.1 + d.2 = k * (1 - 2 * s)) := by
  unfold ThroughCentre
  by_cases ha : startFace j false = 0
  · obtain ⟨g, hg, hd⟩ := hasDerivAt_chordShare s
    refine ⟨(-g, g), ?_, by simp; linarith, fun _ => by simp, fun h => absurd (.inl ha) h⟩
    unfold chordCoord
    simp only [if_pos ha]
    exact (hd.const_sub 1).prodMk hd
  by_cases hb : startFace j true = 0
  · obtain ⟨g, hg, hd⟩ := hasDerivAt_chordShare (1 - s)
    refine ⟨(-g, g), ?_, by simp; linarith, fun _ => by simp, fun h => absurd (.inr hb) h⟩
    unfold chordCoord
    simp only [if_neg ha, if_pos hb]
    have h := hd.comp s ((hasDerivAt_id' s).const_sub 1)
    simp only [mul_neg, mul_one] at h
    simpa using h.prodMk (h.const_sub 1)
  have hR := twelve_le_chordWidth s
  have hR' := chordWidth_le hs
  set R := chordWidth s
  set D := 500 * (2 * s - 1) / R with hD
  have hne : R - 5 ≠ 0 := by linarith
  refine ⟨((15 * -1 * (R - 5) - 15 * (1 - s) * D) / (R - 5) ^ 2,
    (15 * 1 * (R - 5) - 15 * s * D) / (R - 5) ^ 2), ?_, ?_, fun h => ?_, fun _ => ?_⟩
  · unfold chordCoord
    simp only [if_neg ha, if_neg hb]
    exact ((((hasDerivAt_id s).const_sub 1).const_mul 15).fun_div
      ((hasDerivAt_chordWidth s).sub_const 5) hne).prodMk
      (((hasDerivAt_id s).const_mul 15).fun_div ((hasDerivAt_chordWidth s).sub_const 5) hne)
  · refine (div_lt_div_iff_of_pos_right (by positivity)).2 ?_
    have hRD : R * D = 500 * (2 * s - 1) := by rw [hD]; field_simp
    nlinarith [sq_chordWidth s]
  · exact absurd h (by simp [ha, hb])
  · refine ⟨15 * 500 / (R * (R - 5) ^ 2), by positivity, ?_⟩
    rw [hD]
    field_simp
    ring

theorem chordCoord_ends (j : Fin 10) : chordCoord j 0 = (1, 0) ∧ chordCoord j 1 = (0, 1) := by
  have h1 : chordWidth 1 = 20 := by
    rw [show (1 : ℝ) = 1 - 0 by norm_num, chordWidth_one_sub, chordWidth_zero]
  constructor <;>
    (rw [chordCoord]; split_ifs <;>
      norm_num [chordShare_zero, chordShare_one, chordWidth_zero, h1])

/-- The velocity of the arc of the first stage. -/
theorem isForward_startTime (j : Fin 10) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) :
    ∃ d : ℝ × ℝ, HasDerivAt (fun y => chordCoord j (startTime y)) d x ∧ d.1 < d.2 ∧
      armPlane j d ∈ IsForward j x := by
  obtain ⟨hs, hside⟩ := startTime_mem hx
  obtain ⟨d, hd, hlt, hz, ht⟩ := hasDerivAt_chordCoord j hs
  have hσ := deriv_startTime_pos hx
  have hσ' : HasDerivAt startTime (deriv startTime x) x :=
    ((contDiffAt_startTime (Icc_subset_Icc (by norm_num) (by norm_num) hx)).differentiableAt
      (by simp)).hasDerivAt
  set r := deriv startTime x
  have hlt' : (r • d).1 < (r • d).2 := mul_lt_mul_of_pos_left hlt hσ
  refine ⟨r • d, hd.scomp x hσ', hlt', _, _, rfl, hlt', ?_⟩
  simp only [smul_eq_mul, ← mul_add]
  by_cases hj : ThroughCentre j
  · rw [if_pos hj, hz hj, mul_zero]
  · rw [if_neg hj]
    obtain ⟨k, hk, e⟩ := ht hj
    rw [e]
    rcases lt_trichotomy x 8 with h | rfl | h
    · exact ⟨fun _ => mul_nonneg hσ.le (mul_nonneg hk.le
        (nonneg_of_mul_nonneg_left hside (sub_pos.2 h))), fun h' => absurd h' (not_le.2 h)⟩
    · simp [IsRising, startTime_half]
    · refine ⟨fun h' => absurd h' (not_le.2 h), fun _ => ?_⟩
      have : 1 - 2 * startTime x ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos hσ.le (mul_nonpos_of_nonneg_of_nonpos hk.le this)

/-! ### The cross sections -/

/-- The depth of the middle of a chord. -/
def chordDepth (j : Fin 10) (s : ℝ) : ℝ :=
  chordWidth s - 5 * ((1 - s) * centreDir (startFace j false) 0 +
    s * centreDir (startFace j true) 0)

/-- The derivative of the picture of a widened chord across it. -/
def sectionJet (j : Fin 10) (s : ℝ) (w : ℂ) : E :=
  (chordDepth j s)⁻¹ • stereoLinear baseNodes (triangleShift (arcTriangle j) w) +
    (5 * triangleShift (arcTriangle j) w 0 / chordDepth j s ^ 2) •
      ((15 : ℝ) • armPlane j (1 - s, s))

theorem stereoDepth_chord (j : Fin 10) (s : ℝ) :
    stereoDepth (chordDir (startFace j false) (startFace j true) (arcTriangle j) (s, 0)) =
      chordDepth j s := by
  rw [chordDir_zero, stereoDepth, sum_sq_chord (startFace_spec j).1, chordDepth, chordWidth]

theorem chordDepth_pos (j : Fin 10) (s : ℝ) : 0 < chordDepth j s :=
  stereoDepth_chord j s ▸ stereoDepth_chordDir_pos (startFace_spec j).1 (startFace_notMem j false)
    (startFace_notMem j true) (startFace_spec j).2 s (by simp)

/-- Across a chord the picture has the section jet as derivative. -/
theorem hasDerivAt_stereoMap_chordDir (j : Fin 10) (s : ℝ) (w : ℂ) :
    HasDerivAt (fun t : ℝ => stereoMap baseNodes
      (chordDir (startFace j false) (startFace j true) (arcTriangle j) (s, t • w)))
      (sectionJet j s w) 0 := by
  obtain ⟨hab, hq⟩ := startFace_spec j
  set a := startFace j false
  set b := startFace j true
  set q := arcTriangle j
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_stereoMap baseNodes
    (z := chordDir a b q (s, 0)) (by rw [stereoDepth_chord]; exact chordDepth_pos j s)
  have hp : HasDerivAt (fun t : ℝ => ((s, t • w) : ℝ × ℂ)) (0, w) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) s).prodMk ((hasDerivAt_id' (0 : ℝ)).smul_const w)
  have h := (hasFDerivAt_chordDir (a := a) (b := b) (q := q) (s, 0)).comp_hasDerivAt_of_eq 0 hp
    (by simp)
  refine (hD.comp_hasDerivAt_of_eq 0 h (by simp)).congr_deriv ?_
  have hdot : ∑ u, chordDir a b q (s, 0) u * chordDeriv a b q (0, w) u = 0 := by
    have e : ∀ u, chordDir a b q (s, 0) u * chordDeriv a b q (0, w) u = triangleShift q w u := by
      intro u
      by_cases hu : u ∈ Set.range q
      · obtain ⟨i, rfl⟩ := hu
        simp [chordDir, chordDeriv, triangleShift_zero, centreDir,
          show q i ≠ a from fun e => startFace_notMem j false ⟨i, e⟩,
          show q i ≠ b from fun e => startFace_notMem j true ⟨i, e⟩]
      · simp [chordDir, chordDeriv, triangleShift_eq_zero hu]
    simp only [e, sum_triangleShift hq]
  have hd : chordDeriv a b q (0, w) = triangleShift q w := funext fun u => by simp [chordDeriv]
  rw [hDv, stereoDepth_chord, ← sum_div, hdot, zero_div, mul_zero, hd, sectionJet]
  have hz : stereoLinear baseNodes (chordDir a b q (s, 0)) = (15 : ℝ) • armPlane j (1 - s, s) := by
    rw [chordDir_zero, show (fun u => (1 - s) * centreDir a u + s * centreDir b u) =
      (1 - s) • centreDir a + s • centreDir b from rfl, map_add, map_smul, map_smul,
      stereoLinear_centreDir_eq, stereoLinear_centreDir_eq, armPlane]
    module
  rw [hz]
  module

theorem sectionJet_I (j : Fin 10) (s : ℝ) :
    sectionJet j s Complex.I = (chordDepth j s)⁻¹ • sectionI j := by
  have h : triangleShift (arcTriangle j) Complex.I 0 = 0 := by
    revert j; simp [Fin.forall_fin_succ, arcTriangle, triangleShift]
  simp [sectionJet, sectionI, h]

theorem sectionJet_one (j : Fin 10) (s : ℝ) : sectionJet j s 1 =
    if ThroughCentre j then (chordDepth j s)⁻¹ • sectionOne j else
      armPlane j ((50 * (1 - s) / chordDepth j s - 1) / chordDepth j s,
        (50 * s / chordDepth j s - 1) / chordDepth j s) := by
  obtain ⟨h0, h1, h2⟩ := arcTriangle_zero_iff j
  split_ifs with hj
  · have h : triangleShift (arcTriangle j) 1 0 = 0 := by
      simp [triangleShift, Ne.symm (mt h0.1 (not_not.2 hj)), Ne.symm h1, Ne.symm h2]
    simp [sectionJet, sectionOne, h]
  · have h : triangleShift (arcTriangle j) 1 0 = 2 / 3 := by
      simp [triangleShift, (h0.2 hj).symm]
    rw [sectionJet, ← sectionOne, sectionOne_eq_armPlane hj, h]
    simp only [armPlane]
    module

theorem tripleVolume_sectionI_pos {j : Fin 10} (hj : ¬ThroughCentre j) :
    0 < tripleVolume (nodeArm (startFace j true)) (nodeArm (startFace j false)) (sectionI j) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [throughCentre_iff] at hj
  fin_cases j <;> first
    | exact absurd (by decide) hj
    | (simp [sectionI_eq, nodeArm_eq, tripleVolume, arcTriangle, startFace, fingerFace, arcEnd,
        positiveArcEnd]; nlinarith [h3])

/-- The cross sections of the picture of a chord, in any positive size. -/
theorem isSection_sectionJet (j : Fin 10) {x s r : ℝ} (hr : 0 < r) (hs : s ∈ Icc (0 : ℝ) 1)
    (hl : x < 8 → 2 * s ≤ 1) (hg : 8 < x → 1 ≤ 2 * s) :
    (r • sectionJet j s 1, r • sectionJet j s Complex.I) ∈ IsSection j x := by
  have hd := chordDepth_pos j s
  simp only [IsSection, mem_ofPred_eq, sectionJet_one, sectionJet_I, smul_smul]
  by_cases hj : ThroughCentre j
  · rw [if_pos hj, if_pos hj, smul_smul]
    exact ⟨_, _, by positivity, by positivity, rfl⟩
  · rw [if_neg hj, if_neg hj]
    have hd15 : chordDepth j s ≤ 15 := by
      obtain ⟨ha, hb⟩ := not_or.1 hj
      have e : chordDepth j s = chordWidth s - 5 := by
        simp [chordDepth, centreDir, Ne.symm ha, Ne.symm hb]
      linarith [chordWidth_le hs]
    set d := chordDepth j s
    refine ⟨⟨r * ((50 * (1 - s) / d - 1) / d), r * ((50 * s / d - 1) / d), ?_, ?_, fun hx => ?_,
      fun hx => ?_⟩, ?_⟩
    · simp only [armPlane]; module
    · have : 0 < 50 / d - 2 := by
        rw [sub_pos, lt_div_iff₀ hd]; linarith
      have e : r * ((50 * (1 - s) / d - 1) / d) + r * ((50 * s / d - 1) / d) =
          r * (50 / d - 2) / d := by ring
      rw [e]; positivity
    · gcongr
      linarith [hl hx]
    · gcongr
      linarith [hg hx]
    · have e : tripleVolume (nodeArm (startFace j true)) (nodeArm (startFace j false))
          ((r * d⁻¹) • sectionI j) = r * d⁻¹ * tripleVolume (nodeArm (startFace j true))
            (nodeArm (startFace j false)) (sectionI j) := by
        simp [tripleVolume]; ring
      rw [e]
      exact mul_pos (by positivity) (tripleVolume_sectionI_pos hj)

/-- The legs of the first waypoint cross it as the picture of the chord does at its end. -/
theorem endField_firstWaypoint (j : Fin 10) (e : Bool) (w : ℂ) :
    firstWaypoint.endField j e w =
      (20 * startScale) • sectionJet j (if e then 1 else 0) w := by
  set f := startFace j e with hf
  have hq : ∀ i, arcTriangle j i =
      f.succAbove ((strandFace true (endSlot j e)).succAbove i) := (succAbove_strandFace j e).2
  have hnm : f ∉ Set.range (arcTriangle j) := startFace_notMem j e
  have hS : nodeShift f (legSection (endSlot j e) w) = triangleShift (arcTriangle j) w := by
    funext u
    rcases Fin.eq_self_or_eq_succAbove f u with rfl | ⟨i, rfl⟩
    · simp [nodeShift, triangleShift_eq_zero hnm]
    · simp only [nodeShift, LinearMap.coe_mk, AddHom.coe_mk, Fin.insertNth_apply_succAbove,
        nodeCoord_legSection]
      rcases Fin.eq_self_or_eq_succAbove (strandFace true (endSlot j e)) i with rfl | ⟨l, rfl⟩
      · have : f.succAbove (strandFace true (endSlot j e)) ∉ Set.range (arcTriangle j) := by
          rintro ⟨l, hl⟩
          rw [hq l] at hl
          exact Fin.succAbove_ne _ l (Fin.succAbove_right_injective hl)
        simp [triangleShift_eq_zero this, triangleLift]
      · rw [show f.succAbove ((strandFace true (endSlot j e)).succAbove l) = arcTriangle j l from
          (hq l).symm]
        simp only [triangleShift, (startFace_spec j).2.eq_iff, triangleLift,
          Fin.insertNth_apply_succAbove]
        fin_cases l <;> simp <;> ring
  have hR : chordWidth (if e then 1 else 0) = 20 := by
    cases e
    · simp [chordWidth_zero]
    · rw [show (if true = true then (1 : ℝ) else 0) = 1 - 0 by norm_num, chordWidth_one_sub,
        chordWidth_zero]
  have hd : chordDepth j (if e then 1 else 0) = 20 - 5 * centreDir f 0 := by
    rw [chordDepth, hR, hf]; cases e <;> simp
  have hp : armPlane j (1 - (if e then 1 else 0), if e then 1 else 0) = nodeArm f := by
    rw [hf]; cases e <;> simp [armPlane]
  rw [BlockWaypoint.endField, show firstWaypoint.frame (arcEnd true j e).1 =
    fun i => startScale • nodeJet baseNodes f (EuclideanSpace.single i 1) from rfl,
    frameMap_nodeJet, mul_comm, mul_smul]
  refine congrArg (startScale • ·) ?_
  rw [sectionJet, hd, hp, nodeJet]
  by_cases h0 : f = 0
  · have h : triangleShift (arcTriangle j) w 0 = 0 := triangleShift_eq_zero (h0 ▸ hnm) w
    rw [if_pos h0, LinearMap.smul_apply, LinearMap.comp_apply, hS, h]
    simp only [centreDir, h0, ↓reduceIte]
    module
  · simp only [if_neg h0, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply, hS, centreDir, if_neg (Ne.symm h0),
      nodeArm]
    module

end Canon.CraneYetter

end
