/-
The regions in the tail of a finger drawn in a diagram.
-/
import Canon.Lemmas.FloerAnalysis.BP.PlanePolygon
import Canon.Lemmas.FloerAnalysis.HS.StraighteningCoordinates
import Canon.Lemmas.Sutured.NotTaut.FingerProfile

/-!
# The regions in the tail of a finger

Let a disc in a diagram show a finger: the lower circles are verticals at finitely many levels
between `0` and `1` and the upper ones the graph of the bump.  At an end of a segment the distance
to the graph and to the level are coordinates whose orientation is that of the disc, so they give
a positive crossing chart.  The parts of the finger between neighbouring levels are squares and
the part beyond the last level is a bigon.

## Main definitions

* `Sutured.fingerEnd`: an end of the segment at a level.
* `Sutured.IsFingerPicture`: a disc that shows a finger.
* `Sutured.IsLevelGap`, `Sutured.fingerSlab`: neighbouring levels and the part between them.

## Main results

* `Sutured.IsFingerPicture.exists_corner`: the positive chart at an end of a segment.
* `Sutured.IsFingerPicture.isPolygonRegion_slab`: the squares and the bigon.
-/

open Set Function Metric Topology Filter
open FloerAnalysis Manifold3 HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

/-- The bump is even. -/
theorem fingerProfile_neg (y : ℝ) : fingerProfile (-y) = fingerProfile y := by
  rw [fingerProfile, fingerProfile, neg_sq]

/-- The bump decreases away from the origin. -/
theorem fingerProfile_le_of_sq_le {y y' : ℝ} (h : y' ^ 2 ≤ y ^ 2) :
    fingerProfile y ≤ fingerProfile y' :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (expNegInvGlue.monotone (by linarith)) (Real.exp_pos 1).le) (by norm_num)

/-- The bump is above a level between the meeting points, and there only. -/
theorem lt_fingerProfile_iff {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (3 / 2)) {y : ℝ} :
    (c < fingerProfile y ↔ |y| < fingerHeight c) ∧
      (c ≤ fingerProfile y ↔ |y| ≤ fingerHeight c) := by
  have hval : fingerProfile (fingerHeight c) = c := (fingerProfile_eq_iff hc).2 (Or.inl rfl)
  have h0 := (fingerHeight_spec hc).1.1
  have habs : fingerProfile |y| = fingerProfile y := by
    rcases abs_choice y with e | e <;> rw [e]
    exact fingerProfile_neg y
  have key : c < fingerProfile y ↔ |y| < fingerHeight c := by
    refine ⟨fun h => lt_of_not_ge fun hle => h.not_ge ?_, fun h => lt_of_le_of_ne ?_ fun e => ?_⟩
    · rw [← habs, ← hval]
      exact fingerProfile_le_of_sq_le (pow_le_pow_left₀ h0.le hle 2)
    · rw [← habs, ← hval]
      exact fingerProfile_le_of_sq_le (pow_le_pow_left₀ (abs_nonneg y) h.le 2)
    · rcases (fingerProfile_eq_iff hc).1 e.symm with rfl | rfl <;>
        simp [abs_of_pos h0] at h
  refine ⟨key, ?_⟩
  rw [le_iff_lt_or_eq, key, eq_comm, fingerProfile_eq_iff hc, le_iff_lt_or_eq]
  exact or_congr_right (abs_eq h0.le).symm

/-- At the meeting points the bump is strictly monotone: its slope is not zero, with the sign of
the way to the origin. -/
theorem exists_hasDerivAt_fingerProfile {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (3 / 2)) (b : Bool) :
    ∃ k : ℝ, 0 < (if b then (1 : ℝ) else -1) * k ∧
      HasDerivAt fingerProfile k (if b then -fingerHeight c else fingerHeight c) := by
  obtain ⟨⟨h0, h1⟩, -⟩ := fingerHeight_spec hc
  set v := if b then -fingerHeight c else fingerHeight c with hv
  have hv2 : |v| < 1 / 2 := by cases b <;> simpa [hv, abs_of_pos h0] using h1
  have hD : 0 < 1 - 4 * v ^ 2 := by nlinarith [sq_lt_sq' (abs_lt.1 hv2).1 (abs_lt.1 hv2).2]
  set E := Real.exp (1 - (1 - 4 * v ^ 2)⁻¹)
  have hd : HasDerivAt (fun y : ℝ => 3 / 2 * Real.exp (1 - (1 - 4 * y ^ 2)⁻¹))
      (3 / 2 * (E * -(8 * v / (1 - 4 * v ^ 2) ^ 2))) v := by
    have h : HasDerivAt (fun y : ℝ => 1 - (1 - 4 * y ^ 2)⁻¹)
        (-(- -(4 * ((2 : ℕ) * v ^ (2 - 1))) / (1 - 4 * v ^ 2) ^ 2)) v :=
      ((((hasDerivAt_pow 2 v).const_mul (4 : ℝ)).const_sub 1).inv hD.ne').const_sub 1
    exact (h.exp.const_mul (3 / 2 : ℝ)).congr_deriv (by simp [E]; ring)
  refine ⟨_, ?_, hd.congr_of_eventuallyEq ?_⟩
  · have hpos : 0 < 3 / 2 * (E * (8 * fingerHeight c / (1 - 4 * v ^ 2) ^ 2)) := by positivity
    cases b <;> simp only [hv, Bool.false_eq_true, if_false, if_true] at hpos ⊢ <;>
      ring_nf at hpos ⊢ <;> linarith
  · filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hv2] with y hy
    exact fingerProfile_of_lt hy

/-- The signs of the coordinates in the quarters. -/
theorem sector_signs {i : ZMod 4} {w : ℂ} (hw : w ∈ sector i) :
    (0 < w.re ↔ i = 0 ∨ i = 3) ∧ (0 < w.im ↔ i = 0 ∨ i = 1) ∧ (w.im < 0 ↔ i = 2 ∨ i = 3) := by
  obtain ⟨-, hre, him⟩ := (mem_sector_iff i w).1 hw
  rcases quarter_cases i with rfl | rfl | rfl | rfl <;>
    norm_num [show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl,
      show (1 : ZMod 4).val = 1 from rfl] at hre him ⊢ <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    first
      | linarith
      | exact iff_of_false (by linarith) (by decide)

/-- An end of the segment at a level: `false` is the upper one. -/
def fingerEnd (s : ℝ) (b : Bool) : ℂ :=
  ⟨s, if b then -fingerHeight s else fingerHeight s⟩

/-- The part of the finger between two levels. -/
def fingerSlab (a b : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo a b ∧ z.re < fingerProfile z.im}

/-- Two neighbours among the levels; `2` stands for the tip. -/
structure IsLevelGap (L : Finset ℝ) (a b : ℝ) : Prop where
  left : a ∈ L
  right : b = 2 ∨ b ∈ L
  lt : a < b
  notMem : ∀ s ∈ L, s ∉ Ioo a b

/-- A point off the levels and beyond one of them lies in a gap. -/
theorem exists_levelGap {L : Finset ℝ} {c x : ℝ} (hc : c ∈ L) (hcx : c < x) (hx : x < 2)
    (hxL : x ∉ L) : ∃ a b, IsLevelGap L a b ∧ c ≤ a ∧ x ∈ Ioo a b := by
  classical
  set A := L.filter (· < x)
  set B := insert (2 : ℝ) (L.filter (x < ·))
  have hA : A.Nonempty := ⟨c, Finset.mem_filter.2 ⟨hc, hcx⟩⟩
  have hB : B.Nonempty := Finset.insert_nonempty _ _
  obtain ⟨haL, hax⟩ := Finset.mem_filter.1 (A.max'_mem hA)
  have hxb : x < B.min' hB := (B.lt_min'_iff hB).2 fun y hy => by
    rcases Finset.mem_insert.1 hy with rfl | hy
    exacts [hx, (Finset.mem_filter.1 hy).2]
  refine ⟨A.max' hA, B.min' hB, ⟨haL, ?_, hax.trans hxb, fun s hs hI => ?_⟩,
    A.le_max' c (Finset.mem_filter.2 ⟨hc, hcx⟩), hax, hxb⟩
  · exact (Finset.mem_insert.1 (B.min'_mem hB)).imp id fun h => (Finset.mem_filter.1 h).1
  · rcases lt_trichotomy s x with h | rfl | h
    · exact (A.le_max' s (Finset.mem_filter.2 ⟨hs, h⟩)).not_gt hI.1
    · exact hxL hs
    · exact (B.min'_le s (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hs, h⟩))).not_gt hI.2

/-- The part of the finger between two levels is a disc with closure bounded by the levels and
the graph. -/
theorem exists_fingerSlab_disc {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) (3 / 2)) (hab : a < b) :
    ∃ E : ℂ → ℂ, ContinuousOn E (closedBall 0 1) ∧ InjOn E (closedBall 0 1) ∧
      E '' ball 0 1 = fingerSlab a b ∧
      E '' closedBall 0 1 = {z : ℂ | z.re ∈ Icc a b ∧ z.re ≤ fingerProfile z.im} ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, (E ζ).im = fingerHeight a * ζ.im ∧
        (0 ≤ ζ.re → (E ζ).re = min (fingerProfile (fingerHeight a * ζ.im)) b) ∧
        (ζ.re ≤ 0 → (E ζ).re = a) := by
  obtain ⟨⟨hh, -⟩, -⟩ := fingerHeight_spec ha
  set k := fingerHeight a
  set r : ℝ → ℝ := fun v => min (fingerProfile (k * v)) b with hr
  have hend : fingerProfile k = a := (fingerProfile_eq_iff ha).2 (Or.inl rfl)
  have hlt : ∀ v ∈ Ioo (-1 : ℝ) 1, a < r v := fun v hv => by
    refine lt_min ((lt_fingerProfile_iff ha).1.2 ?_) hab
    rw [abs_mul, abs_of_pos hh]
    exact mul_lt_of_lt_one_right hh (abs_lt.2 hv)
  have he : a = r (-1) ∧ a = r 1 := by
    simp only [hr, mul_neg, mul_one, fingerProfile_neg, hend, min_eq_left hab.le, and_self]
  obtain ⟨hi, hcl, hop, hsph⟩ := BP.graphMap_spec (l := fun _ => a) hh hlt he
  have hky : ∀ y : ℝ, k * (y / k) = y := fun y => mul_div_cancel₀ y hh.ne'
  have hc : Continuous r :=
    (contDiff_fingerProfile.continuous.comp (continuous_const.mul continuous_id)).min
      continuous_const
  refine ⟨_, BP.continuousOn_graphMap continuous_const hc he, hi, ?_, ?_, fun ζ hζ => ?_⟩
  · rw [hop]
    ext z
    simp only [fingerSlab, mem_ofPred_eq, hr, hky, lt_min_iff, mem_Ioo, div_lt_one hh,
      lt_div_iff₀ hh, neg_one_mul]
    exact ⟨fun h => ⟨⟨h.2.1, h.2.2.2⟩, h.2.2.1⟩, fun h =>
      ⟨abs_lt.1 ((lt_fingerProfile_iff ha).1.1 (h.1.1.trans h.2)), h.1.1, h.2, h.1.2⟩⟩
  · rw [hcl]
    ext z
    simp only [mem_ofPred_eq, hr, hky, le_min_iff, mem_Icc, div_le_one hh, le_div_iff₀ hh,
      neg_one_mul]
    exact ⟨fun h => ⟨⟨h.2.1, h.2.2.2⟩, h.2.2.1⟩, fun h =>
      ⟨abs_le.1 ((lt_fingerProfile_iff ha).2.1 (h.1.1.trans h.2)), h.1.1, h.2, h.1.2⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hsph ζ hζ
    exact ⟨((div_eq_iff hh.ne').1 h1).trans (mul_comm _ _), h2, h3⟩

/-- The disc `φ` on `U` shows a finger of the upper circle `j`: around the closed finger the
lower circles are the verticals at the levels and the upper ones the graph of the bump. -/
structure IsFingerPicture (D : PointedDiagram) (φ : ℂ → D.Surface) (U : Set ℂ) (L : Finset ℝ)
    (j : Fin D.d) : Prop where
  isDisc : BP.IsDisc φ U
  closedStrip_subset : closedFingerStrip ⊆ U
  levels_subset : (L : Set ℝ) ⊆ Ioo 0 1
  mem_lower : ∀ z ∈ U, φ z ∈ circleSet D.lower ↔ z.re ∈ L
  mem_upper : ∀ z ∈ U, ∀ i,
    φ z ∈ range (D.upper i) ↔ i = j ∧ z.re = fingerProfile z.im

namespace IsFingerPicture

variable {D : PointedDiagram} {φ : ℂ → D.Surface} {U : Set ℂ} {L : Finset ℝ} {j : Fin D.d}
  (P : IsFingerPicture D φ U L j)

include P

/-- In the rectangle the upper circles are the graph. -/
theorem mem_upper_iff {z : ℂ} (hz : z ∈ U) :
    φ z ∈ circleSet D.upper ↔ z.re = fingerProfile z.im :=
  ⟨fun h => by obtain ⟨i, hi⟩ := mem_iUnion.1 h; exact ((P.mem_upper z hz i).1 hi).2,
    fun h => mem_iUnion.2 ⟨j, (P.mem_upper z hz j).2 ⟨rfl, h⟩⟩⟩

/-- The levels are below the height of the bump. -/
theorem level_mem {s : ℝ} (hs : s ∈ L) : s ∈ Ioo (0 : ℝ) (3 / 2) :=
  ⟨(P.levels_subset hs).1, (P.levels_subset hs).2.trans (by norm_num)⟩

/-- An end of a segment lies in the rectangle, on a lower circle and on the graph. -/
theorem fingerEnd_spec {s : ℝ} (hs : s ∈ L) (b : Bool) :
    fingerEnd s b ∈ U ∧ fingerProfile (fingerEnd s b).im = s := by
  obtain ⟨h0, h1⟩ := P.levels_subset hs
  obtain ⟨⟨hh0, hh1⟩, -⟩ := fingerHeight_spec (P.level_mem hs)
  have hv : fingerProfile (fingerEnd s b).im = s :=
    (fingerProfile_eq_iff (P.level_mem hs)).2 (by cases b <;> simp [fingerEnd])
  exact ⟨P.closedStrip_subset ⟨h0.le, hv.ge,
    by cases b <;> simpa [fingerEnd, abs_of_pos hh0] using hh1.le⟩, hv⟩

/-- **The positive chart at an end of a segment.**  Its quarters `0` and `3` are inside the
finger; the quarters `0` and `1` are beyond the level at the upper end and before it at the
lower one. -/
theorem exists_corner {s : ℝ} (hs : s ∈ L) (b : Bool) {N : Set ℂ}
    (hN : N ∈ 𝓝 (fingerEnd s b)) :
    ∃ Ψ : OpenPartialHomeomorph D.Surface ℂ, IsStraightening 1 (φ (fingerEnd s b)) Ψ ∧
      (∀ x ∈ Ψ.source, (x ∈ circleSet D.lower ↔ (Ψ x).im = 0) ∧
        (x ∈ circleSet D.upper ↔ (Ψ x).re = 0)) ∧
      ∀ i : ZMod 4, ∃ z ∈ N, z ∈ U ∧ φ z = quadrantPoint (CornerChart.onUniv Ψ) i ∧
        φ z ∉ circleSet D.lower ∪ circleSet D.upper ∧
        (z.re < fingerProfile z.im ↔ i = 0 ∨ i = 3) ∧
        (s < z.re ↔ if b then i = 2 ∨ i = 3 else i = 0 ∨ i = 1) := by
  classical
  set v := fingerEnd s b
  obtain ⟨hbox, hv⟩ := P.fingerEnd_spec hs b
  set e : ℝ := if b then -1 else 1 with he
  set u : ℂ := ⟨-1, e⟩ with hu
  set F : ℂ → ℂ := fun z => (z.re - s) • u + (fingerProfile z.im - s) • (1 : ℂ) with hF
  have hFre : ∀ z, (F z).re = fingerProfile z.im - z.re := fun z => by simp [hF, hu]
  have hFim : ∀ z, (F z).im = e * (z.re - s) := fun z => by simp [hF, hu]; ring
  have hFc : ContDiff ℝ ∞ F :=
    ((Complex.reCLM.contDiff.sub contDiff_const).smul contDiff_const).add
      (((contDiff_fingerProfile.comp Complex.imCLM.contDiff).sub contDiff_const).smul
        contDiff_const)
  have hF0 : F v = 0 := Complex.ext (by rw [hFre, hv]; simp [v, fingerEnd])
    (by rw [hFim]; simp [v, fingerEnd])
  obtain ⟨k, hk, hdk⟩ := exists_hasDerivAt_fingerProfile (P.level_mem hs) b
  have hdF : HasFDerivAt F (Complex.reCLM.smulRight u + Complex.imCLM.smulRight (k : ℂ)) v := by
    refine (((Complex.reCLM.hasFDerivAt (x := v)).sub_const s).smul_const u).add ?_
    have h : HasFDerivAt (fun y : ℂ => (fingerProfile y.im - s) • (1 : ℂ))
        ((k • Complex.imCLM).smulRight 1) v :=
      ((hdk.comp_hasFDerivAt (h₂ := fingerProfile) v
        (Complex.imCLM.hasFDerivAt (x := v))).sub_const s).smul_const (1 : ℂ)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp [mul_comm]
  have hdet : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ v : ℂ →L[ℝ] ℂ).det * (fderiv ℝ F v).det := by
    refine mul_pos (P.isDisc.det_pos v hbox) ?_
    rw [hdF.fderiv, det_reCLM_smulRight_add]
    cases b <;> simp [hu, he] at hk ⊢ <;> linarith
  set N' : Set ℂ := N ∩ Complex.re ⁻¹' (↑(L.erase s) : Set ℝ)ᶜ
  have hN' : N' ∈ 𝓝 v := inter_mem hN
    (Complex.continuous_re.continuousAt.preimage_mem_nhds
      ((L.erase s).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp [v, fingerEnd])))
  obtain ⟨Ψ, r, hr, hΨ, hrep⟩ := HS.exists_straightening_coordinates P.isDisc.isOpen
    P.isDisc.contMDiffOn P.isDisc.injOn hbox hFc hF0 hdet hN'
  have hlow : ∀ z ∈ U, z ∈ N' → (φ z ∈ circleSet D.lower ↔ z.re = s) := fun z hzb hz => by
    rw [P.mem_lower z hzb]
    exact ⟨fun h => by_contra fun hne => hz.2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, h⟩)),
      fun h => h ▸ hs⟩
  have he0 : e ≠ 0 := by cases b <;> simp [he]
  have hax : ∀ x ∈ Ψ.source, (x ∈ circleSet D.lower ↔ (Ψ x).im = 0) ∧
      (x ∈ circleSet D.upper ↔ (Ψ x).re = 0) := fun x hx => by
    obtain ⟨z, hzb, hzN, rfl, hval⟩ := hrep x hx
    rw [hlow z hzb hzN, P.mem_upper_iff hzb, hval]
    simp [hFre, hFim, hr.ne', he0, sub_eq_zero, eq_comm (a := z.re)]
  refine ⟨Ψ, hΨ, hax, fun i => ?_⟩
  have hmid : ((1 + Complex.I) / 2 * Complex.I ^ i.val : ℂ) ∈ sector i :=
    CornerChart.middle_mem_sector i
  set w : ℂ := (1 + Complex.I) / 2 * Complex.I ^ i.val with hw
  have hwt : w ∈ Ψ.target := hΨ.target_eq ▸ sector_subset_ball i hmid
  obtain ⟨z, hzb, hzN, hzx, hval⟩ := hrep _ (Ψ.map_target hwt)
  rw [Ψ.right_inv hwt] at hval
  have hq : φ z = quadrantPoint (CornerChart.onUniv Ψ) i := by
    rw [hzx, quadrantPoint, CornerChart.onUniv_symm_apply]
  have hre : fingerProfile z.im - z.re = r * w.re := by
    rw [← hFre, hval]; simp [mul_inv_cancel_left₀ hr.ne']
  have him : e * (z.re - s) = r * w.im := by
    rw [← hFim, hval]; simp [mul_inv_cancel_left₀ hr.ne']
  refine ⟨z, hzN.1, hzb, hq, ?_, ?_, ?_⟩
  · rw [hzx]
    rintro (h | h)
    · refine im_ne_zero_of_mem_sector hmid ?_
      have := (hax _ (Ψ.map_target hwt)).1.1 h
      rwa [Ψ.right_inv hwt] at this
    · refine re_ne_zero_of_mem_sector hmid ?_
      have := (hax _ (Ψ.map_target hwt)).2.1 h
      rwa [Ψ.right_inv hwt] at this
  · rw [← sub_pos, hre, mul_pos_iff_of_pos_left hr, (sector_signs hmid).1]
  · have hs' : s < z.re ↔ 0 < e * w.im := by
      have h2 : e * e = 1 := by cases b <;> simp [he]
      rw [← sub_pos, ← mul_pos_iff_of_pos_left hr (b := e * w.im), mul_left_comm, ← him,
        ← mul_assoc, h2, one_mul]
    rw [hs']
    cases b <;> simp [he, sector_signs hmid]

/-- Both ends of the segments at two neighbouring levels. -/
theorem levelGap_bounds {a b : ℝ} (g : IsLevelGap L a b) :
    a ∈ Ioo (0 : ℝ) 1 ∧ (b = 2 ∨ b ∈ L ∧ b < 1) ∧ b ≤ 2 :=
  ⟨P.levels_subset g.left, g.right.imp id fun h => ⟨h, (P.levels_subset h).2⟩,
    g.right.elim le_of_eq fun h => (P.levels_subset h).2.le.trans one_le_two⟩

/-- The closed finger beyond a positive level lies in the domain of the picture. -/
theorem mem_dom_of_le {z : ℂ} {c : ℝ} (hc : 0 < c) (h : c ≤ z.re)
    (h' : z.re ≤ fingerProfile z.im) : z ∈ U :=
  P.closedStrip_subset ⟨hc.le.trans h, h',
    (abs_lt_of_fingerProfile_pos (hc.trans_le (h.trans h'))).le⟩

/-- **The part of the finger between neighbouring levels is a square, or a bigon at the tip.** -/
theorem isPolygonRegion_slab {a b : ℝ} (g : IsLevelGap L a b) :
    (∀ z ∈ fingerSlab a b, connectedComponentIn
        (univ \ (circleSet D.lower ∪ circleSet D.upper)) (φ z) = φ '' fingerSlab a b) ∧
      IsPolygonRegion univ (circleSet D.lower) (circleSet D.upper) (if b = 2 then 2 else 4)
        (φ '' fingerSlab a b) := by
  classical
  obtain ⟨ha, hb, hb2⟩ := P.levelGap_bounds g
  obtain ⟨E, hEc, hEi, hop, hcl, -⟩ := exists_fingerSlab_disc (P.level_mem g.left) g.lt
  set S := fingerSlab a b
  have hKbox : E '' closedBall 0 1 ⊆ U := fun z hz => by
    obtain ⟨⟨h1, -⟩, h3⟩ := hcl.le hz
    exact P.mem_dom_of_le ha.1 h1 h3
  have hS : IsOpen S := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re
      (contDiff_fingerProfile.continuous.comp Complex.continuous_im))
  have hSK : S ⊆ E '' closedBall 0 1 := hop ▸ image_mono ball_subset_closedBall
  have hoff : ∀ z ∈ S, φ z ∉ circleSet D.lower ∪ circleSet D.upper := fun z hz => by
    rw [mem_union, P.mem_lower z (hKbox (hSK hz)), P.mem_upper_iff (hKbox (hSK hz))]
    rintro (e | e)
    exacts [g.notMem _ e hz.1, hz.2.ne e]
  have hbd : ∀ z ∈ E '' closedBall 0 1, z ∉ S → φ z ∈ circleSet D.lower ∪ circleSet D.upper := by
    intro z hz hzS
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcl.le hz
    rw [mem_union, P.mem_lower z (hKbox hz), P.mem_upper_iff (hKbox hz)]
    rcases h3.lt_or_eq with h3 | h3
    · refine Or.inl ?_
      rcases h1.lt_or_eq with h1 | h1
      · rcases h2.lt_or_eq with h2 | h2
        · exact absurd ⟨⟨h1, h2⟩, h3⟩ hzS
        · rcases hb with hb | hb
          · linarith [fingerProfile_le z.im]
          · exact h2 ▸ hb.1
      · exact h1 ▸ g.left
    · exact Or.inr h3
  refine ⟨fun z hz => BP.connectedComponentIn_plane P.isDisc hEc hop hS hKbox hoff hbd hz, ?_⟩
  set T : Finset ℝ := if b = 2 then {a} else {a, b} with hT
  have hTL : ∀ s ∈ T, s ∈ L ∧ s ∈ Icc a b ∧ (s = a ∨ s = b ∧ b ≠ 2) := by
    intro s hs
    rw [hT] at hs
    split_ifs at hs with h
    · obtain rfl := Finset.mem_singleton.1 hs
      exact ⟨g.left, left_mem_Icc.2 g.lt.le, Or.inl rfl⟩
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · exact ⟨g.left, left_mem_Icc.2 g.lt.le, Or.inl rfl⟩
      · obtain rfl := Finset.mem_singleton.1 hs
        exact ⟨g.right.resolve_left h, right_mem_Icc.2 g.lt.le, Or.inr ⟨rfl, h⟩⟩
  set Q : Finset ℂ := (T ×ˢ Finset.univ).image fun p => fingerEnd p.1 p.2
  have hQcard : (Q : Set ℂ).ncard = if b = 2 then 2 else 4 := by
    rw [ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ,
      Fintype.card_bool]
    · rw [hT]
      split_ifs
      · rw [Finset.card_singleton]
      · rw [Finset.card_pair g.lt.ne]
    · rintro ⟨s, c⟩ hp ⟨s', c'⟩ - he
      obtain ⟨hs, -⟩ := Finset.mem_product.1 hp
      obtain ⟨rfl, him⟩ := Complex.ext_iff.1 he
      have h0 := (fingerHeight_spec (P.level_mem (hTL _ hs).1)).1.1
      refine Prod.ext rfl ?_
      cases c <;> cases c' <;> simp [fingerEnd] at him ⊢ <;> linarith
  rw [← hQcard]
  refine BP.isPolygonRegion_plane P.isDisc hEc hop hS hKbox hoff hbd hEi Q.finite_toSet ?_ ?_ ?_
  · intro v hv
    obtain ⟨⟨s, c⟩, hp, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨hsL, hsI, -⟩ := hTL s (Finset.mem_product.1 hp).1
    exact hcl.ge ⟨hsI, (P.fingerEnd_spec hsL c).2.ge⟩
  · intro z hz
    obtain ⟨⟨h1, h2⟩, -⟩ := hcl.le hz
    rw [mem_inter_iff, P.mem_lower z (hKbox hz), P.mem_upper_iff (hKbox hz)]
    constructor
    · rintro ⟨hl, hu⟩
      have hzT : z.re ∈ T := by
        rw [hT]
        rcases h1.lt_or_eq with h1 | h1
        · have h2' : z.re = b := h2.lt_or_eq.resolve_left fun h2 => g.notMem _ hl ⟨h1, h2⟩
          rw [if_neg fun hb' => by linarith [(P.levels_subset hl).2]]
          simp [h2']
        · split_ifs <;> simp [← h1]
      rcases (fingerProfile_eq_iff (P.level_mem hl)).1 hu.symm with h | h
      · exact Finset.mem_image.2 ⟨(z.re, false), Finset.mem_product.2 ⟨hzT, Finset.mem_univ _⟩,
          Complex.ext rfl (by simp [fingerEnd, h])⟩
      · exact Finset.mem_image.2 ⟨(z.re, true), Finset.mem_product.2 ⟨hzT, Finset.mem_univ _⟩,
          Complex.ext rfl (by simp [fingerEnd, h])⟩
    · intro hv
      obtain ⟨⟨s, c⟩, hp, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨hsL, -, -⟩ := hTL s (Finset.mem_product.1 hp).1
      exact ⟨hsL, (P.fingerEnd_spec hsL c).2.symm⟩
  · intro v hv
    obtain ⟨⟨s, c⟩, hp, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨hsL, -, hsab⟩ := hTL s (Finset.mem_product.1 hp).1
    -- inside the slab is beyond the left level and before the right one
    obtain ⟨σ, I, hσ, hI, hsI, hIS⟩ : ∃ σ : ℝ, ∃ I : Set ℝ, (σ = 1 ∨ σ = -1) ∧ IsOpen I ∧ s ∈ I ∧
        ∀ x ∈ I, x ∈ Ioo a b ↔ 0 < σ * (x - s) := by
      rcases hsab with rfl | ⟨rfl, -⟩
      · exact ⟨1, Iio b, Or.inl rfl, isOpen_Iio, g.lt, fun x hx => by
          rw [one_mul, sub_pos]; exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩⟩
      · exact ⟨-1, Ioi a, Or.inr rfl, isOpen_Ioi, g.lt, fun x hx => by
          rw [neg_one_mul, neg_sub, sub_pos]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩⟩
    have hcts := contDiff_fingerProfile.continuous
    set N : Set ℂ := U ∩ Complex.re ⁻¹' (I \ (↑(L.erase s) : Set ℝ))
    have hvN : fingerEnd s c ∈ N :=
      ⟨(P.fingerEnd_spec hsL c).1, hsI, by simp [fingerEnd]⟩
    have hNo : IsOpen N := P.isDisc.isOpen.inter
      ((hI.sdiff (L.erase s).finite_toSet.isClosed).preimage Complex.continuous_re)
    refine ⟨N, fun u => σ * (u.re - s), fun u => fingerProfile u.im - u.re, hNo, hvN,
      inter_subset_left, by fun_prop, by fun_prop, fun u hu => ?_, fun i => ?_, fun u hu => ?_⟩
    · rw [P.mem_lower u hu.1, P.mem_upper_iff hu.1, sub_eq_zero, eq_comm (a := u.re)]
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, Iff.rfl⟩
      · show σ * (u.re - s) = 0
        rw [show u.re = s from by_contra fun hne =>
          hu.2.2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, h⟩)), sub_self, mul_zero]
      · rcases hσ with rfl | rfl <;> rwa [show u.re = s by linarith]
    · rw [frequently_iff]
      intro U hU
      obtain ⟨_, -, -, hall⟩ := P.exists_corner hsL c hU
      -- the quarter of the chart with the two signs
      have hsel : ∀ p q : Bool, ∃ k : ZMod 4, (k = 0 ∨ k = 3 ↔ p) ∧
          ((if c then k = 2 ∨ k = 3 else k = 0 ∨ k = 1) ↔ q) := by
        cases c <;> decide
      obtain ⟨k, hk1, hk2⟩ := hsel (i.val == 0 || i.val == 3)
        (if σ = 1 then i.val < 2 else !(i.val < 2))
      obtain ⟨z, hzU, hzb, -, hoz, h1, h2⟩ := hall k
      refine ⟨z, hzU, ?_⟩
      rw [mem_union, not_or, P.mem_upper_iff hzb, P.mem_lower z hzb] at hoz
      have hne : z.re ≠ s := fun h => hoz.1 (h ▸ hsL)
      replace hk1 := h1.trans hk1
      replace hk2 := h2.trans hk2
      rcases quarter_cases i with rfl | rfl | rfl | rfl <;> rcases hσ with rfl | rfl <;>
        norm_num [show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl,
          show (1 : ZMod 4).val = 1 from rfl] at hk1 hk2 ⊢ <;>
        constructor <;> first
          | linarith
          | exact lt_of_le_of_ne hk1 (Ne.symm hoz.2)
          | exact lt_of_le_of_ne hk2 hne
    · simp only [S, fingerSlab, mem_ofPred_eq, sub_pos, hIS _ hu.2.1]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

end IsFingerPicture

end Sutured

end
