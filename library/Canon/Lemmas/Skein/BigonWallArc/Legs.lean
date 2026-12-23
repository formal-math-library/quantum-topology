/-
The picture in the box of the collar of a germ which is straight near the walls: legs.
-/
import Canon.Lemmas.Skein.BigonWallArc.Basic
import Canon.Lemmas.Skein.BigonWallArc.CollarPicture
import Canon.Lemmas.Skein.BigonWallPicture.Legs
import Canon.Lemmas.Skein.BigonCollarReverse
import Canon.Lemmas.Skein.BigonLeftWord
import Canon.Lemmas.Skein.BigonRules.CollarPt

/-!
# The collar of a germ which is straight near the walls: legs near the faces of the box

Let `(C, A)` be a germ of a tangle of the thickened strip which is straight near the walls
(`Skein.Bigon.IsStraightEnded`) and take its collar at the time `1`, of a width `δ ≤ 1/8`.  The
framed set of this collar in the box (`Skein.Bigon.germFraming`) is, near the two faces of the
box, a union of legs with framing vectors towards the viewer:

* `Skein.Bigon.germFraming_collar_above`: from the level `11/18` up to the top it is the legs
  over the points of the wall of the ends of the germ on the right wall;
* `Skein.Bigon.germFraming_collar_below`: from the bottom up to the level `7/18` it is the legs
  over the points of the wall of the ends on the left wall.

The closed components and the middle parts of the arcs of the collar lie strictly between these
two levels.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

variable {n m : ℕ} {C : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {A : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- An arc of a germ which is straight near the walls, run from its end `b`: up to the parameter
`1/8` it runs on the segment orthogonal to the wall through this end, with the speed `4/3`, and
its transversals are the vertical lines with the heights of the transversal of the end. -/
theorem IsStraightEnded.apply_revParam (hs : IsStraightEnded C A) (j : Fin m) (b : Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 8)) (s : ℝ) :
    ((A j (if b then 1 - t else t, s)).1.1 : ℝ) = ((A j (endParam b, 0)).1.1 : ℝ) +
        (1 - 2 * ((A j (endParam b, 0)).1.1 : ℝ)) * (4 * t / 3) ∧
      (A j (if b then 1 - t else t, s)).1.2 = (A j (endParam b, 0)).1.2 ∧
      (A j (if b then 1 - t else t, s)).2 = (A j (endParam b, s)).2 := by
  cases b
  · simpa [endParam] using (hs.2 j).2.1 t ht s
  · have h := (hs.2 j).2.2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ s
    simpa [endParam] using h

/-- **The collar of an arc which is straight near its end `t = 0`.**  Let the arc run, up to the
parameter `1/8`, on the segment orthogonal to the wall through its end `t = 0`, with the speed
`4/3` and with the transversal of the end, which is run through upwards.  At a parameter
`τ ≤ 3/4` which the change of the parameter sends into `[0, 1/8]`, the collar at the time `1`
is in the box on the leg over the point of the wall of this end, and its framing vector points
towards the viewer. -/
theorem boxMap_collarArc_of_straight {a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {δ : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ t ∈ Icc (0 : ℝ) (1 / 8), ∀ s,
      ((a (t, s)).1.1 : ℝ) = ((a (0, 0)).1.1 : ℝ) +
          (1 - 2 * ((a (0, 0)).1.1 : ℝ)) * (4 * t / 3) ∧
        (a (t, s)).1.2 = (a (0, 0)).1.2 ∧ (a (t, s)).2 = (a (0, s)).2)
    (hup : 0 < deriv (fun s => (a (0, s)).2) 0) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (3 / 4))
    (hκ : collarParam δ 1 τ ≤ 1 / 8) :
    boxMap (collarArc δ 1 a (τ, 0)) = legPt ((a (0, 0)).1.2, (a (0, 0)).2)
        ((((a (0, 0)).1.1 : ℝ) + (1 - 2 * ((a (0, 0)).1.1 : ℝ)) *
          (4 * collarParam δ 1 τ / 3 - collarShift τ) + 1) / 3) ∧
      ∃ l : ℝ, 0 < l ∧ boxFrame (collarArc δ 1 a) τ = l • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
  have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, by linarith [hτ.2]⟩
  have hκI : collarParam δ 1 τ ∈ Icc (0 : ℝ) (1 / 8) := ⟨(collarParam_mem hδ 1 hτ1).1, hκ⟩
  have hstr := h0 _ hκI
  constructor
  · have hsl : collarSlide a τ = collarShift τ * (1 - 2 * ((a (0, 0)).1.1 : ℝ)) := by
      rw [collarSlide, collarShift_of_ge (by linarith [hτ.2] : (1 : ℝ) / 4 ≤ 1 - τ), zero_mul,
        add_zero]
    rw [boxMap_collarArc δ a hτ1, hsl, (hstr 0).1, (hstr 0).2.1, (hstr 0).2.2]
    congr 1
    ring
  · refine boxFrame_collarArc δ (fun s => Prod.ext (Subtype.ext ?_) ?_) ?_
    · rw [(hstr s).1, (hstr 0).1]
    · rw [(hstr s).2.1, (hstr 0).2.1]
    · have h : (fun s => (a (collarParam δ 1 τ, s)).2) = fun s => (a (0, s)).2 :=
        funext fun s => (hstr s).2.2
      rw [h]
      exact hup

/-- **The collar near an end of a germ which is straight near the walls.**  At the parameter at
the distance `τ ≤ 3/4` from the end `e`, if the change of the parameter sends `τ` into
`[0, 1/8]`, the collar at the time `1` of the arc is in the box on the leg over the point of
the wall of the end `e`, and its framing vector points towards the viewer. -/
theorem IsStraightEnded.boxMap_collarArc (hs : IsStraightEnded C A)
    (hup : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), 0 < deriv (fun s => (A j (t, s)).2) 0) {δ : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1) (e : Fin m × Bool) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (3 / 4))
    (hκ : collarParam δ 1 τ ≤ 1 / 8) :
    boxMap (collarArc δ 1 (A e.1) (if e.2 then 1 - τ else τ, 0)) = legPt (endPt A e)
        ((((A e.1 (endParam e.2, 0)).1.1 : ℝ) + (1 - 2 * ((A e.1 (endParam e.2, 0)).1.1 : ℝ)) *
          (4 * collarParam δ 1 τ / 3 - collarShift τ) + 1) / 3) ∧
      ∃ l : ℝ, 0 < l ∧ boxFrame (collarArc δ 1 (A e.1)) (if e.2 then 1 - τ else τ) =
        l • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
  have hend : (if e.2 then (1 : ℝ) - 0 else 0) = endParam e.2 := by
    cases e.2 <;> simp [endParam]
  have h := boxMap_collarArc_of_straight
    (a := fun p : ℝ × ℝ => A e.1 (if e.2 then 1 - p.1 else p.1, p.2)) hδ
    (fun t ht s => by
      simp only [hend]
      exact hs.apply_revParam e.1 e.2 ht s)
    (by
      simp only [hend]
      exact hup e.1 _ (endParam_mem e.2)) hτ hκ
  rw [collarArc_comp_revParam] at h
  simp only [hend] at h
  exact h

/-- **The three zones of the collar of an arc which is straight near the walls.**  A parameter
`t` of the collar at the time `1`, of a width `δ ≤ 1/8`, is either at a distance `τ ≤ 3/4` from
an end `b` of the arc, where the change of the parameter sends `τ` into `[0, 1/8]`, or a
parameter at which the collar lies in the box strictly between the levels `7/18` and
`11/18`. -/
theorem IsStraightEnded.collarArc_zone (hs : IsStraightEnded C A) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 8) (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ b : Bool, ∃ τ ∈ Icc (0 : ℝ) (3 / 4), collarParam δ 1 τ ≤ 1 / 8 ∧
        t = if b then 1 - τ else τ) ∨
      (boxMap (collarArc δ 1 (A j) (t, 0))).2.2 ∈ Ioo (7 / 18 : ℝ) (11 / 18) := by
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.le, by linarith⟩
  have hlow : t ≤ 1 / 4 → collarParam δ 1 t ≤ 1 / 8 := fun h =>
    (collarParam_le_of_le hδI (by norm_num) ht.1 h).trans hδ'
  have hhigh : 3 / 4 ≤ t → 7 / 8 ≤ collarParam δ 1 t := fun h => by
    linarith [le_collarParam_of_ge hδI (θ := 1) (by norm_num) h ht.2]
  rcases le_or_gt (collarParam δ 1 t) (1 / 8) with h | h
  · refine Or.inl ⟨false, t, ⟨ht.1, ?_⟩, h, by simp⟩
    by_contra hcon
    linarith [hhigh (not_le.1 hcon).le]
  · rcases le_or_gt (7 / 8) (collarParam δ 1 t) with h' | h'
    · refine Or.inl ⟨true, 1 - t, ⟨by linarith [ht.2], ?_⟩, ?_, by simp⟩
      · by_contra hcon
        linarith [hlow (by linarith [not_le.1 hcon])]
      · rw [collarParam_one_sub]
        linarith
    · refine Or.inr ?_
      have ht4 : 1 / 4 ≤ t := by
        by_contra hcon
        linarith [hlow (not_le.1 hcon).le]
      have ht34 : t ≤ 3 / 4 := by
        by_contra hcon
        linarith [hhigh (not_le.1 hcon).le]
      have hx := (hs.2 j).1 (collarParam δ 1 t) ⟨h, h'⟩
      have hlev : (boxMap (collarArc δ 1 (A j) (t, 0))).2.2 =
          (((A j (collarParam δ 1 t, 0)).1.1 : ℝ) + 1) / 3 := by
        rw [collarArc_one_of_mem δ (A j) ⟨ht4, ht34⟩ 0]
        exact coords_collarPt_fst _
      rw [hlev]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **The levels of the straight part of a collar.**  Every value between `-1` and `1/6` of the
function `τ ↦ 4 κ(τ)/3 - collarShift τ`, in which `κ` is the change of the parameter of the
collar at the time `1` of a width `δ ≤ 1/8`, is taken at a parameter `τ ≤ 3/4` which `κ` sends
into `[0, 1/8]`. -/
theorem exists_collarParam_le_and_eq {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) {v : ℝ}
    (hv : v ∈ Icc (-1 : ℝ) (1 / 6)) :
    ∃ τ ∈ Icc (0 : ℝ) (3 / 4), collarParam δ 1 τ ≤ 1 / 8 ∧
      4 * collarParam δ 1 τ / 3 - collarShift τ = v := by
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.le, by linarith⟩
  have hcont : Continuous (collarParam δ 1) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_collarParam δ 1 t).continuousAt
  have hw : Continuous fun τ => 4 * collarParam δ 1 τ / 3 - collarShift τ :=
    ((continuous_const.mul hcont).div_const 3).sub contDiff_collarShift.continuous
  obtain ⟨t₁, ht₁, hκ₁⟩ : ∃ t₁ ∈ Icc (1 / 4 : ℝ) (3 / 4), collarParam δ 1 t₁ = 1 / 8 := by
    have h := intermediate_value_Icc (show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num) hcont.continuousOn
    have h34 := le_collarParam_of_ge hδI (θ := 1) (t := 3 / 4) (by norm_num) le_rfl
      (by norm_num)
    exact h ⟨(collarParam_le_of_le hδI (by norm_num) (by norm_num) le_rfl).trans hδ',
      by linarith⟩
  have ht₁0 : (0 : ℝ) ≤ t₁ := by linarith [ht₁.1]
  obtain ⟨τ, hτ, hτv⟩ := intermediate_value_Icc ht₁0 hw.continuousOn (show v ∈ Icc _ _ from by
    rw [collarParam_zero, collarShift_of_le (by norm_num), hκ₁, collarShift_of_ge ht₁.1]
    constructor <;> norm_num <;> linarith [hv.1, hv.2])
  refine ⟨τ, ⟨hτ.1, hτ.2.trans ht₁.2⟩, ?_, hτv⟩
  rw [← hκ₁]
  exact monotone_collarParam hδI 1 hτ.2

/-- The closed components of the collar of a germ which is straight near the walls lie in the
box strictly between the levels `7/18` and `11/18`. -/
theorem IsStraightEnded.collarClosed_level (hs : IsStraightEnded C A) (i : Fin n) (t : ℝ) :
    (boxMap (collarClosed 1 (C i) (t, 0))).2.2 ∈ Ioo (7 / 18 : ℝ) (11 / 18) := by
  have hx := hs.1 i t
  have hlev : (boxMap (collarClosed 1 (C i) (t, 0))).2.2 =
      (((C i (t, 0)).1.1 : ℝ) + 1) / 3 := by
    rw [collarClosed_one]
    exact coords_collarPt_fst _
  rw [hlev]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **The points of the collar of an arc of a germ which is straight near the walls.**  A point
of the collar at the time `1`, of a width `δ ≤ 1/8`, of an arc of the germ lies in the box
strictly between the levels `7/18` and `11/18`, or it is a point of the leg over the point of
the wall of an end `e` of the germ, with a framing vector towards the viewer: from the level
`11/18` up if `e` is on the right wall, up to the level `7/18` if `e` is on the left wall. -/
theorem IsStraightEnded.collarArc_mem_leg
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A)
    (hs : IsStraightEnded C A) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (boxMap (collarArc δ 1 (A j) (t, 0))).2.2 ∈ Ioo (7 / 18 : ℝ) (11 / 18) ∨
      ∃ e : Fin m × Bool,
        boxMap (collarArc δ 1 (A j) (t, 0)) =
          legPt (endPt A e) (boxMap (collarArc δ 1 (A j) (t, 0))).2.2 ∧
        (∃ l : ℝ, 0 < l ∧ boxFrame (collarArc δ 1 (A j)) t = l • ((0, -1, 0) : ℝ × ℝ × ℝ)) ∧
        ((IsRightEnd A e ∧ 11 / 18 ≤ (boxMap (collarArc δ 1 (A j) (t, 0))).2.2) ∨
          (IsLeftEnd A e ∧ (boxMap (collarArc δ 1 (A j) (t, 0))).2.2 ≤ 7 / 18)) := by
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.le, by linarith⟩
  rcases hs.collarArc_zone hδ hδ' j ht with ⟨b, τ, hτ, hκ, rfl⟩ | hmid
  · refine Or.inr ⟨(j, b), ?_⟩
    obtain ⟨hpt, hfr⟩ := hs.boxMap_collarArc hg.end_upward hδI (j, b) hτ hκ
    have hsh := collarShift_mem hτ.1
    have hwall : ((A j (endParam b, 0)).1.1 : ℝ) = 0 ∨ ((A j (endParam b, 0)).1.1 : ℝ) = 1 := by
      have hb : endParam b ∈ Icc (0 : ℝ) 1 := by
        cases b <;> simp [endParam]
      exact (mem_boundary_thickStrip_iff _).1
        ((hg.mem_boundary_iff j (endParam b) hb 0).2 (endParam_mem b))
    rw [hpt, legPt_snd_snd]
    refine ⟨rfl, hfr, ?_⟩
    rcases hwall with h0 | h1
    · refine Or.inr ⟨h0, ?_⟩
      simp only [h0]
      linarith [hsh.1]
    · refine Or.inl ⟨h1, ?_⟩
      simp only [h1]
      linarith [hsh.1]
  · exact Or.inl hmid

/-- **The collar of a germ which is straight near the walls, near the top of the box.**  The
framed set in the box of the collar, of a width `δ ≤ 1/8`, of a germ which is straight near the
walls is, from the level `11/18` up, the legs over the points of the wall of its right ends,
with framing vectors towards the viewer. -/
theorem germFraming_collar_above
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A)
    (hs : IsStraightEnded C A) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) :
    (∀ q ∈ germFraming (fun i => collarClosed 1 (C i)) (fun j => collarArc δ 1 (A j)),
      11 / 18 ≤ q.1.2.2 → (∃ e ∈ rightEnds A, q.1 = legPt (endPt A e) q.1.2.2) ∧
        ∃ l : ℝ, 0 < l ∧ q.2 = l • ((0, -1, 0) : ℝ × ℝ × ℝ)) ∧
    ∀ e ∈ rightEnds A, ∀ z ∈ Icc (11 / 18 : ℝ) 1,
      ∃ q ∈ germFraming (fun i => collarClosed 1 (C i)) (fun j => collarArc δ 1 (A j)),
        q.1 = legPt (endPt A e) z := by
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.le, by linarith⟩
  refine ⟨?_, fun e he z hz => ?_⟩
  · rintro q (⟨j, t, ht, rfl⟩ | ⟨i, t, rfl⟩) hq
    · rcases hs.collarArc_mem_leg hg hδ hδ' j ht with hmid | ⟨e, hpt, hfr, ⟨hr, -⟩ | ⟨-, hl⟩⟩
      · exact absurd hq (not_le.2 hmid.2)
      · exact ⟨⟨e, mem_rightEnds.2 hr, hpt⟩, hfr⟩
      · exact absurd (hq.trans hl) (by norm_num)
    · exact absurd hq (not_le.2 (hs.collarClosed_level i t).2)
  · have he1 : ((A e.1 (endParam e.2, 0)).1.1 : ℝ) = 1 := mem_rightEnds.1 he
    obtain ⟨τ, hτ, hκ, hw⟩ := exists_collarParam_le_and_eq hδ hδ' (v := 2 - 3 * z)
      ⟨by linarith [hz.2], by linarith [hz.1]⟩
    obtain ⟨hpt, -⟩ := hs.boxMap_collarArc hg.end_upward hδI e hτ hκ
    refine ⟨(boxMap (collarArc δ 1 (A e.1) (if e.2 then 1 - τ else τ, 0)),
      boxFrame (collarArc δ 1 (A e.1)) (if e.2 then 1 - τ else τ)),
      Or.inl ⟨e.1, _, ?_, rfl⟩, ?_⟩
    · split_ifs
      · exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      · exact ⟨hτ.1, by linarith [hτ.2]⟩
    · show boxMap (collarArc δ 1 (A e.1) (if e.2 then 1 - τ else τ, 0)) = _
      rw [hpt, he1, hw]
      congr 1
      ring

/-- **The collar of a germ which is straight near the walls, near the bottom of the box.**  The
framed set in the box of the collar, of a width `δ ≤ 1/8`, of a germ which is straight near the
walls is, up to the level `7/18`, the legs over the points of the wall of its left ends, with
framing vectors towards the viewer. -/
theorem germFraming_collar_below
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A)
    (hs : IsStraightEnded C A) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) :
    (∀ q ∈ germFraming (fun i => collarClosed 1 (C i)) (fun j => collarArc δ 1 (A j)),
      q.1.2.2 ≤ 7 / 18 → (∃ e ∈ leftEnds A, q.1 = legPt (endPt A e) q.1.2.2) ∧
        ∃ l : ℝ, 0 < l ∧ q.2 = l • ((0, -1, 0) : ℝ × ℝ × ℝ)) ∧
    ∀ e ∈ leftEnds A, ∀ z ∈ Icc (0 : ℝ) (7 / 18),
      ∃ q ∈ germFraming (fun i => collarClosed 1 (C i)) (fun j => collarArc δ 1 (A j)),
        q.1 = legPt (endPt A e) z := by
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.le, by linarith⟩
  refine ⟨?_, fun e he z hz => ?_⟩
  · rintro q (⟨j, t, ht, rfl⟩ | ⟨i, t, rfl⟩) hq
    · rcases hs.collarArc_mem_leg hg hδ hδ' j ht with hmid | ⟨e, hpt, hfr, ⟨-, hr⟩ | ⟨hl, -⟩⟩
      · exact absurd hq (not_le.2 hmid.1)
      · exact absurd (hr.trans hq) (by norm_num)
      · exact ⟨⟨e, mem_leftEnds.2 hl, hpt⟩, hfr⟩
    · exact absurd hq (not_le.2 (hs.collarClosed_level i t).1)
  · have he0 : ((A e.1 (endParam e.2, 0)).1.1 : ℝ) = 0 := mem_leftEnds.1 he
    obtain ⟨τ, hτ, hκ, hw⟩ := exists_collarParam_le_and_eq hδ hδ' (v := 3 * z - 1)
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    obtain ⟨hpt, -⟩ := hs.boxMap_collarArc hg.end_upward hδI e hτ hκ
    refine ⟨(boxMap (collarArc δ 1 (A e.1) (if e.2 then 1 - τ else τ, 0)),
      boxFrame (collarArc δ 1 (A e.1)) (if e.2 then 1 - τ else τ)),
      Or.inl ⟨e.1, _, ?_, rfl⟩, ?_⟩
    · split_ifs
      · exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      · exact ⟨hτ.1, by linarith [hτ.2]⟩
    · show boxMap (collarArc δ 1 (A e.1) (if e.2 then 1 - τ else τ, 0)) = _
      rw [hpt, he0, hw]
      congr 1
      ring

end Bigon

end Skein
