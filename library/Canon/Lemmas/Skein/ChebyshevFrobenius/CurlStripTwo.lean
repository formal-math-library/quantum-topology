/-
The second strand of the 0-smoothing of the corner model is injective.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ArcImage
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlStrands

/-!
# The second strand of the `0`-smoothing of the corner model is injective

The second strand `Skein.KCF.cornerZeroTwo` of the `0`-smoothing of the new crossing of the
corner model runs from the eastern to the northern face of the cube and makes one full turn on
its way.  Seen from above it has exactly one double point: its plan, the map
`q ↦ (cornerZeroTwo q 0, cornerZeroTwo q 1)`, is injective on the band `|s| ≤ 1` except where the
finger, on its way back north, passes under the sag, which the strand has run through before;
there the point of the sag is higher by at least `11/1200`.  Hence the strand itself is
injective.

The strand has five zones, on each of which it is one of its pieces: the band of the smoothing
of the old crossing which turns from the east to the south (`m ≤ -47/4`), the sag
(`-47/4 ≤ m ≤ -11/4`), the band of the smoothing of the new crossing (`|m| ≤ 11/4`), the finger
(`11/4 ≤ m ≤ 47/4`) and the band of the smoothing of the old crossing which turns north
(`47/4 ≤ m`).  The plan of each piece is injective, and the plans of two zones are separated by
the lines `x = -14/5 + 3/80`, `x = -53/20`, `y = -14/5 + 3/80`, `y = -53/20`, except for the
sag and the finger, which cross, and for the two bands of the old crossing, which lie in the
two disjoint bands `Skein.KauffmanSphere.smoothingRegion` of its smoothing.

## Main statements

* `Skein.KCF.cornerZeroTwo_plan_cases`: two points of the band `|s| ≤ 1` with the same plan are
  equal, or the later one lies under the earlier one, lower by at least `11/1200`.
* `Skein.KCF.cornerZeroTwo_plan_lt`: of two points of the window with the same plan, the later
  one is strictly lower.
* `Skein.KCF.injOn_cornerZeroTwo`: the strand is injective on its window.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-! ### The plans of the bands of the smoothings -/

/-- The coordinates of a window of the strip of a smoothing along its entry and its exit
direction: on the window `α ≤ T ≤ β` of the strip which joins the half-axis of direction
`axis d` to the half-axis of direction `axis d'`, the coordinate along `axis d` is at most
`1/4 - α`, with equality only for `T = α`, the coordinate along `axis d'` is at most `β + 1/4`,
with equality only for `T = β`, both are at least `-1/4`, and the point lies in the band around
the corner. -/
private theorem strip_coord_bounds {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {T t α β : ℝ}
    (ht : |t| ≤ 1) (hα : α < -(9 / 4)) (hβ : 9 / 4 < β) (hT : T ∈ Icc α β) :
    smoothingStrip (axis d) (axis d') (T, t) ∈ smoothingRegion (axis d) (axis d') ∧
    (-(1 / 4) ≤ smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d).1 +
        smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d).2 ∧
      smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d).1 +
        smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d).2 ≤ 1 / 4 - α ∧
      (smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d).1 +
        smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d).2 = 1 / 4 - α → T = α)) ∧
    (-(1 / 4) ≤ smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d').1 +
        smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d').2 ∧
      smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d').1 +
        smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d').2 ≤ β + 1 / 4 ∧
      (smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d').1 +
        smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d').2 = β + 1 / 4 → T = β)) := by
  have key : ∀ α' β' : ℝ, α' ≤ -(9 / 4) → 9 / 4 ≤ β' → T ∈ Icc α' β' →
      smoothingStrip (axis d) (axis d') (T, t) ∈ smoothingRegion (axis d) (axis d') ∧
        smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d).1 +
          smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d).2 ≤ 1 / 4 - α' ∧
        smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d').1 +
          smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d').2 ≤ β' + 1 / 4 := by
    intro α' β' hα' hβ' hT'
    have hmem : smoothingStrip (axis d) (axis d') (T, t) ∈
        smoothingStrip (axis d) (axis d') '' (Icc α' β' ×ˢ Icc (-1 : ℝ) 1) :=
      mem_image_of_mem _ ⟨hT', abs_le.1 ht⟩
    rw [image_smoothingStrip_Icc h hα' hβ'] at hmem
    exact hmem
  obtain ⟨hmem, hA, hB⟩ := key α β hα.le hβ.le hT
  have h1 := abs_le_smoothAbs (smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d').1 +
    smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d').2 -
    (smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d).1 +
      smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d).2))
  have h2 := abs_le.1 hmem.2
  have h3 := abs_le.1 h1
  refine ⟨hmem, ⟨by linarith [h2.1, h3.1, h3.2], hA, fun he => ?_⟩,
    ⟨by linarith [h2.1, h3.1, h3.2], hB, fun he => ?_⟩⟩
  · by_contra hne
    have hlt : α < T := lt_of_le_of_ne hT.1 (Ne.symm hne)
    have := (key (min T (-(9 / 4))) β (min_le_right _ _) hβ.le ⟨min_le_left _ _, hT.2⟩).2.1
    have hmin : α < min T (-(9 / 4)) := lt_min hlt hα
    linarith
  · by_contra hne
    have hlt : T < β := lt_of_le_of_ne hT.2 hne
    have := (key α (max T (9 / 4)) hα.le (le_max_right _ _) ⟨hT.1, le_max_left _ _⟩).2.2
    have hmax : max T (9 / 4) < β := max_lt hlt hβ
    linarith

/-- The direction of the eastern half-axis. -/
private theorem axis_zero : (axis 0).1 = 1 ∧ (axis 0).2 = 0 := by simp [axis]

/-- The direction of the northern half-axis. -/
private theorem axis_one : (axis 1).1 = 0 ∧ (axis 1).2 = 1 := by simp [axis]

/-- The direction of the western half-axis. -/
private theorem axis_two : (axis 2).1 = -1 ∧ (axis 2).2 = 0 := by simp [axis]

/-- The direction of the southern half-axis. -/
private theorem axis_three : (axis 3).1 = 0 ∧ (axis 3).2 = -1 := by simp [axis]

/-- The plan of the band of the smoothing of the old crossing which turns from the east to the
south, up to the parameter `12/5`: it lies east of the line `x = -1/4` and north of the line
`y = -53/20`, which it meets only at the parameter `12/5`. -/
private theorem strip_zero_three_bounds {T s : ℝ} (hT : T ≤ 12 / 5) (hs : |s| ≤ 1) :
    -(1 / 4) ≤ smoothingStrip (axis 0) (axis 3) (T, s) 0 ∧
      -(53 / 20) ≤ smoothingStrip (axis 0) (axis 3) (T, s) 1 ∧
      (smoothingStrip (axis 0) (axis 3) (T, s) 1 = -(53 / 20) → T = 12 / 5) := by
  have := (strip_coord_bounds (d := 0) (d' := 3) (Or.inr (by decide)) hs
    (lt_of_le_of_lt (min_le_right T (-(5 / 2))) (by norm_num))
    (show (9 / 4 : ℝ) < 12 / 5 by norm_num) ⟨min_le_left _ _, hT⟩).2
  rw [axis_zero.1, axis_zero.2, axis_three.1, axis_three.2] at this
  simp only [mul_zero, mul_one, zero_add, add_zero, mul_neg] at this
  obtain ⟨⟨h1, -, -⟩, -, h5, h6⟩ := this
  exact ⟨h1, by linarith, fun he => h6 (by linarith)⟩

/-- The plan of the band of the smoothing of the old crossing which turns from the west to the
north, from the parameter `-12/5` on: it lies east of the line `x = -53/20`, which it meets only
at the parameter `-12/5`, and north of the line `y = -1/4`. -/
private theorem strip_two_one_bounds {T s : ℝ} (hT : -(12 / 5) ≤ T) (hs : |s| ≤ 1) :
    -(53 / 20) ≤ smoothingStrip (axis 2) (axis 1) (T, s) 0 ∧
      (smoothingStrip (axis 2) (axis 1) (T, s) 0 = -(53 / 20) → T = -(12 / 5)) ∧
      -(1 / 4) ≤ smoothingStrip (axis 2) (axis 1) (T, s) 1 := by
  have := (strip_coord_bounds (d := 2) (d' := 1) (Or.inr (by decide)) hs
    (show -(12 / 5 : ℝ) < -(9 / 4) by norm_num)
    (lt_of_lt_of_le (by norm_num) (le_max_right T (5 / 2))) ⟨hT, le_max_left _ _⟩).2
  rw [axis_two.1, axis_two.2, axis_one.1, axis_one.2] at this
  simp only [mul_zero, mul_one, zero_add, add_zero, mul_neg] at this
  obtain ⟨⟨-, h2, h3⟩, h4, -, -⟩ := this
  exact ⟨by linarith, fun he => h3 (by linarith), h4⟩

/-- The two bands of the smoothing of the old crossing have no point of their plans in
common. -/
private theorem strip_zero_three_ne_two_one {T s T' s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (h0 : smoothingStrip (axis 0) (axis 3) (T, s) 0 = smoothingStrip (axis 2) (axis 1) (T', s') 0)
    (h1 : smoothingStrip (axis 0) (axis 3) (T, s) 1 =
      smoothingStrip (axis 2) (axis 1) (T', s') 1) : False := by
  have m1 := (strip_coord_bounds (d := 0) (d' := 3) (Or.inr (by decide)) hs
    (lt_of_le_of_lt (min_le_right T (-(5 / 2))) (by norm_num))
    (lt_of_lt_of_le (by norm_num) (le_max_right T (5 / 2)))
    ⟨min_le_left _ _, le_max_left _ _⟩).1
  have m2 := (strip_coord_bounds (d := 2) (d' := 1) (Or.inr (by decide)) hs'
    (lt_of_le_of_lt (min_le_right T' (-(5 / 2))) (by norm_num))
    (lt_of_lt_of_le (by norm_num) (le_max_right T' (5 / 2)))
    ⟨min_le_left _ _, le_max_left _ _⟩).1
  have he : smoothingStrip (axis 0) (axis 3) (T, s) =
      smoothingStrip (axis 2) (axis 1) (T', s') := by
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · rfl
  rw [he] at m1
  exact Set.disjoint_left.1 (disjoint_smoothingRegion (d := 0) (d' := 3) (Or.inr (by decide)))
    m1 m2

/-- The plan of the band of the smoothing of the new crossing which turns from the east to the
south of its chart, on the window `|m| ≤ 11/4`: both coordinates of the strip along its two
directions are at most `3`, with equality only at the two ends. -/
private theorem strip_cross_bounds {m s : ℝ} (hm : m ∈ Icc (-(11 / 4) : ℝ) (11 / 4))
    (hs : |s| ≤ 1) :
    (smoothingStrip (axis 0) (axis 3) (m, s) 0 ≤ 3 ∧
      (smoothingStrip (axis 0) (axis 3) (m, s) 0 = 3 → m = -(11 / 4))) ∧
    (-3 ≤ smoothingStrip (axis 0) (axis 3) (m, s) 1 ∧
      (smoothingStrip (axis 0) (axis 3) (m, s) 1 = -3 → m = 11 / 4)) := by
  have := (strip_coord_bounds (d := 0) (d' := 3) (Or.inr (by decide)) hs
    (show -(11 / 4 : ℝ) < -(9 / 4) by norm_num) (show (9 / 4 : ℝ) < 11 / 4 by norm_num) hm).2
  rw [axis_zero.1, axis_zero.2, axis_three.1, axis_three.2] at this
  simp only [mul_zero, mul_one, zero_add, add_zero, mul_neg] at this
  obtain ⟨⟨-, h2, h3⟩, -, h5, h6⟩ := this
  exact ⟨⟨by linarith, fun he => h3 (by linarith)⟩, by linarith, fun he => h6 (by linarith)⟩

/-! ### The five zones of the strand -/

/-- Up to `m = -47/4` the strand is the band of the smoothing of the old crossing which turns
from the east to the south. -/
private theorem zone_east {q : ℝ × ℝ} (hs : |q.2| ≤ 1) (h : q.1 ≤ -(47 / 4)) :
    cornerZeroTwo q = smoothingStrip (axis 0) (axis 3) ((q.1 + 815 / 4) / 80, q.2) :=
  cornerZeroTwo_eq_east (by linarith) (by linarith)

/-- For `-47/4 ≤ m ≤ -11/4` the strand is the sag, run through backwards. -/
private theorem zone_sag {q : ℝ × ℝ} (hs : |q.2| ≤ 1)
    (h : q.1 ∈ Icc (-(47 / 4) : ℝ) (-(11 / 4))) :
    cornerZeroTwo q = cornerSag ((1 / 4 - q.1) / 4, -q.2) :=
  cornerZeroTwo_eq_sag (by linarith) (by linarith [h.1]) (by linarith [h.2])

/-- For `|m| ≤ 11/4` the strand is the band of the smoothing of the new crossing. -/
private theorem zone_cross {q : ℝ × ℝ} (hs : |q.2| ≤ 1)
    (h : q.1 ∈ Icc (-(11 / 4) : ℝ) (11 / 4)) : cornerZeroTwo q = cornerArc 0 3 q :=
  cornerZeroTwo_eq_cross (by linarith) (by linarith [h.1]) (by linarith [h.2])

/-- For `11/4 ≤ m ≤ 47/4` the strand is the finger. -/
private theorem zone_finger {q : ℝ × ℝ} (hs : |q.2| ≤ 1)
    (h : q.1 ∈ Icc (11 / 4 : ℝ) (47 / 4)) :
    cornerZeroTwo q = cornerFinger ((q.1 + 1 / 4) / 4, q.2) :=
  cornerZeroTwo_eq_finger (by linarith) (by linarith [h.1]) (by linarith [h.2])

/-- From `m = 47/4` on the strand is the band of the smoothing of the old crossing which turns
north. -/
private theorem zone_north {q : ℝ × ℝ} (hs : |q.2| ≤ 1) (h : 47 / 4 ≤ q.1) :
    cornerZeroTwo q = smoothingStrip (axis 2) (axis 1) ((q.1 - 815 / 4) / 80, q.2) :=
  cornerZeroTwo_eq_north (by linarith) (by linarith)

/-- The band which turns from the east to the south lies east of the line `x = -1/4` and north
of the line `y = -53/20`. -/
private theorem east_plan {q : ℝ × ℝ} (hs : |q.2| ≤ 1) (h : q.1 ≤ -(47 / 4)) :
    -(1 / 4) ≤ cornerZeroTwo q 0 ∧ -(53 / 20) ≤ cornerZeroTwo q 1 ∧
      (cornerZeroTwo q 1 = -(53 / 20) → q.1 = -(47 / 4)) := by
  obtain ⟨a, b, c⟩ := strip_zero_three_bounds (T := (q.1 + 815 / 4) / 80) (s := q.2)
    (by linarith) hs
  rw [zone_east hs h]
  exact ⟨a, b, fun he => by linarith [c he]⟩

/-- The sag lies between the lines `x = -14/5 - 1/320` and `x = 1/4`, and between the lines
`y = -14/5 + 3/80` and `y = -53/20`. -/
private theorem sag_plan {q : ℝ × ℝ} (hs : |q.2| ≤ 1)
    (h : q.1 ∈ Icc (-(47 / 4) : ℝ) (-(11 / 4))) :
    (-(14 / 5) + 3 / 80 ≤ cornerZeroTwo q 1 ∧
        (cornerZeroTwo q 1 = -(14 / 5) + 3 / 80 → q.1 = -(11 / 4))) ∧
      cornerZeroTwo q 1 ≤ -(53 / 20) ∧ (cornerZeroTwo q 1 = -(53 / 20) → q.1 = -(47 / 4)) := by
  rw [zone_sag hs h, cornerSag_apply_one]
  exact ⟨⟨by linarith [h.2], fun he => by linarith⟩, by linarith [h.1], fun he => by linarith⟩

/-- The corner in the chart of the new crossing lies west of the line `x = -14/5 + 3/80` and
south of the line `y = -14/5 + 3/80`. -/
private theorem cross_plan {q : ℝ × ℝ} (hs : |q.2| ≤ 1)
    (h : q.1 ∈ Icc (-(11 / 4) : ℝ) (11 / 4)) :
    (cornerZeroTwo q 0 ≤ -(14 / 5) + 3 / 80 ∧
        (cornerZeroTwo q 0 = -(14 / 5) + 3 / 80 → q.1 = 11 / 4)) ∧
      cornerZeroTwo q 1 ≤ -(14 / 5) + 3 / 80 ∧
        (cornerZeroTwo q 1 = -(14 / 5) + 3 / 80 → q.1 = -(11 / 4)) := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := strip_cross_bounds (m := q.1) (s := q.2) h hs
  rw [zone_cross hs h, cornerArc_apply_zero, cornerArc_apply_one]
  exact ⟨⟨by linarith, fun he => b2 (by linarith)⟩, by linarith, fun he => a2 (by linarith)⟩

/-- The finger lies between the lines `x = -14/5 + 3/80` and `x = -53/20`. -/
private theorem finger_plan {q : ℝ × ℝ} (hs : |q.2| ≤ 1) (h : q.1 ∈ Icc (11 / 4 : ℝ) (47 / 4)) :
    (-(14 / 5) + 3 / 80 ≤ cornerZeroTwo q 0 ∧
        (cornerZeroTwo q 0 = -(14 / 5) + 3 / 80 → q.1 = 11 / 4)) ∧
      cornerZeroTwo q 0 ≤ -(53 / 20) ∧ (cornerZeroTwo q 0 = -(53 / 20) → q.1 = 47 / 4) := by
  rw [zone_finger hs h, cornerFinger_apply_zero]
  exact ⟨⟨by linarith [h.1], fun he => by linarith⟩, by linarith [h.2], fun he => by linarith⟩

/-- The band which turns north lies east of the line `x = -53/20` and north of the line
`y = -1/4`. -/
private theorem north_plan {q : ℝ × ℝ} (hs : |q.2| ≤ 1) (h : 47 / 4 ≤ q.1) :
    -(53 / 20) ≤ cornerZeroTwo q 0 ∧ (cornerZeroTwo q 0 = -(53 / 20) → q.1 = 47 / 4) ∧
      -(1 / 4) ≤ cornerZeroTwo q 1 := by
  obtain ⟨a, b, c⟩ := strip_two_one_bounds (T := (q.1 - 815 / 4) / 80) (s := q.2)
    (by linarith) hs
  rw [zone_north hs h]
  exact ⟨a, fun he => by linarith [b he], c⟩

/-! ### Each piece has an injective plan -/

/-- Two points of the plane `z = 0` with the same plan are equal. -/
private theorem eq_of_plan_eq {p p' : EuclideanSpace ℝ (Fin 3)} (h2 : p 2 = 0) (h2' : p' 2 = 0)
    (h0 : p 0 = p' 0) (h1 : p 1 = p' 1) : p = p' := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2.trans h2'.symm

/-- The plan of the strand is injective on the zone of the band which turns south. -/
private theorem inj_east {q q' : ℝ × ℝ} (hq : |q.2| ≤ 1) (hq' : |q'.2| ≤ 1)
    (h : q.1 ≤ -(47 / 4)) (h' : q'.1 ≤ -(47 / 4))
    (h0 : cornerZeroTwo q 0 = cornerZeroTwo q' 0)
    (h1 : cornerZeroTwo q 1 = cornerZeroTwo q' 1) : q = q' := by
  rw [zone_east hq h, zone_east hq' h'] at h0 h1
  obtain ⟨e1, e2⟩ := smoothingStrip_inj (Or.inr (by decide)) hq hq'
    (eq_of_plan_eq (smoothingStrip_apply_two _ _ _) (smoothingStrip_apply_two _ _ _) h0 h1)
  exact Prod.ext (by linarith) e2

/-- The plan of the strand is injective on the zone of the sag. -/
private theorem inj_sag {q q' : ℝ × ℝ} (hq : |q.2| ≤ 1) (hq' : |q'.2| ≤ 1)
    (h : q.1 ∈ Icc (-(47 / 4) : ℝ) (-(11 / 4))) (h' : q'.1 ∈ Icc (-(47 / 4) : ℝ) (-(11 / 4)))
    (h0 : cornerZeroTwo q 0 = cornerZeroTwo q' 0)
    (h1 : cornerZeroTwo q 1 = cornerZeroTwo q' 1) : q = q' := by
  rw [zone_sag hq h, zone_sag hq' h'] at h0 h1
  obtain ⟨e1, e2⟩ := Prod.mk.inj (cornerSag_plan_inj h0 h1)
  exact Prod.ext (by linarith) (by linarith)

/-- The plan of the strand is injective on the zone of the corner of the new crossing. -/
private theorem inj_cross {q q' : ℝ × ℝ} (hq : |q.2| ≤ 1) (hq' : |q'.2| ≤ 1)
    (h : q.1 ∈ Icc (-(11 / 4) : ℝ) (11 / 4)) (h' : q'.1 ∈ Icc (-(11 / 4) : ℝ) (11 / 4))
    (h0 : cornerZeroTwo q 0 = cornerZeroTwo q' 0)
    (h1 : cornerZeroTwo q 1 = cornerZeroTwo q' 1) : q = q' := by
  rw [zone_cross hq h, zone_cross hq' h'] at h0 h1
  exact cornerArc_plan_inj (d := 0) (d' := 3) (Or.inr (by decide)) hq hq' h0 h1

/-- The plan of the strand is injective on the zone of the finger. -/
private theorem inj_finger {q q' : ℝ × ℝ} (hq : |q.2| ≤ 1) (hq' : |q'.2| ≤ 1)
    (h : q.1 ∈ Icc (11 / 4 : ℝ) (47 / 4)) (h' : q'.1 ∈ Icc (11 / 4 : ℝ) (47 / 4))
    (h0 : cornerZeroTwo q 0 = cornerZeroTwo q' 0)
    (h1 : cornerZeroTwo q 1 = cornerZeroTwo q' 1) : q = q' := by
  rw [zone_finger hq h, zone_finger hq' h'] at h0 h1
  obtain ⟨e1, e2⟩ := Prod.mk.inj (cornerFinger_plan_inj h0 h1)
  exact Prod.ext (by linarith) e2

/-- The plan of the strand is injective on the zone of the band which turns north. -/
private theorem inj_north {q q' : ℝ × ℝ} (hq : |q.2| ≤ 1) (hq' : |q'.2| ≤ 1)
    (h : 47 / 4 ≤ q.1) (h' : 47 / 4 ≤ q'.1)
    (h0 : cornerZeroTwo q 0 = cornerZeroTwo q' 0)
    (h1 : cornerZeroTwo q 1 = cornerZeroTwo q' 1) : q = q' := by
  rw [zone_north hq h, zone_north hq' h'] at h0 h1
  obtain ⟨e1, e2⟩ := smoothingStrip_inj (Or.inr (by decide)) hq hq'
    (eq_of_plan_eq (smoothingStrip_apply_two _ _ _) (smoothingStrip_apply_two _ _ _) h0 h1)
  exact Prod.ext (by linarith) e2

/-! ### The crossing -/

/-- **The finger passes under the sag.**  If a point of the zone of the sag and a point of the
zone of the finger have the same plan, the point of the sag is higher by at least `11/1200`. -/
private theorem sag_over_finger {q q' : ℝ × ℝ} (hq : |q.2| ≤ 1) (hq' : |q'.2| ≤ 1)
    (h : q.1 ∈ Icc (-(47 / 4) : ℝ) (-(11 / 4))) (h' : q'.1 ∈ Icc (11 / 4 : ℝ) (47 / 4))
    (h1 : cornerZeroTwo q 1 = cornerZeroTwo q' 1) :
    q.1 < q'.1 ∧ cornerZeroTwo q' 2 + 11 / 1200 ≤ cornerZeroTwo q 2 := by
  refine ⟨by linarith [h.2, h'.1], ?_⟩
  rw [zone_sag hq h, zone_finger hq' h'] at h1 ⊢
  exact cornerFinger_add_le_cornerSag hq'
    (abs_le.2 ⟨by show -3 ≤ (1 / 4 - q.1) / 4; linarith [h.2],
      by show (1 / 4 - q.1) / 4 ≤ 3; linarith [h.1]⟩) h1.symm

/-! ### The plan of the strand -/

/-- The five zones cover the line. -/
private theorem zones (m : ℝ) : m ≤ -(47 / 4) ∨ m ∈ Icc (-(47 / 4) : ℝ) (-(11 / 4)) ∨
    m ∈ Icc (-(11 / 4) : ℝ) (11 / 4) ∨ m ∈ Icc (11 / 4 : ℝ) (47 / 4) ∨ 47 / 4 ≤ m := by
  rcases le_total m (-(47 / 4)) with h | h
  · exact Or.inl h
  rcases le_total m (-(11 / 4)) with h1 | h1
  · exact Or.inr (Or.inl ⟨h, h1⟩)
  rcases le_total m (11 / 4) with h2 | h2
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  rcases le_total m (47 / 4) with h3 | h3
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))

/-- Two points of the band `|s| ≤ 1` with the same plan, the first one in a zone which is not
later than the zone of the second one, are equal, or the second one lies under the first one,
lower by at least `11/1200`. -/
private theorem plan_cases_of_zone_le {q q' : ℝ × ℝ} (hq : |q.2| ≤ 1) (hq' : |q'.2| ≤ 1)
    (h0 : cornerZeroTwo q 0 = cornerZeroTwo q' 0) (h1 : cornerZeroTwo q 1 = cornerZeroTwo q' 1)
    (hz : (q.1 ≤ -(47 / 4)) ∨
      (q.1 ∈ Icc (-(47 / 4) : ℝ) (-(11 / 4)) ∧ -(47 / 4) ≤ q'.1) ∨
      (q.1 ∈ Icc (-(11 / 4) : ℝ) (11 / 4) ∧ -(11 / 4) ≤ q'.1) ∨
      (q.1 ∈ Icc (11 / 4 : ℝ) (47 / 4) ∧ 11 / 4 ≤ q'.1) ∨ (47 / 4 ≤ q.1 ∧ 47 / 4 ≤ q'.1)) :
    q = q' ∨ (q.1 < q'.1 ∧ cornerZeroTwo q' 2 + 11 / 1200 ≤ cornerZeroTwo q 2) := by
  rcases hz with z | ⟨z, hz'⟩ | ⟨z, hz'⟩ | ⟨z, hz'⟩ | ⟨z, hz'⟩
  · -- the first point on the band which turns south
    have a := east_plan hq z
    rcases zones q'.1 with z' | z' | z' | z' | z'
    · exact Or.inl (inj_east hq hq' z z' h0 h1)
    · have b := sag_plan hq' z'
      have e : q.1 = -(47 / 4) := a.2.2 (by linarith [a.2.1, b.2.1])
      exact Or.inl (inj_sag hq hq' ⟨e.ge, by linarith⟩ z' h0 h1)
    · have b := cross_plan hq' z'
      linarith [a.2.1, b.2.1]
    · have b := finger_plan hq' z'
      linarith [a.1, b.2.1]
    · rw [zone_east hq z, zone_north hq' z'] at h0 h1
      exact (strip_zero_three_ne_two_one hq hq' h0 h1).elim
  · -- the first point on the sag
    have a := sag_plan hq z
    rcases zones q'.1 with z' | z' | z' | z' | z'
    · exact Or.inl (inj_sag hq hq' z ⟨hz', by linarith⟩ h0 h1)
    · exact Or.inl (inj_sag hq hq' z z' h0 h1)
    · have b := cross_plan hq' z'
      have e : q'.1 = -(11 / 4) := b.2.2 (by linarith [a.1.1, b.2.1])
      exact Or.inl (inj_sag hq hq' z ⟨by linarith, e.le⟩ h0 h1)
    · exact Or.inr (sag_over_finger hq hq' z z' h1)
    · have b := north_plan hq' z'
      linarith [a.2.1, b.2.2]
  · -- the first point on the corner of the new crossing
    have a := cross_plan hq z
    rcases zones q'.1 with z' | z' | z' | z' | z'
    · linarith [z.1]
    · exact Or.inl (inj_cross hq hq' z ⟨hz', by linarith [z'.2]⟩ h0 h1)
    · exact Or.inl (inj_cross hq hq' z z' h0 h1)
    · have b := finger_plan hq' z'
      have e : q.1 = 11 / 4 := a.1.2 (by linarith [a.1.1, b.1.1])
      exact Or.inl (inj_finger hq hq' ⟨e.ge, by linarith⟩ z' h0 h1)
    · have b := north_plan hq' z'
      linarith [a.1.1, b.1]
  · -- the first point on the finger
    have a := finger_plan hq z
    rcases zones q'.1 with z' | z' | z' | z' | z'
    · linarith
    · linarith [z'.2]
    · exact Or.inl (inj_finger hq hq' z ⟨hz', by linarith [z'.2]⟩ h0 h1)
    · exact Or.inl (inj_finger hq hq' z z' h0 h1)
    · have b := north_plan hq' z'
      have e : q'.1 = 47 / 4 := b.2.1 (by linarith [a.2.1, b.1])
      exact Or.inl (inj_finger hq hq' z ⟨by linarith, e.le⟩ h0 h1)
  · exact Or.inl (inj_north hq hq' z hz' h0 h1)

/-- **The plan of the second strand of the `0`-smoothing of the corner model has one double
point.**  Two points of the band `|s| ≤ 1` with the same plan are equal, or the later one lies
under the earlier one, lower by at least `11/1200`: the finger passes under the sag. -/
theorem cornerZeroTwo_plan_cases {q q' : ℝ × ℝ} (hq : |q.2| ≤ 1) (hq' : |q'.2| ≤ 1)
    (h0 : cornerZeroTwo q 0 = cornerZeroTwo q' 0) (h1 : cornerZeroTwo q 1 = cornerZeroTwo q' 1) :
    q = q' ∨ (q.1 < q'.1 ∧ cornerZeroTwo q' 2 + 11 / 1200 ≤ cornerZeroTwo q 2) ∨
      (q'.1 < q.1 ∧ cornerZeroTwo q 2 + 11 / 1200 ≤ cornerZeroTwo q' 2) := by
  have key : ((q.1 ≤ -(47 / 4)) ∨
      (q.1 ∈ Icc (-(47 / 4) : ℝ) (-(11 / 4)) ∧ -(47 / 4) ≤ q'.1) ∨
      (q.1 ∈ Icc (-(11 / 4) : ℝ) (11 / 4) ∧ -(11 / 4) ≤ q'.1) ∨
      (q.1 ∈ Icc (11 / 4 : ℝ) (47 / 4) ∧ 11 / 4 ≤ q'.1) ∨ (47 / 4 ≤ q.1 ∧ 47 / 4 ≤ q'.1)) ∨
      ((q'.1 ≤ -(47 / 4)) ∨
      (q'.1 ∈ Icc (-(47 / 4) : ℝ) (-(11 / 4)) ∧ -(47 / 4) ≤ q.1) ∨
      (q'.1 ∈ Icc (-(11 / 4) : ℝ) (11 / 4) ∧ -(11 / 4) ≤ q.1) ∨
      (q'.1 ∈ Icc (11 / 4 : ℝ) (47 / 4) ∧ 11 / 4 ≤ q.1) ∨ (47 / 4 ≤ q'.1 ∧ 47 / 4 ≤ q.1)) := by
    rcases zones q.1 with z | z | z | z | z
    · exact Or.inl (Or.inl z)
    · rcases le_total (-(47 / 4)) q'.1 with h | h
      · exact Or.inl (Or.inr (Or.inl ⟨z, h⟩))
      · exact Or.inr (Or.inl h)
    · rcases le_total (-(11 / 4)) q'.1 with h | h
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨z, h⟩)))
      · rcases zones q'.1 with z' | z' | z' | z' | z'
        · exact Or.inr (Or.inl z')
        · exact Or.inr (Or.inr (Or.inl ⟨z', by linarith [z.1]⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨z', z.1⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by linarith [z'.1], by linarith⟩, z.1⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, z.1⟩)))
    · rcases le_total (11 / 4) q'.1 with h | h
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, h⟩))))
      · rcases zones q'.1 with z' | z' | z' | z' | z'
        · exact Or.inr (Or.inl z')
        · exact Or.inr (Or.inr (Or.inl ⟨z', by linarith [z.1]⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨z', by linarith [z.1]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z', z.1⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, z.1⟩))))
    · rcases le_total (47 / 4) q'.1 with h | h
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨z, h⟩))))
      · rcases zones q'.1 with z' | z' | z' | z' | z'
        · exact Or.inr (Or.inl z')
        · exact Or.inr (Or.inr (Or.inl ⟨z', by linarith⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨z', by linarith⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z', by linarith⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨z', z⟩))))
  rcases key with hz | hz
  · rcases plan_cases_of_zone_le hq hq' h0 h1 hz with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · rcases plan_cases_of_zone_le hq' hq h0.symm h1.symm hz with e | e
    · exact Or.inl e.symm
    · exact Or.inr (Or.inr e)

/-- Of two points of the window of the second strand of the `0`-smoothing of the corner model
with the same plan, the later one is strictly lower. -/
theorem cornerZeroTwo_plan_lt {q q' : ℝ × ℝ}
    (hq : q ∈ Icc (-(1695 / 4) : ℝ) (1695 / 4) ×ˢ Icc (-1 : ℝ) 1)
    (hq' : q' ∈ Icc (-(1695 / 4) : ℝ) (1695 / 4) ×ˢ Icc (-1 : ℝ) 1)
    (h0 : cornerZeroTwo q 0 = cornerZeroTwo q' 0) (h1 : cornerZeroTwo q 1 = cornerZeroTwo q' 1)
    (hlt : q.1 < q'.1) : cornerZeroTwo q' 2 < cornerZeroTwo q 2 := by
  rcases cornerZeroTwo_plan_cases (abs_le.2 hq.2) (abs_le.2 hq'.2) h0 h1 with e | e | e
  · rw [e] at hlt
    exact absurd hlt (lt_irrefl _)
  · linarith [e.2]
  · exact absurd hlt (not_lt.2 e.1.le)

/-- **The second strand of the `0`-smoothing of the corner model is injective on its window**:
its plan is injective except where the finger passes under the sag, and there the heights
differ. -/
theorem injOn_cornerZeroTwo :
    InjOn cornerZeroTwo (Icc (-(1695 / 4) : ℝ) (1695 / 4) ×ˢ Icc (-1 : ℝ) 1) := by
  intro q hq q' hq' he
  rcases cornerZeroTwo_plan_cases (abs_le.2 hq.2) (abs_le.2 hq'.2) (by rw [he]) (by rw [he])
    with e | e | e
  · exact e
  · rw [he] at e
    linarith [e.2]
  · rw [he] at e
    linarith [e.2]

end Skein.KCF
