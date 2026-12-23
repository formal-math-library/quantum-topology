/-
The columns of the pillow near the common edge, and the tetrahedra above them.
-/
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Crushing
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.HalfEdge

/-!
# Columns near the common edge

In a 0–2 move the columns of the pillow near the half `01` of the common edge run from the sides of
the second tetrahedron at one half of the edge through the new edge to the sides of the first
tetrahedron at the other half, and from there on through the tetrahedra around this half.  This
gives a chart: a continuous map of a block, which is injective above the lower ends of the columns
and maps the inner points onto an open set.

## Main definitions and results

* `SpineCalculus.Pillow.thinPoint`: the point of the chart at a height over a point of the base.
* `SpineCalculus.Pillow.exists_thinChart`: the properties of the chart.
-/

noncomputable section

open Set Equiv TuraevViro TuraevViro.GluedTetrahedra Topology
open ComparisonTheorems.IdealTriangulation
open scoped unitInterval

namespace SpineCalculus.Pillow

/-- The points of the base whose columns are close to the common edge. -/
def thinBase : Set (ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc (31 / 64) (33 / 64)

/-- The height over `z` and `w` up to which the chart at the common edge reaches. -/
def thinTop (z w : ℝ) : ℝ :=
  2 * len z w + (1 / 12 - bot w)

/-- The points of the base off its two long sides. -/
def thinInner : Set thinBase :=
  {b | b.1.2 ∈ Ioo (31 / 64) (33 / 64)}

/-- Near the common edge the lower ends are low. -/
theorem bot_le_iff_of_half {w : ℝ} : bot w ≤ 4 / 99 ↔ w ∈ Icc (31 / 64) (33 / 64) := by
  have hm := half_le_max w
  rw [bot, sub_le_comm, le_div_iff₀ (by linarith), mem_Icc]
  constructor
  · intro h
    constructor <;> linarith [le_max_left w (1 - w), le_max_right w (1 - w)]
  · intro h
    have : max w (1 - w) ≤ 33 / 64 := max_le (by linarith) (by linarith)
    linarith

/-- The lower ends are lowest over the inner points. -/
theorem bot_lt_iff_of_half {w : ℝ} : bot w < 4 / 99 ↔ w ∈ Ioo (31 / 64) (33 / 64) := by
  have hm := half_le_max w
  rw [bot, sub_lt_comm, lt_div_iff₀ (by linarith), mem_Ioo]
  constructor
  · intro h
    constructor <;> linarith [le_max_left w (1 - w), le_max_right w (1 - w)]
  · intro h
    have : max w (1 - w) < 33 / 64 := max_lt (by linarith) (by linarith)
    linarith

/-- The upper ends are high. -/
theorem third_le_top {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : 1 / 3 ≤ top z := by
  have hm := half_le_max z
  have h1 : max z (1 - z) ≤ 1 := max_le hz.2 (by linarith [hz.1])
  rw [top, le_sub_iff_add_le, le_div_iff₀ (by linarith)]
  linarith

/-- The columns close to the common edge are long. -/
theorem len_pos_of_thin {b : ℝ × ℝ} (hb : b ∈ thinBase) : 1 / 4 < len b.1 b.2 := by
  have h1 := third_le_top hb.1
  have h2 := bot_le_iff_of_half.2 hb.2
  unfold len
  linarith

/-- They are columns. -/
theorem mem_base_of_thin {b : ℝ × ℝ} (hb : b ∈ thinBase) : b ∈ base := by
  have := len_pos_of_thin hb
  exact ⟨hb.1, ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩, by linarith⟩

/-- The chart reaches above the columns. -/
theorem two_mul_len_lt_thinTop {b : ℝ × ℝ} (hb : b ∈ thinBase) :
    2 * len b.1 b.2 < thinTop b.1 b.2 := by
  have h2 := bot_le_iff_of_half.2 hb.2
  unfold thinTop
  linarith

/-- The lower end of a column, with a sign that tells the side on which it lies. -/
def sideX (w : ℝ) : ℝ :=
  2 * (2 * w - 1) / (3 * max w (1 - w))

/-- On the first side the sign is positive. -/
theorem sideX_of_ge {w : ℝ} (h : 1 / 2 ≤ w) : sideX w = bot w := by
  rw [sideX, bot, max_eq_left (by linarith)]
  field_simp
  ring

/-- On the second side the sign is negative. -/
theorem sideX_of_le {w : ℝ} (h : w ≤ 1 / 2) : sideX w = -bot w := by
  rw [sideX, bot, max_eq_right (by linarith)]
  have : (1 - w) ≠ 0 := by linarith
  field_simp
  ring

/-- Without its sign it is the height of the lower end. -/
theorem abs_sideX (w : ℝ) : |sideX w| = bot w := by
  rcases le_total (1 / 2) w with h | h
  · rw [sideX_of_ge h, abs_of_nonneg (bot_nonneg w)]
  · rw [sideX_of_le h, abs_neg, abs_of_nonneg (bot_nonneg w)]

/-- It depends continuously on the column. -/
theorem continuous_sideX : Continuous sideX := by
  unfold sideX
  refine Continuous.div (by fun_prop) (by fun_prop) fun w => ?_
  have := half_le_max w
  positivity

/-- It tells the column apart from the others. -/
theorem sideX_injective : Function.Injective sideX := by
  intro w w' h
  have h1 : bot w = bot w' := by rw [← abs_sideX, h, abs_sideX]
  have hm : 0 < max w (1 - w) := by linarith [half_le_max w]
  have hm' : 0 < max w' (1 - w') := by linarith [half_le_max w']
  have h2 : max w (1 - w) = max w' (1 - w') := by
    have : 2 / (3 * max w (1 - w)) = 2 / (3 * max w' (1 - w')) := by
      unfold bot at h1
      linarith
    rw [div_eq_div_iff (by positivity) (by positivity)] at this
    linarith
  unfold sideX at h
  rw [h2, div_left_inj' (by positivity)] at h
  linarith

/-- Every small number comes from a column. -/
theorem exists_sideX_eq {x : ℝ} (hx : |x| ≤ 1 / 12) : ∃ w, sideX w = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rcases le_total 0 x with h | h
  · have h3 : 0 < 4 - 3 * x := by linarith
    refine ⟨2 / (4 - 3 * x), ?_⟩
    have h4 : 1 / 2 ≤ 2 / (4 - 3 * x) := by
      rw [le_div_iff₀ h3]
      linarith
    rw [sideX_of_ge h4, bot, max_eq_left (by linarith)]
    field_simp
    ring
  · have h3 : 0 < 4 + 3 * x := by linarith
    refine ⟨1 - 2 / (4 + 3 * x), ?_⟩
    have h4 : 1 / 2 ≤ 2 / (4 + 3 * x) := by
      rw [le_div_iff₀ h3]
      linarith
    rw [sideX_of_le (by linarith), bot, max_eq_right (by linarith), sub_sub_cancel]
    field_simp
    ring

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')

/-- The points of the pillow depend continuously on their coordinates. -/
theorem continuous_pillowPoint (j : Fin 2) : Continuous (pillowPoint m j) :=
  (continuous_gluedPoint T' _).comp (continuous_permPoint _)

/-- The points of the columns depend continuously on their places and heights. -/
theorem continuous_column {Y : Type*} [TopologicalSpace Y] {z w h : Y → ℝ} (hz : Continuous z)
    (hw : Continuous w) (hh : Continuous h) (hb : ∀ y, (z y, w y) ∈ base) (h0 : ∀ y, 0 ≤ h y)
    (h1 : ∀ y, h y ≤ 2 * len (z y) (w y)) : Continuous fun y => column m (z y) (w y) (h y) := by
  have hbot := continuous_bot.comp hw
  have htop := continuous_top.comp hz
  have hlen : Continuous fun y => len (z y) (w y) := htop.sub hbot
  have e : ∀ y, bot (w y) + len (z y) (w y) = top (z y) := fun y => by unfold len; ring
  have hl : ∀ y, 0 ≤ len (z y) (w y) := fun y => (hb y).2.2
  refine Continuous.congr (f := fun y => if h y ≤ len (z y) (w y) then
    pillowPoint m 1 (piece (z y) (w y) (bot (w y) + min (h y) (len (z y) (w y)))) else
      pillowPoint m 0 (piece (z y) (w y) (top (z y) - (max (h y) (len (z y) (w y)) -
        len (z y) (w y))))) ?_ fun y => ?_
  · refine Continuous.if_le ?_ ?_ hh hlen fun y hy => ?_
    · exact (continuous_pillowPoint m 1).comp (continuous_piece hz hw (hbot.add (hh.min hlen))
        fun y => ⟨(hb y).1, (hb y).2.1, le_add_of_nonneg_right (le_min (h0 y) (hl y)),
          by linarith [e y, min_le_right (h y) (len (z y) (w y))]⟩)
    · exact (continuous_pillowPoint m 0).comp (continuous_piece hz hw
        (htop.sub ((hh.max hlen).sub hlen)) fun y => ⟨(hb y).1, (hb y).2.1,
          by linarith [e y, h1 y, hl y, max_le (h1 y) (by linarith [hl y] :
            len (z y) (w y) ≤ 2 * len (z y) (w y))],
          by linarith [le_max_right (h y) (len (z y) (w y))]⟩)
    · rw [hy, min_self, max_self, ← column_of_ge m (hb y) le_rfl, column, if_pos le_rfl]
  · rcases le_or_gt (h y) (len (z y) (w y)) with hy | hy
    · rw [if_pos hy, column, if_pos hy, min_eq_left hy]
    · rw [if_neg hy.not_ge, column, if_neg hy.not_ge, max_eq_left hy.le]

/-- The height in the chart of a point with a height between `0` and `1`. -/
def thinHeight (p : thinBase × unitInterval) : ℝ :=
  p.2 * thinTop p.1.1.1 p.1.1.2

/-- The heights in the chart. -/
theorem thinHeight_mem (p : thinBase × unitInterval) :
    thinHeight p ∈ Icc 0 (thinTop p.1.1.1 p.1.1.2) := by
  have h1 := len_pos_of_thin p.1.2
  have h2 := two_mul_len_lt_thinTop p.1.2
  exact ⟨mul_nonneg p.2.2.1 (by linarith), mul_le_of_le_one_left (by linarith) p.2.2.2⟩

/-- The length of a column depends continuously on its place. -/
theorem continuous_len {Y : Type*} [TopologicalSpace Y] {z w : Y → ℝ} (hz : Continuous z)
    (hw : Continuous w) : Continuous fun y => len (z y) (w y) :=
  (continuous_top.comp hz).sub (continuous_bot.comp hw)

/-- The height in the chart is continuous. -/
theorem continuous_thinHeight : Continuous thinHeight := by
  have hz : Continuous fun p : thinBase × unitInterval => p.1.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hw : Continuous fun p : thinBase × unitInterval => p.1.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  exact (continuous_subtype_val.comp continuous_snd).mul
    ((continuous_const.mul (continuous_len hz hw)).add
      (continuous_const.sub (continuous_bot.comp hw)))

/-- The point over the diameter of the half tube above a column. -/
def thinTube (p : thinBase × unitInterval) : HalfTube :=
  ⟨(p.1.1.1, sideX p.1.1.2, max 0 (thinHeight p - 2 * len p.1.1.1 p.1.1.2)), p.1.2.1,
    le_max_left _ _, by
      have h1 := (thinHeight_mem p).2
      have h2 := bot_le_iff_of_half.2 p.1.2.2
      rw [abs_sideX, ← le_sub_iff_add_le']
      refine max_le (by linarith) ?_
      unfold thinTop at h1
      linarith⟩

/-- The point of the half tube is continuous. -/
theorem continuous_thinTube : Continuous thinTube := by
  have hz : Continuous fun p : thinBase × unitInterval => p.1.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hw : Continuous fun p : thinBase × unitInterval => p.1.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  exact Continuous.subtype_mk (hz.prodMk ((continuous_sideX.comp hw).prodMk (continuous_const.max
    (continuous_thinHeight.sub (continuous_const.mul (continuous_len hz hw)))))) _

variable (e : GluedSpace T'.side T'.perm (fun _ _ => True) ≃ₜ GluedSpace T'.side T'.perm T'.ideal)

/-- The point of the chart: up to the height `2 * len z w` it lies on a column, above it in the half
of the tube around the common edge. -/
def thinPoint (p : thinBase × unitInterval) : GluedSpace T'.side T'.perm T'.ideal :=
  if thinHeight p ≤ 2 * len p.1.1.1 p.1.1.2 then column m p.1.1.1 p.1.1.2 (thinHeight p) else
    e (halfTubePoint T'.perm_apex (m.pillow 0, m.label 0) (thinTube p))

variable {e}
  (he : ∀ t (x : IdealPiece), e (toGluedSpace T'.side T'.perm ⟨t, x⟩) = gluedPoint T' t x)

include he in
/-- The two parts of the chart fit together. -/
theorem thinPoint_of_ge {p : thinBase × unitInterval}
    (h : 2 * len p.1.1.1 p.1.1.2 ≤ thinHeight p) : thinPoint m e p =
      e (halfTubePoint T'.perm_apex (m.pillow 0, m.label 0) (thinTube p)) := by
  rcases h.eq_or_lt with h | h
  swap
  · rw [thinPoint, if_neg h.not_ge]
  have hb := mem_base_of_thin p.1.2
  have hl := len_pos_of_thin p.1.2
  have e1 : top p.1.1.1 - (2 * len p.1.1.1 p.1.1.2 - len p.1.1.1 p.1.1.2) = bot p.1.1.2 := by
    unfold len
    ring
  have ht : bot p.1.1.2 ≤ top p.1.1.1 := sub_nonneg.1 hb.2.2
  have ht1 := ht.trans (top_le_one _)
  have hx := piece_val hb.1 hb.2.1 le_rfl ht
  rw [thinPoint, if_pos h.ge, ← h, column_of_ge m hb (by linarith), e1]
  have hs : (piece p.1.1.1 p.1.1.2 (bot p.1.1.2)).1 2 + (piece p.1.1.1 p.1.1.2 (bot p.1.1.2)).1 3 =
      bot p.1.1.2 := by
    rw [hx]
    exact (place_colPoint (bot_nonneg _) ht1).2.2
  rw [halfTubePoint_side T'.perm_apex (m.pillow 0, m.label 0) (p := thinTube p)
    (w := piece p.1.1.1 p.1.1.2 (bot p.1.1.2))]
  · exact (he _ _).symm
  · change max 0 _ = 0
    rw [h, sub_self, max_self]
  · rw [hs, hx]
    change _ = 2 / 3 - p.1.1.1 * _
    simp [colPoint]
  · rcases le_total (1 / 2) p.1.1.2 with h' | h'
    · have h2 : (piece p.1.1.1 p.1.1.2 (bot p.1.1.2)).1 2 = 0 := by
        rw [hx]
        exact (colPoint_two le_rfl ht1).2 ⟨rfl, h'⟩
      refine .inl ⟨h2, ?_⟩
      change sideX _ = _
      rw [sideX_of_ge h']
      linarith
    · have h3 : (piece p.1.1.1 p.1.1.2 (bot p.1.1.2)).1 3 = 0 := by
        rw [hx]
        exact (colPoint_three le_rfl ht1).2 ⟨rfl, h'⟩
      refine .inr ⟨h3, ?_⟩
      change sideX _ = _
      rw [sideX_of_le h']
      linarith

include he in
/-- The chart is continuous. -/
theorem continuous_thinPoint : Continuous (thinPoint m e) := by
  have hz : Continuous fun p : thinBase × unitInterval => p.1.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hw : Continuous fun p : thinBase × unitInterval => p.1.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  have hl : Continuous fun p : thinBase × unitInterval => 2 * len p.1.1.1 p.1.1.2 :=
    continuous_const.mul (continuous_len hz hw)
  refine Continuous.congr (f := fun p => if thinHeight p ≤ 2 * len p.1.1.1 p.1.1.2 then
    column m p.1.1.1 p.1.1.2 (min (thinHeight p) (2 * len p.1.1.1 p.1.1.2)) else
      e (halfTubePoint T'.perm_apex (m.pillow 0, m.label 0) (thinTube p))) ?_ fun p => ?_
  · refine Continuous.if_le (continuous_column m hz hw (continuous_thinHeight.min hl)
      (fun p => mem_base_of_thin p.1.2)
      (fun p => le_min (thinHeight_mem p).1 (by linarith [len_pos_of_thin p.1.2]))
      fun p => min_le_right _ _) (e.continuous.comp ((continuous_halfTubePoint _ _).comp
        continuous_thinTube)) continuous_thinHeight hl fun p hp => ?_
    rw [← thinPoint_of_ge m he hp.ge, thinPoint, if_pos hp.le, hp, min_self]
  · by_cases h : thinHeight p ≤ 2 * len p.1.1.1 p.1.1.2
    · rw [if_pos h, thinPoint, if_pos h, min_eq_left h]
    · rw [if_neg h, thinPoint, if_neg h]

variable (hI : ∀ t a, T'.ideal t a)
  (hrev : ∀ t b c, b ≠ c → ¬Relation.EqvGen T'.DirectedEdgeStep (t, b, c) (t, c, b))

include he hI hrev in
/-- The half tube contains no point of the pillow off its outer sides. -/
theorem halfTubePoint_ne_pillowPoint {p : HalfTube} {j : Fin 2} {x : IdealPiece}
    (hx : placeW x.1 ∈ Icc (31 / 64) (33 / 64)) (h2 : x.1 2 ≠ 0) (h3 : x.1 3 ≠ 0) :
    e (halfTubePoint T'.perm_apex (m.pillow 0, m.label 0) p) ≠ pillowPoint m j x := by
  intro h
  obtain ⟨k, w, hk, hk', hw, hp⟩ :=
    exists_halfTubePoint_eq T'.perm_apex _ (sectors_half_ne_one m 0) p
  rw [hp] at h
  obtain ⟨i, h4, h5, -⟩ := eq_of_gluedPoint_eq_pillowPoint m hI h2 h3 (h.symm.trans (he _ _))
  obtain ⟨-, h6, -⟩ := eq_of_near_half m hrev hx hw (i := 0) (k := k) (j := i)
    (Sigma.ext h4 (heq_of_eq h5))
  exact absurd (Int.le_of_dvd hk ((zpow_turn_eq_iff _ _ _).1 h6)) (by omega)

include he hrev in
/-- The half tube contains no point of the middle part of the second tetrahedron. -/
theorem halfTubePoint_ne_pillowPoint_one {p : HalfTube} {x : IdealPiece}
    (hx : placeW x.1 ∈ Icc (31 / 64) (33 / 64)) :
    e (halfTubePoint T'.perm_apex (m.pillow 0, m.label 0) p) ≠ pillowPoint m 1 x := by
  intro h
  obtain ⟨k, w, hk, hk', hw, hp⟩ :=
    exists_halfTubePoint_eq T'.perm_apex _ (sectors_half_ne_one m 0) p
  rw [hp] at h
  obtain ⟨l, v, hv, hv'⟩ := exists_flagPoint_eq T'.perm_apex _ hw
    (e.injective (h.trans (he _ _).symm))
  exact absurd (eq_of_near_half m hrev hx hv' hv).1 (by decide)

/-- A point of a column in the coordinates of its tetrahedron. -/
theorem exists_column_eq_piece {z w t : ℝ} (hb : (z, w) ∈ base) (h0 : 0 ≤ t)
    (h1 : t ≤ 2 * len z w) : ∃ (j : Fin 2) (s : ℝ), column m z w t = pillowPoint m j (piece z w s) ∧
      bot w ≤ s ∧ s ≤ top z ∧ (j = 1 ∧ s = bot w + t ∨ j = 0 ∧ s = top z - (t - len z w)) := by
  have e1 : bot w + len z w = top z := by unfold len; ring
  rcases le_total t (len z w) with h | h
  · exact ⟨1, bot w + t, by rw [column, if_pos h], by linarith, by linarith, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨0, _, column_of_ge m hb h, by linarith, by linarith, .inr ⟨rfl, rfl⟩⟩

include hI in
/-- The inner points of a column lie on no other column. -/
theorem eq_of_column_eq {z w t z' w' t' : ℝ} (hb : (z, w) ∈ base) (h0 : 0 < t)
    (h1 : t < 2 * len z w) (hb' : (z', w') ∈ base) (h0' : 0 ≤ t') (h1' : t' ≤ 2 * len z' w')
    (h : column m z w t = column m z' w' t') : z = z' ∧ w = w' ∧ t = t' := by
  obtain ⟨j, s, hs, hs0, hs1, hj⟩ := exists_column_eq_piece m hb h0.le h1.le
  obtain ⟨j', s', hs', hs0', hs1', hj'⟩ := exists_column_eq_piece m hb' h0' h1'
  have e1 : bot w + len z w = top z := by unfold len; ring
  have hne : s ≠ bot w := by
    rcases hj with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro h <;> linarith
  have hx := piece_val hb.1 hb.2.1 hs0 hs1
  have ht := hs1.trans (top_le_one z)
  rw [hs, hs'] at h
  obtain ⟨i, h2, h3, h4⟩ := eq_of_gluedPoint_eq_pillowPoint m hI
    (by rw [hx]; exact fun h => hne ((colPoint_two hs0 ht).1 h).1)
    (by rw [hx]; exact fun h => hne ((colPoint_three hs0 ht).1 h).1) h
  obtain rfl := m.pillow_injective h2
  obtain ⟨a1, a2, a3⟩ := place_piece hb hs0 hs1
  obtain ⟨b1, b2, b3⟩ := place_piece hb' hs0' hs1'
  rw [permPoint_injective _ h3] at b1 b2 b3
  obtain rfl := a1.symm.trans b1
  obtain rfl := a2.symm.trans b2
  obtain rfl := a3.symm.trans b3
  refine ⟨rfl, rfl, ?_⟩
  rw [hx, colPoint_upper ((bot_nonneg w).trans hs0) hs1] at h4
  rcases hj with ⟨rfl, h6⟩ | ⟨rfl, h6⟩ <;> rcases hj' with ⟨rfl, h7⟩ | ⟨rfl, h7⟩
  · linarith
  · have := h4.resolve_left (by decide)
    linarith
  · have := h4.resolve_left (by decide)
    linarith
  · linarith

/-- A point of the chart is known by its column and its height. -/
theorem eq_of_thinHeight_eq {p q : thinBase × unitInterval} (h1 : p.1.1.1 = q.1.1.1)
    (h2 : p.1.1.2 = q.1.1.2) (h : thinHeight p = thinHeight q) : p = q := by
  have h3 := len_pos_of_thin q.1.2
  have h4 := two_mul_len_lt_thinTop q.1.2
  unfold thinHeight at h
  rw [h1, h2] at h
  exact Prod.ext (Subtype.ext (Prod.ext h1 h2))
    (Subtype.ext (mul_right_cancel₀ (by linarith : thinTop q.1.1.1 q.1.1.2 ≠ 0) h))

/-- A half of the common edge is not glued to itself with its ends exchanged. -/
theorem zpow_turn_half_ne
    (hrev : ∀ t b c, b ≠ c → ¬Relation.EqvGen T'.DirectedEdgeStep (t, b, c) (t, c, b)) (i : Fin 2)
    (k : ℤ) : (turn T'.perm_apex ^ k) (m.pillow i, m.label i) ≠
      reorder T'.Tet (swap 0 1) (m.pillow i, m.label i) := fun e =>
  hrev _ _ _ ((m.label i).injective.ne (by decide)) ((eqvGen_swap_iff T' _).2 ⟨k, e⟩)

include he hI hrev in
/-- Above the lower ends of the columns the chart is injective. -/
theorem eq_of_thinPoint_eq {p q : thinBase × unitInterval} (hp : 0 < p.2)
    (h : thinPoint m e q = thinPoint m e p) : q = p := by
  have key : ∀ p q : thinBase × unitInterval, 0 < thinHeight p →
      thinHeight p < 2 * len p.1.1.1 p.1.1.2 → thinPoint m e q = thinPoint m e p → q = p := by
    intro p q h0 h1 h
    have hb := mem_base_of_thin p.1.2
    rw [thinPoint.eq_1 m e p, if_pos h1.le] at h
    rcases le_total (thinHeight q) (2 * len q.1.1.1 q.1.1.2) with hq | hq
    · rw [thinPoint, if_pos hq] at h
      obtain ⟨a1, a2, a3⟩ := eq_of_column_eq m hI hb h0 h1 (mem_base_of_thin q.1.2)
        (thinHeight_mem q).1 hq h.symm
      exact (eq_of_thinHeight_eq a1 a2 a3).symm
    · obtain ⟨j, s, hs, hs0, hs1, hj⟩ := exists_column_eq_piece m hb h0.le h1.le
      have e1 : bot p.1.1.2 + len p.1.1.1 p.1.1.2 = top p.1.1.1 := by unfold len; ring
      have hne : s ≠ bot p.1.1.2 := by
        rcases hj with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro h <;> linarith
      have hx := piece_val hb.1 hb.2.1 hs0 hs1
      have ht := hs1.trans (top_le_one _)
      rw [thinPoint_of_ge m he hq, hs] at h
      refine absurd h (halfTubePoint_ne_pillowPoint m he hI hrev ?_ ?_ ?_)
      · rw [(place_piece hb hs0 hs1).2.1]
        exact p.1.2.2
      · rw [hx]
        exact fun h => hne ((colPoint_two hs0 ht).1 h).1
      · rw [hx]
        exact fun h => hne ((colPoint_three hs0 ht).1 h).1
  have hp0 : 0 < thinHeight p := mul_pos hp (by
    linarith [len_pos_of_thin p.1.2, two_mul_len_lt_thinTop p.1.2])
  rcases lt_or_ge (thinHeight p) (2 * len p.1.1.1 p.1.1.2) with h1 | h1
  · exact key p q hp0 h1 h
  rcases lt_or_ge (thinHeight q) (2 * len q.1.1.1 q.1.1.2) with h2 | h2
  · rcases (thinHeight_mem q).1.eq_or_lt with h3 | h3
    · have hb := mem_base_of_thin q.1.2
      have ht : bot q.1.1.2 ≤ top q.1.1.1 := sub_nonneg.1 hb.2.2
      rw [thinPoint_of_ge m he h1, thinPoint, if_pos h2.le, ← h3, column, if_pos hb.2.2,
        add_zero] at h
      refine absurd h.symm (halfTubePoint_ne_pillowPoint_one m he hrev ?_)
      rw [(place_piece hb le_rfl ht).2.1]
      exact q.1.2.2
    · exact (key q p h3 h2 h.symm).symm
  · rw [thinPoint_of_ge m he h1, thinPoint_of_ge m he h2] at h
    have h3 := halfTubePoint_injective T'.perm_apex _ (sectors_half_ne_one m 0)
      (zpow_turn_half_ne m hrev 0) (e.injective h)
    have a1 : q.1.1.1 = p.1.1.1 := congrArg (fun t => t.1.1) h3
    have a2 : q.1.1.2 = p.1.1.2 := sideX_injective (congrArg (fun t => t.1.2.1) h3)
    have a3 : max 0 (thinHeight q - _) = max 0 (thinHeight p - _) := congrArg (fun t => t.1.2.2) h3
    rw [max_eq_right (sub_nonneg.2 h2), max_eq_right (sub_nonneg.2 h1), a1, a2] at a3
    exact eq_of_thinHeight_eq a1 a2 (sub_left_injective a3)

include he hrev in
/-- The lower ends of the columns are different. -/
theorem eq_of_thinPoint_zero_eq {b c : thinBase}
    (h : thinPoint m e (b, 0) = thinPoint m e (c, 0)) : b = c := by
  have key : ∀ b : thinBase, thinPoint m e (b, 0) =
      e (ComparisonTheorems.IdealTriangulation.edgePoint T'.perm_apex (m.pillow 1, m.label 1) 0
        (piece b.1.1 b.1.2 (bot b.1.2))) := by
    intro b
    have h1 : thinHeight (b, 0) = 0 := zero_mul _
    have h2 := len_pos_of_thin b.2
    rw [thinPoint, h1, if_pos (by simp only; linarith), column, if_pos (by simp only; linarith),
      add_zero]
    exact (he _ _).symm
  have hb := mem_base_of_thin b.2
  have hc := mem_base_of_thin c.2
  have htb : bot b.1.2 ≤ top b.1.1 := sub_nonneg.1 hb.2.2
  have htc : bot c.1.2 ≤ top c.1.1 := sub_nonneg.1 hc.2.2
  obtain ⟨a1, a2, a3⟩ := place_piece hb le_rfl htb
  obtain ⟨b1, b2, b3⟩ := place_piece hc le_rfl htc
  rw [key, key] at h
  have h1 := eq_of_edgePoint_zero_eq T'.perm_apex _ (sectors_half_ne_one m 1)
    (zpow_turn_half_ne m hrev 1) (v := piece b.1.1 b.1.2 (bot b.1.2))
    (w := piece c.1.1 c.1.2 (bot c.1.2))
    (a3.trans_le (by linarith [bot_le_iff_of_half.2 b.2.2]))
    (b3.trans_le (by linarith [bot_le_iff_of_half.2 c.2.2])) (e.injective h)
  rw [h1] at a1 a2
  exact Subtype.ext (Prod.ext (a1.symm.trans b1) (a2.symm.trans b2))

/-- Every height of the chart is reached. -/
theorem exists_thinHeight_eq (b : thinBase) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ thinTop b.1.1 b.1.2) :
    ∃ h : unitInterval, thinHeight (b, h) = t := by
  have h2 : 0 < thinTop b.1.1 b.1.2 := by
    linarith [len_pos_of_thin b.2, two_mul_len_lt_thinTop b.2]
  exact ⟨⟨t / thinTop b.1.1 b.1.2, div_nonneg h0 h2.le, (div_le_one h2).2 h1⟩,
    div_mul_cancel₀ _ h2.ne'⟩

/-- The middle part of the pillow lies in the chart. -/
theorem pillowPoint_mem_range (j : Fin 2) {x : IdealPiece}
    (hx : placeW x.1 ∈ Icc (31 / 64) (33 / 64)) : pillowPoint m j x ∈ range (thinPoint m e) := by
  obtain ⟨t, ⟨h0, h1⟩, h⟩ := exists_eq_column m j x
  have hb : (placeZ x.1, placeW x.1) ∈ thinBase := ⟨(place_mem x).1, hx⟩
  obtain ⟨s, hs⟩ := exists_thinHeight_eq ⟨_, hb⟩ h0
    (h1.trans (two_mul_len_lt_thinTop hb).le)
  exact ⟨(⟨_, hb⟩, s), by rw [h, thinPoint, hs, if_pos h1]⟩

include he in
/-- The middle part of the half tube lies in the chart. -/
theorem halfTubePoint_mem_range {p : HalfTube} (hp : |p.1.2.1| ≤ 4 / 99) :
    e (halfTubePoint T'.perm_apex (m.pillow 0, m.label 0) p) ∈ range (thinPoint m e) := by
  obtain ⟨w, hw⟩ := exists_sideX_eq (hp.trans (by norm_num))
  have hb : (p.1.1, w) ∈ thinBase :=
    ⟨p.2.1, bot_le_iff_of_half.1 (by rwa [← abs_sideX, hw])⟩
  have h1 : p.1.2.2 ≤ 1 / 12 - bot w := by
    have := p.2.2.2
    rw [← hw, abs_sideX] at this
    linarith
  have hl := len_pos_of_thin hb
  obtain ⟨s, hs⟩ := exists_thinHeight_eq ⟨_, hb⟩ (t := 2 * len p.1.1 w + p.1.2.2)
    (by simp only at hl; linarith [p.2.2.1]) (by unfold thinTop; simp only; linarith)
  refine ⟨(⟨_, hb⟩, s), ?_⟩
  rw [thinPoint_of_ge m he (by rw [hs]; simp only; linarith [p.2.2.1])]
  refine congrArg (fun p => e (halfTubePoint _ _ p)) (Subtype.ext (Prod.ext rfl (Prod.ext hw ?_)))
  change max 0 (thinHeight _ - 2 * len p.1.1 w) = p.1.2.2
  rw [hs, add_sub_cancel_left, max_eq_right p.2.2.1]

include hI in
/-- Around the inner points of the columns the chart covers the space. -/
theorem range_mem_nhds_of_lt {p : thinBase × unitInterval} (hp : p.1 ∈ thinInner)
    (h0 : 0 < thinHeight p) (h1 : thinHeight p < 2 * len p.1.1.1 p.1.1.2) :
    range (thinPoint m e) ∈ 𝓝 (thinPoint m e p) := by
  have := GluedSpace.t2Space_of_forall_ideal (side := T'.side) (perm := T'.perm) hI
  have := compactSpace_truncatedTetrahedron fun _ => True
  let K : Set (GluedSpace T'.side T'.perm T'.ideal) :=
    (⋃ t : T.Tet, range (gluedPoint T' (m.keep t).1)) ∪
      ⋃ j, pillowPoint m j '' {x | placeW x.1 ∉ Ioo (31 / 64) (33 / 64)}
  have hK : IsClosed K := by
    refine (isClosed_iUnion_of_finite fun t =>
      (isCompact_range (continuous_gluedPoint T' _)).isClosed).union
        (isClosed_iUnion_of_finite fun j => ?_)
    exact (((isOpen_Ioo.preimage continuous_placeW).isClosed_compl).isCompact.image
      (continuous_pillowPoint m j)).isClosed
  refine Filter.mem_of_superset (hK.isOpen_compl.mem_nhds ?_) ?_
  · have hb := mem_base_of_thin p.1.2
    obtain ⟨j, s, hs, hs0, hs1, hj⟩ := exists_column_eq_piece m hb h0.le h1.le
    have e1 : bot p.1.1.2 + len p.1.1.1 p.1.1.2 = top p.1.1.1 := by unfold len; ring
    have hne : s ≠ bot p.1.1.2 := by
      rcases hj with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro h <;> linarith
    have hx := piece_val hb.1 hb.2.1 hs0 hs1
    have ht := hs1.trans (top_le_one _)
    rw [thinPoint, if_pos h1.le, hs]
    have key : ∀ u y, gluedPoint T' u y = pillowPoint m j (piece p.1.1.1 p.1.1.2 s) →
        ∃ i, u = m.pillow i ∧ y = permPoint (m.label i) (piece p.1.1.1 p.1.1.2 s) := by
      intro u y h
      obtain ⟨i, h2, h3, -⟩ := eq_of_gluedPoint_eq_pillowPoint m hI
        (by rw [hx]; exact fun h => hne ((colPoint_two hs0 ht).1 h).1)
        (by rw [hx]; exact fun h => hne ((colPoint_three hs0 ht).1 h).1) h.symm
      exact ⟨i, h2, h3⟩
    rintro (h | h)
    · obtain ⟨t, y, h⟩ := mem_iUnion.1 h
      obtain ⟨i, h2, -⟩ := key _ _ h
      exact (m.keep t).2 ⟨i, h2.symm⟩
    · obtain ⟨j', x, hx', h⟩ := mem_iUnion.1 h
      obtain ⟨i, h2, h3⟩ := key _ _ h
      obtain rfl := m.pillow_injective h2
      refine hx' ?_
      rw [permPoint_injective _ h3, (place_piece hb hs0 hs1).2.1]
      exact hp
  · intro y hy
    obtain ⟨⟨t, x⟩, rfl⟩ := Quot.mk_surjective y
    have hx : (Quot.mk _ ⟨t, x⟩ : GluedSpace T'.side T'.perm T'.ideal) =
      gluedPoint T' t ⟨x.1, x.2.1, fun a _ => x.2.2 a (hI _ a)⟩ := rfl
    rw [hx] at hy ⊢
    obtain ⟨j, rfl⟩ | ⟨t, rfl⟩ := m.tet_cases t
    · set x' : IdealPiece := ⟨x.1, x.2.1, fun a _ => x.2.2 a (hI _ a)⟩
      have h2 : gluedPoint T' (m.pillow j) x' = pillowPoint m j (permPoint (m.label j)⁻¹ x') := by
        rw [pillowPoint, permPoint_permPoint, mul_inv_cancel, permPoint_one]
      rw [h2] at hy ⊢
      refine pillowPoint_mem_range m j (Ioo_subset_Icc_self (by_contra fun h => hy (.inr ?_)))
      exact mem_iUnion.2 ⟨j, _, h, rfl⟩
    · exact absurd (.inl (mem_iUnion.2 ⟨t, _, rfl⟩)) hy

include he hrev in
/-- Around the points above the columns the chart covers the space. -/
theorem range_mem_nhds_of_ge {p : thinBase × unitInterval} (hp : p.1 ∈ thinInner)
    (h0 : 2 * len p.1.1.1 p.1.1.2 ≤ thinHeight p) (h1 : p.2 < 1) :
    range (thinPoint m e) ∈ 𝓝 (thinPoint m e p) := by
  set N := sectors T'.perm_apex (m.pillow 0, m.label 0) with hN
  have hN1 : N ≠ 1 := sectors_half_ne_one m 0
  have hN0 : N ≠ 0 := sectors_ne_zero _ _
  have hN' : (1 : ℝ) < N := by exact_mod_cast show 1 < N by omega
  have hN'' : (N : ℝ) - 1 ≠ 0 := by linarith
  let X : ℝ × ℝ × ℝ → ℝ := fun q => q.2.1 - 2 * (max q.2.2 q.2.1 - q.2.1) / (N - 1)
  let A : Set (Tube N) := {q | q.1.2.1 < 1 / 12 ∧ |X q.1| < 4 / 99}
  have hX : Continuous X := by
    have h1 : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := continuous_fst.comp continuous_snd
    have h2 : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := continuous_snd.comp continuous_snd
    exact h1.sub ((continuous_const.mul ((h2.max h1).sub h1)).div_const _)
  have hA : IsOpen (tubePoint T'.perm_apex (m.pillow 0, m.label 0) '' A) := by
    refine isOpen_image_tubePoint _ _ (zpow_turn_half_ne m hrev 0) ?_ (fun q hq => hq.1) ?_
    · exact (isOpen_lt continuous_subtype_val.snd.fst continuous_const).inter
        (isOpen_lt (hX.comp continuous_subtype_val).abs continuous_const)
    · intro p q h2 h3 h4 h5
      have hr := q.2.2.1.1
      have e1 : X p.1 = q.1.2.1 := by
        simp only [X, h3, h4, max_eq_right hr]
        simp
      have e2 : X q.1 = -q.1.2.1 := by
        have h6 : q.1.2.1 ≤ N * q.1.2.1 := le_mul_of_one_le_left hr hN'.le
        simp only [X, ← hN, h5, max_eq_left h6]
        field_simp
        ring
      change _ ∧ _ ↔ _ ∧ _
      rw [e1, e2, abs_neg, h3]
  refine Filter.mem_of_superset ((e.isOpenMap _ hA).mem_nhds ?_) ?_
  · rw [thinPoint_of_ge m he h0]
    refine ⟨_, ⟨_, ⟨?_, ?_⟩, rfl⟩, rfl⟩
    · change |sideX p.1.1.2| + max 0 (thinHeight p - 2 * len p.1.1.1 p.1.1.2) < 1 / 12
      have h2 : thinHeight p < thinTop p.1.1.1 p.1.1.2 := mul_lt_of_lt_one_left
        (by linarith [len_pos_of_thin p.1.2, two_mul_len_lt_thinTop p.1.2]) h1
      unfold thinTop at h2
      rw [abs_sideX, max_eq_right (by linarith)]
      linarith
    · have key : ∀ q : HalfTube, X (halfPlace N q.1) = q.1.2.1 := by
        intro q
        have h2 : 0 ≤ (N - 1) * ((|q.1.2.1| + q.1.2.2 - q.1.2.1) / 2) :=
          mul_nonneg (by linarith) (by linarith [le_abs_self q.1.2.1, q.2.2.1])
        simp only [X, halfPlace]
        rw [max_eq_left (by linarith)]
        field_simp
        ring
      change |X (halfPlace N (thinTube p).1)| < 4 / 99
      rw [key]
      change |sideX p.1.1.2| < 4 / 99
      rw [abs_sideX]
      exact bot_lt_iff_of_half.2 hp
  · rintro _ ⟨_, ⟨q, ⟨hq1, hq2⟩, rfl⟩, rfl⟩
    rcases le_total q.1.2.2 q.1.2.1 with h2 | h2
    · have h3 : X q.1 = q.1.2.1 := by
        simp only [X, max_eq_right h2]
        simp
      rw [h3, abs_of_nonneg q.2.2.1.1] at hq2
      rw [tubePoint_eq _ _ q 0 (by simpa using q.2.2.2.1) (by simpa using h2)]
      set x := sectorPoint q 0 (by simpa using q.2.2.2.1) (by simpa using h2) with hx
      have h4 : height x.1 = q.1.2.1 := by
        simp [hx, sectorPoint, tubeCoord, height]
      have h5 : e (ComparisonTheorems.IdealTriangulation.edgePoint T'.perm_apex (m.pillow 0, m.label 0) 0
        x) = pillowPoint m 0 x := he _ _
      rw [h5]
      exact pillowPoint_mem_range m 0 (bot_le_iff_of_half.1
        ((place_mem x).2.2.1.trans (h4.trans_le hq2.le)))
    · have h3 : X q.1 = q.1.2.1 - 2 * (q.1.2.2 - q.1.2.1) / (N - 1) := by
        simp only [X, max_eq_left h2]
      have h4 : 0 ≤ (q.1.2.2 - q.1.2.1) / (N - 1) := div_nonneg (by linarith) (by linarith)
      have h5 : (q.1.2.2 - q.1.2.1) / (N - 1) ≤ q.1.2.1 := by
        rw [div_le_iff₀ (by linarith)]
        linarith [q.2.2.2.2]
      have h6 : |X q.1| ≤ q.1.2.1 := by
        rw [h3, mul_div_assoc, abs_le]
        constructor <;> linarith
      have hm : (q.1.1, X q.1, q.1.2.1 - |X q.1|) ∈ HalfTube :=
        ⟨q.2.1, sub_nonneg.2 h6, by simpa using q.2.2.1.2⟩
      have h7 : tubePoint T'.perm_apex (m.pillow 0, m.label 0) q =
          halfTubePoint T'.perm_apex (m.pillow 0, m.label 0) ⟨_, hm⟩ := by
        refine congrArg _ (Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_)))
        · simp [halfPlace]
        · simp only [halfPlace, add_sub_cancel, ← hN]
          rw [h3]
          field_simp
          ring
      rw [h7]
      exact halfTubePoint_mem_range m he hq2.le

/-- The inner points of the chart. -/
theorem isOpen_thinInner : IsOpen thinInner :=
  isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)

include he hI hrev in
/-- The inner points of the chart form an open set. -/
theorem isOpen_image_thinPoint : IsOpen (thinPoint m e '' (thinInner ×ˢ Ioo 0 1)) := by
  have := GluedSpace.t2Space_of_forall_ideal (side := T'.side) (perm := T'.perm) hI
  have : CompactSpace thinBase := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hc := (continuous_thinPoint m he).isClosedMap _
    (isOpen_thinInner.prod (isOpen_Ioo (a := (0 : unitInterval)) (b := 1))).isClosed_compl
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, ⟨hp, h0, h1⟩, rfl⟩
  have h2 : range (thinPoint m e) ∈ 𝓝 (thinPoint m e p) := by
    rcases lt_or_ge (thinHeight p) (2 * len p.1.1.1 p.1.1.2) with h | h
    · exact range_mem_nhds_of_lt m hI hp (mul_pos h0
        (by linarith [len_pos_of_thin p.1.2, two_mul_len_lt_thinTop p.1.2])) h
    · exact range_mem_nhds_of_ge m he hrev hp h h1
  filter_upwards [h2, hc.isOpen_compl.mem_nhds fun ⟨q, hq, h⟩ =>
    hq (eq_of_thinPoint_eq m he hI hrev h0 h ▸ ⟨hp, h0, h1⟩)]
  rintro _ ⟨q, rfl⟩ hq
  exact ⟨q, by_contra fun h => hq ⟨q, h, rfl⟩, rfl⟩

include hI hrev in
/-- **The chart of the pillow near the common edge.** -/
theorem exists_thinChart :
    ∃ φ : thinBase × unitInterval → GluedSpace T'.side T'.perm T'.ideal, Continuous φ ∧
      (∀ b (h : unitInterval), h * thinTop b.1.1 b.1.2 ≤ 2 * len b.1.1 b.1.2 →
        φ (b, h) = column m b.1.1 b.1.2 (h * thinTop b.1.1 b.1.2)) ∧
      (∀ b ∈ thinInner, ∀ h, 0 < h → h < 1 → ∀ q, φ q = φ (b, h) → q = (b, h)) ∧
      IsOpen (φ '' (thinInner ×ˢ Ioo 0 1)) ∧
      ∀ b ∈ thinInner, ∀ c ∈ thinInner, φ (b, 0) = φ (c, 0) → b = c := by
  obtain ⟨e, he⟩ := exists_idealHomeomorph hI
  exact ⟨thinPoint m e, continuous_thinPoint m he, fun b h hh => if_pos hh,
    fun b _ h h0 _ q => eq_of_thinPoint_eq m he hI hrev h0, isOpen_image_thinPoint m he hI hrev,
    fun b _ c _ => eq_of_thinPoint_zero_eq m he hrev⟩

end SpineCalculus.Pillow

end
