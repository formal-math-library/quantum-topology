/-
Pressing the pillow of a 0–2 move flat over the two faces, up to a thin part near their edge.
-/
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Crushing
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Pressing
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Towers

/-!
# Pressing the pillow flat over the two faces

The pillow that a 0–2 move inserts between two faces is pressed onto the outer sides of its second
tetrahedron, except for a thin part around the segments half-way between the two faces.  Only points
of the pillow and of the old tetrahedra at the outer sides of its first tetrahedron move, and no
edge does, so it does not matter how the other sides are glued.

## Main results

* `SpineCalculus.Pillow.exists_pressing_half`: the motion over one of the two faces.
* `SpineCalculus.Pillow.exists_face_pressing`: the motion over both.
-/

noncomputable section

open Set Topology TuraevViro TuraevViro.GluedTetrahedra
open scoped unitInterval

namespace SpineCalculus.Pillow

/-- The part of a column that is left lies between nothing and all of it. -/
theorem thin_mem (w : ℝ) : 0 ≤ thin w ∧ thin w ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg (w - 1 / 2)])⟩

/-- The part of a column that is left depends continuously on its place. -/
theorem continuous_thin : Continuous thin := by
  unfold thin
  fun_prop

/-- The height to which a tower is pressed at the height `h`, when the part `θ` of the column of the
pillow is left. -/
def press (θ h : ℝ) : ℝ :=
  min h (2 * θ / 3) + max 0 (h - 2 / 3) * (3 - 2 * θ)

/-- In the pillow everything above the part that is left goes to its upper end. -/
theorem press_of_le {θ h : ℝ} (hh : 3 * h ≤ 2) : press θ h = min h (2 * θ / 3) := by
  rw [press, max_eq_left (by linarith), zero_mul, add_zero]

/-- The segment above the pillow is stretched. -/
theorem press_of_ge {θ h : ℝ} (h1 : θ ≤ 1) (hh : 2 ≤ 3 * h) :
    press θ h = 2 * θ / 3 + (h - 2 / 3) * (3 - 2 * θ) := by
  rw [press, max_eq_right (by linarith), min_eq_right (by linarith)]

/-- Pressing keeps the order of the heights. -/
theorem monotone_press {θ : ℝ} (h1 : θ ≤ 1) : Monotone (press θ) := fun h k hhk =>
  add_le_add (min_le_min_right _ hhk)
    (mul_le_mul_of_nonneg_right (max_le_max_left _ (by linarith)) (by linarith))

/-- Heights that are pressed to one height are equal or lie in the pillow. -/
theorem eq_or_le_of_press_eq {θ h k : ℝ} (h1 : θ ≤ 1) (hhk : press θ h = press θ k) :
    h = k ∨ 3 * h ≤ 2 ∧ 3 * k ≤ 2 := by
  have key : ∀ {h k : ℝ}, 2 < 3 * h → press θ h = press θ k → h = k := fun {h k} hh e => by
    rw [press_of_ge h1 hh.le] at e
    rcases le_total (3 * k) 2 with hk | hk
    · rw [press_of_le hk] at e
      nlinarith [min_le_right k (2 * θ / 3)]
    · rw [press_of_ge h1 hk] at e
      nlinarith
  by_cases hh : 2 < 3 * h
  · exact .inl (key hh hhk)
  by_cases hk : 2 < 3 * k
  · exact .inl (key hk hhk.symm).symm
  · exact .inr ⟨not_lt.1 hh, not_lt.1 hk⟩

variable {i : Fin 2}

/-- The height of a tower to which a place in it is pressed. -/
def pressHeight (p : half i × I) : I :=
  ⟨press (thin p.1.1.2) p.2, by
    obtain ⟨h0, h1⟩ := thin_mem p.1.1.2
    have hm := monotone_press h1
    have e0 : press (thin p.1.1.2) 0 = 0 := by
      rw [press_of_le (by norm_num), min_eq_left (by linarith)]
    have e1 : press (thin p.1.1.2) 1 = 1 := by
      rw [press_of_ge h1 (by norm_num)]
      ring
    exact ⟨e0 ▸ hm p.2.2.1, (hm p.2.2.2).trans e1.le⟩⟩

/-- Pressing is continuous. -/
theorem continuous_pressHeight : Continuous (pressHeight (i := i)) := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun p : half i × I => thin p.1.1.2 := continuous_thin.comp (by fun_prop)
  unfold press
  fun_prop

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} {m : ZeroTwoMove T T'}

/-- The points glued to the lower end of a tower. -/
theorem eq_or_eq_of_eq_tower_zero (hI : ∀ t a, T'.ideal t a) {b : half i} (hb : b ∈ openHalf i)
    {t : T'.Tet} {x : IdealPiece} (e : gluedPoint T' t x = tower m i (b, 0)) :
    (t = m.pillow 1 ∧ x = permPoint (m.label 1) (piece b.1.1 b.1.2 (bot b.1.2))) ∨
      (t = (m.keep (m.cutSide 1 i).1).1 ∧
        x = permPoint (m.cutMap 1 i) (piece b.1.1 b.1.2 (bot b.1.2))) := by
  have h0 : tower m i (b, 0) = pillowPoint m 1 (piece b.1.1 b.1.2 (bot b.1.2)) := by
    rw [tower_of_le (by simp)]
    simp
  have key : ∀ o, (piece b.1.1 b.1.2 (bot b.1.2)).1 o = 0 → o = cavityApex i := fun o ho => by
    obtain ⟨-, h⟩ | ⟨h, -⟩ := piece_eq_zero hb le_rfl zero_le_one (o := o) (by simpa using ho)
    exacts [absurd h zero_ne_one, h]
  refine of_gluedPoint_eq hI (P := fun t x => (t = m.pillow 1 ∧
    x = permPoint (m.label 1) (piece b.1.1 b.1.2 (bot b.1.2))) ∨
      (t = (m.keep (m.cutSide 1 i).1).1 ∧
        x = permPoint (m.cutMap 1 i) (piece b.1.1 b.1.2 (bot b.1.2)))) ?_ (h0.symm.trans e.symm)
    (.inl ⟨rfl, rfl⟩)
  rintro t x a ha (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · obtain ⟨o, rfl⟩ := (m.label 1).surjective a
    rw [permPoint_apply_apply] at ha
    obtain rfl := key o ha
    obtain ⟨h1, h2⟩ := m.glue_pillow_outer 1 i
    rw [h1, h2, permPoint_permPoint, inv_mul_cancel_right]
    exact .inr ⟨rfl, rfl⟩
  · obtain ⟨o, rfl⟩ := (m.cutMap 1 i).surjective a
    rw [permPoint_apply_apply] at ha
    obtain rfl := key o ha
    obtain ⟨h1, h2⟩ := m.glue_cutSide 1 i
    rw [m.cutMap_apex, h1, h2, permPoint_permPoint, inv_mul_cancel_right]
    exact .inl ⟨rfl, rfl⟩

/-- A point of a column of the pillow. -/
theorem exists_column_eq {z w h : ℝ} (hb : (z, w) ∈ base) (hh : h ∈ Icc 0 (2 * len z w)) :
    ∃ j s, bot w ≤ s ∧ s ≤ top z ∧ column m z w h = pillowPoint m j (piece z w s) := by
  have hl : bot w + len z w = top z := by unfold len; ring
  rcases le_total h (len z w) with h1 | h1
  · exact ⟨1, bot w + h, by linarith [hh.1], by linarith, by rw [column, if_pos h1]⟩
  · exact ⟨0, top z - (h - len z w), by linarith [hh.2], by linarith, column_of_ge m hb h1⟩

/-- A point of a column of the pillow lies in no tower over another place. -/
theorem eq_of_column_eq_tower (hI : ∀ t a, T'.ideal t a) {b : half i} (hb : b ∈ openHalf i) {k : I}
    (hk : k < 1) {z w h : ℝ} (hzw : (z, w) ∈ base) (hh : h ∈ Icc 0 (2 * len z w))
    (e : column m z w h = tower m i (b, k)) : b.1 = (z, w) ∧ 3 * (k : ℝ) ≤ 2 := by
  obtain ⟨j, s, h0, h1, e'⟩ := exists_column_eq (m := m) hzw hh
  rw [e'] at e
  obtain ⟨p1, p2, -⟩ := place_piece hzw h0 h1
  have hkeep : ∀ t, m.pillow j ≠ (m.keep t).1 := fun t h => (m.keep t).2 ⟨j, h⟩
  have key : ∀ {s'}, bot b.1.2 ≤ s' → s' ≤ top b.1.1 → piece z w s = piece b.1.1 b.1.2 s' →
      b.1 = (z, w) := fun {s'} h2 h3 h4 => by
    obtain ⟨q1, q2, -⟩ := place_piece b.2.1 h2 h3
    rw [← h4] at q1 q2
    exact Prod.ext (q1.symm.trans p1) (q2.symm.trans p2)
  have hl : bot b.1.2 ≤ top b.1.1 := sub_nonneg.1 b.2.1.2.2
  have hk1 : (k : ℝ) < 1 := hk
  obtain hk0 | hk0 := (unitInterval.nonneg' (t := k)).eq_or_lt
  · subst hk0
    refine ⟨?_, by simp⟩
    obtain ⟨h2, h3⟩ | ⟨h2, -⟩ := eq_or_eq_of_eq_tower_zero hI hb e
    · rw [m.pillow_injective h2] at h3
      exact key le_rfl hl (permPoint_injective _ h3)
    · exact absurd h2 (hkeep _)
  · have hk0' : (0 : ℝ) < k := hk0
    have e1 : ∀ c, top b.1.1 - c * len b.1.1 b.1.2 = bot b.1.2 + (1 - c) * len b.1.1 b.1.2 :=
      fun c => by unfold len; ring
    obtain ⟨h2, h3, h4⟩ | ⟨h2, ⟨h3, h3'⟩, h4⟩ | ⟨h2, -⟩ := isTowerPoint_of_eq hI hb hk0 hk e
    · rw [m.pillow_injective h2] at h4
      obtain ⟨q1, q2⟩ := (mem_segment b.2.1 (by linarith : 0 ≤ 3 * (k : ℝ)) h3).1
      exact ⟨key q1 q2 (permPoint_injective _ h4), by linarith⟩
    · rw [m.pillow_injective h2, e1] at h4
      obtain ⟨q1, q2⟩ := (mem_segment b.2.1 (by linarith : 0 ≤ 1 - (3 * (k : ℝ) - 1))
        (by linarith)).1
      exact ⟨key q1 q2 (permPoint_injective _ h4), h3'⟩
    · exact absurd h2 (hkeep _)

/-- A tower over a place that is a single point. -/
theorem tower_eq_of_len_eq_zero {b : half i} (hb : len b.1.1 b.1.2 = 0) (h k : I) :
    tower m i (b, h) = tower m i (b, k) := by
  have ht : top b.1.1 = bot b.1.2 := sub_eq_zero.1 hb
  have key : ∀ h : I, tower m i (b, h) = pillowPoint m 0 (piece b.1.1 b.1.2 (bot b.1.2)) := by
    intro h
    rcases le_total (3 * (h : ℝ)) 1 with h1 | h1
    · rw [tower_of_le h1, hb, mul_zero, add_zero]
      refine (pillowPoint_inner m ?_).symm
      rw [piece_val b.2.1.1 b.2.1.2.1 le_rfl ht.ge]
      exact (colPoint_upper (bot_nonneg _) ht.ge).2 ht.symm
    rcases le_total (3 * (h : ℝ)) 2 with h2 | h2
    · rw [tower_of_mem h1 h2, hb, mul_zero, sub_zero, ht]
    · rw [tower_of_ge h2, hb, mul_zero, add_zero]
      refine (pillowPoint_first m i ?_).symm
      rw [piece_val b.2.1.1 b.2.1.2.1 le_rfl ht.ge]
      exact (colPoint_cavityApex i le_rfl (ht.ge.trans (top_le_one _))).2 ⟨rfl, b.2.2⟩
  rw [key, key]

/-- A point of a column of the pillow is a point of the tower over its place. -/
theorem exists_column_eq_tower {z w h : ℝ} (hb : (z, w) ∈ base) (hw : 0 ≤ tilt i w)
    (hl : 0 < len z w) (hh : h ∈ Icc 0 (2 * len z w)) : ∃ k : I, 3 * (k : ℝ) * len z w = h ∧
      3 * (k : ℝ) ≤ 2 ∧ column m z w h = tower m i (⟨(z, w), hb, hw⟩, k) := by
  have e : 3 * (h / (3 * len z w)) * len z w = h := by field_simp
  have h0 : 0 ≤ h / (3 * len z w) := div_nonneg hh.1 (by linarith)
  have h1 : 3 * (h / (3 * len z w)) ≤ 2 := le_of_mul_le_mul_right (e.trans_le hh.2) hl
  refine ⟨⟨h / (3 * len z w), h0, by linarith⟩, e, h1, ?_⟩
  rw [tower, if_pos h1]
  exact congrArg (column m z w) e.symm

/-- A place in the lower part of a tower is a point of the column there. -/
theorem tower_eq_column {b : half i} {k : I} (hk : 3 * (k : ℝ) ≤ 2) :
    3 * (k : ℝ) * len b.1.1 b.1.2 ∈ Icc 0 (2 * len b.1.1 b.1.2) ∧
      tower m i (b, k) = column m b.1.1 b.1.2 (3 * k * len b.1.1 b.1.2) := by
  have hl : 0 ≤ len b.1.1 b.1.2 := b.2.1.2.2
  have h0 := k.2.1
  exact ⟨⟨by positivity, mul_le_mul_of_nonneg_right hk hl⟩, by rw [tower, if_pos hk]⟩

/-- **Pressing the pillow flat over one face**, except for the thin part near the edge `01`. -/
theorem exists_pressing_half (m : ZeroTwoMove T T') (hI : ∀ t a, T'.ideal t a) (i : Fin 2) :
    ∃ F : C(I × GluedSpace T'.side T'.perm T'.ideal, GluedSpace T'.side T'.perm T'.ideal),
      IsPressing F ∧
      (∀ z w h, (z, w) ∈ base → h ∈ Icc 0 (2 * len z w) → 0 ≤ tilt i w →
        F (1, column m z w h) = column m z w (min h (2 * len z w * thin w))) ∧
      (∀ z w h, (z, w) ∈ base → h ∈ Icc 0 (2 * len z w) → tilt i w ≤ 0 →
        F (1, column m z w h) = column m z w h) ∧
      (∀ p q, F (1, p) = F (1, q) → p = q ∨ ∃ z w h h', (z, w) ∈ base ∧ 0 < tilt i w ∧
        h ∈ Icc 0 (2 * len z w) ∧ h' ∈ Icc 0 (2 * len z w) ∧ p = column m z w h ∧
          q = column m z w h') ∧
      ∀ p z w h, (z, w) ∈ base → h ∈ Icc 0 (2 * len z w) →
        F (1, p) = F (1, column m z w h) → ∃ h' ∈ Icc 0 (2 * len z w), p = column m z w h' := by
  have := t2Space T'
  have := T'.homeo.symm.t2Space
  have : CompactSpace (GluedSpace T'.side T'.perm T'.ideal) :=
    ComparisonTheorems.IdealTriangulation.compactSpace_gluedSpace
  have hinj : ∀ b ∈ openHalf i, ∀ h, 0 < h → h < 1 → ∀ q, tower m i q = tower m i (b, h) →
      q = (b, h) := fun b hb h h0 h1 q e => tower_injective hI hb h0 h1 e
  have hm0 : ∀ b : half i, pressHeight (b, 0) = 0 := fun b => Subtype.ext <| by
    show press (thin b.1.2) 0 = 0
    rw [press_of_le (by norm_num), min_eq_left (by linarith [thin_mem b.1.2])]
  have hm1 : ∀ b : half i, pressHeight (b, 1) = 1 := fun b => Subtype.ext <| by
    show press (thin b.1.2) 1 = 1
    rw [press_of_ge (thin_mem b.1.2).2 (by norm_num)]
    ring
  have hflat : ∀ b : half i, tilt i b.1.2 = 0 → ∀ h, pressHeight (b, h) = h := fun b hb h => by
    have hw : b.1.2 = 1 / 2 := by
      unfold tilt at hb
      split_ifs at hb <;> linarith
    refine Subtype.ext ?_
    show press (thin b.1.2) h = h
    rw [show thin b.1.2 = 1 by simp [thin, hw]]
    rcases le_total (3 * (h : ℝ)) 2 with h1 | h1
    · rw [press_of_le h1, min_eq_left (by linarith)]
    · rw [press_of_ge le_rfl h1]
      ring
  obtain ⟨F, hF, hFt, hFout⟩ := exists_pressing_of_columns (continuous_tower (m := m) (i := i))
    (U := openHalf i) hinj (isOpen_image_tower hI) continuous_pressHeight
    (fun b h k hhk => monotone_press (thin_mem _).2 hhk) hm0 hm1 fun b hb => by
      by_cases h : 0 < tilt i b.1.2
      · exact .inr fun h' k => tower_eq_of_len_eq_zero
          (le_antisymm (not_lt.1 fun h'' => hb ⟨h, h''⟩) b.2.1.2.2) h' k
      · exact .inl (hflat b (le_antisymm (not_lt.1 h) b.2.2))
  have hlow : ∀ b ∈ openHalf i, ∀ c ∈ openHalf i,
      tower m i (b, 0) = tower m i (c, 0) → b = c := fun b hb c hc e => by
    obtain ⟨h1, h2⟩ := tower_eq_column (m := m) (b := b) (k := 0) (by simp)
    exact (Subtype.ext (eq_of_column_eq_tower hI hc (by simp) b.2.1 h1 (h2.symm.trans e)).1).symm
  have hlt : ∀ b ∈ openHalf i, ∀ h < 1, pressHeight (b, h) < 1 := fun b _ h hh => by
    refine lt_of_le_of_ne unitInterval.le_one' fun e => hh.ne ?_
    obtain h1 | ⟨-, h1⟩ := eq_or_le_of_press_eq (thin_mem b.1.2).2
      (congrArg Subtype.val (e.trans (hm1 b).symm))
    · exact Subtype.ext h1
    · norm_num at h1
  have hfib : ∀ {p q}, F (1, p) = F (1, q) → p = q ∨ ∃ b ∈ openHalf i, ∃ h k,
      tower m i (b, h) = p ∧ tower m i (b, k) = q ∧ 3 * (h : ℝ) ≤ 2 ∧ 3 * (k : ℝ) ≤ 2 :=
    fun {p q} e => by
      obtain h | ⟨b, hb, h, k, rfl, rfl, hhk⟩ := eq_or_exists_column_of_eq hinj hlow hm0 hlt hFt
        (hFout 1) e
      · exact .inl h
      obtain h1 | ⟨h1, h2⟩ := eq_or_le_of_press_eq (thin_mem b.1.2).2 (congrArg Subtype.val hhk)
      · exact .inl (congrArg (fun h => tower m i (b, h)) (Subtype.ext h1))
      · exact .inr ⟨b, hb, h, k, rfl, rfl, h1, h2⟩
  refine ⟨F, hF, fun z w h hb hh hw => ?_, fun z w h hb hh hw => ?_, fun p q e => ?_,
    fun p z w h hb hh e => ?_⟩
  · obtain hl | hl := hb.2.2.eq_or_lt
    · change 0 = len z w at hl
      obtain rfl : h = 0 := le_antisymm (by simpa [← hl] using hh.2) hh.1
      obtain ⟨-, h2⟩ := tower_eq_column (m := m) (b := ⟨(z, w), hb, hw⟩) (k := 0) (by simp)
      rw [← hl, mul_zero, zero_mul, min_self, show (0 : ℝ) = 3 * (0 : I) * len z w by simp, ← h2,
        hFt, hm0]
    · obtain ⟨k, h1, h2, h3⟩ := exists_column_eq_tower (m := m) hb hw hl hh
      have h4 : (pressHeight ((⟨(z, w), hb, hw⟩ : half i), k) : ℝ) = min (k : ℝ) (2 * thin w / 3) :=
        press_of_le h2
      have h5 := min_le_left (k : ℝ) (2 * thin w / 3)
      rw [h3, hFt, (tower_eq_column (by rw [h4]; linarith)).2, h4]
      show column m z w (3 * min (k : ℝ) (2 * thin w / 3) * len z w) = _
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3), min_mul_of_nonneg _ _ hl.le, h1]
      congr 2
      ring
  · refine hFout 1 _ ?_
    rintro ⟨⟨b, k⟩, ⟨hb', -, hk⟩, e⟩
    obtain ⟨h1, -⟩ := eq_of_column_eq_tower hI hb' hk hb hh e.symm
    have h2 := hb'.1
    rw [h1] at h2
    exact absurd h2 (not_lt.2 hw)
  · obtain h | ⟨b, hb, h, k, rfl, rfl, h1, h2⟩ := hfib e
    · exact .inl h
    · obtain ⟨h3, h4⟩ := tower_eq_column (m := m) (b := b) h1
      obtain ⟨h5, h6⟩ := tower_eq_column (m := m) (b := b) h2
      exact .inr ⟨_, _, _, _, b.2.1, hb.1, h3, h5, h4, h6⟩
  · obtain rfl | ⟨b, hb', k, k', rfl, h2, h3, h4⟩ := hfib e
    · exact ⟨h, hh, rfl⟩
    · obtain ⟨h5, h6⟩ := tower_eq_column (m := m) (b := b) h3
      obtain ⟨h7, -⟩ := eq_of_column_eq_tower hI hb' (by
        show (k' : ℝ) < 1
        linarith) hb hh h2.symm
      rw [h6]
      rw [h7] at h5 ⊢
      exact ⟨_, h5, rfl⟩

/-- **Pressing the pillow flat over both faces**, except for the thin part near the edge `01`: the
points brought together lie on one column of the pillow, and no other point is carried to the part
that is left. -/
theorem exists_face_pressing (m : ZeroTwoMove T T') (hI : ∀ t a, T'.ideal t a) :
    ∃ F : C(I × GluedSpace T'.side T'.perm T'.ideal, GluedSpace T'.side T'.perm T'.ideal),
      IsPressing F ∧
      (∀ z w h, (z, w) ∈ base → h ∈ Icc 0 (2 * len z w) →
        F (1, column m z w h) = column m z w (min h (2 * len z w * thin w))) ∧
      (∀ p q, F (1, p) = F (1, q) → p = q ∨ ∃ z w h h', (z, w) ∈ base ∧
        h ∈ Icc 0 (2 * len z w) ∧ h' ∈ Icc 0 (2 * len z w) ∧ p = column m z w h ∧
          q = column m z w h') ∧
      ∀ p z w h, (z, w) ∈ base → h ∈ Icc 0 (2 * len z w * thin w) →
        F (1, p) = column m z w h → ∃ h' ∈ Icc 0 (2 * len z w), p = column m z w h' := by
  obtain ⟨F, hF, hF1, hF2, hF3, hF4⟩ := exists_pressing_half m hI 0
  obtain ⟨G, hG, hG1, hG2, hG3, hG4⟩ := exists_pressing_half m hI 1
  have hw : ∀ w : ℝ, (0 ≤ tilt 0 w ∧ tilt 1 w ≤ 0) ∨ (tilt 0 w ≤ 0 ∧ 0 ≤ tilt 1 w) := fun w => by
    simp only [tilt, if_pos, one_ne_zero, if_false]
    rcases le_total w (1 / 2) with h | h
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨by linarith, by linarith⟩
  have hthin : ∀ {z w h}, (z, w) ∈ base → h ∈ Icc 0 (2 * len z w * thin w) →
      h ∈ Icc 0 (2 * len z w) := fun {z w h} hb hh =>
    ⟨hh.1, hh.2.trans (mul_le_of_le_one_right (mul_nonneg zero_le_two hb.2.2) (thin_mem w).2)⟩
  have hmin : ∀ {z w h}, (z, w) ∈ base → h ∈ Icc 0 (2 * len z w) →
      min h (2 * len z w * thin w) ∈ Icc 0 (2 * len z w) := fun {z w h} hb hh =>
    ⟨le_min hh.1 (mul_nonneg (mul_nonneg zero_le_two hb.2.2) (thin_mem w).1),
      (min_le_left _ _).trans hh.2⟩
  refine ⟨⟨fun p => G (p.1, F p), by fun_prop⟩, hG.comp hF, fun z w h hb hh => ?_,
    fun p q e => ?_, fun p z w h hb hh e => ?_⟩
  · show G (1, F (1, _)) = _
    obtain ⟨h0, h1⟩ | ⟨h0, h1⟩ := hw w
    · rw [hF1 z w h hb hh h0, hG2 z w _ hb (hmin hb hh) h1]
    · rw [hF2 z w h hb hh h0, hG1 z w _ hb hh h1]
  · change G (1, F (1, p)) = G (1, F (1, q)) at e
    obtain h | ⟨z, w, h, h', hb, h1, hh, hh', hp, hq⟩ := hG3 _ _ e
    · obtain h | ⟨z, w, h, h', hb, -, h2⟩ := hF3 _ _ h
      exacts [.inl h, .inr ⟨z, w, h, h', hb, h2⟩]
    · have h0 : tilt 0 w ≤ 0 := (hw w).elim (fun h => absurd h1 (not_lt.2 h.2)) And.left
      obtain ⟨k, hk, hpk⟩ := hF4 p z w h hb hh (by rw [hp, hF2 z w h hb hh h0])
      obtain ⟨k', hk', hqk⟩ := hF4 q z w h' hb hh' (by rw [hq, hF2 z w h' hb hh' h0])
      exact .inr ⟨z, w, k, k', hb, hk, hk', hpk, hqk⟩
  · change G (1, F (1, p)) = column m z w h at e
    have hh' := hthin hb hh
    obtain ⟨h0, h1⟩ | ⟨h0, h1⟩ := hw w
    · obtain ⟨k, hk, hpk⟩ := hG4 (F (1, p)) z w h hb hh' (by rw [e, hG2 z w h hb hh' h1])
      rw [hpk, hG2 z w k hb hk h1] at e
      refine hF4 p z w h hb hh' ?_
      rw [hpk, e, hF1 z w h hb hh' h0, min_eq_left hh.2]
    · obtain ⟨k, hk, hpk⟩ := hG4 (F (1, p)) z w h hb hh' (by
        rw [e, hG1 z w h hb hh' h1, min_eq_left hh.2])
      exact hF4 p z w k hb hk (by rw [hpk, hF2 z w k hb hk h0])

end SpineCalculus.Pillow

end
