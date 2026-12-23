import Canon.Lemmas.FurtherProofs.BlobGluing.CollarCovers
import Canon.Lemmas.FurtherProofs.BlobGluing.StretchedUnion
import Canon.Lemmas.StatementNotions.OneBall.Ends

/-!
# Twisting the collar of a cylinder

The cylinder `Y × [0, 1]` with an external collar on its whole boundary has a homeomorphism over `Y`
that fixes the boundary and expands a part `Y × [a, b]` of the cylinder to the whole cylinder.  The
rest of the cylinder goes to the collars of the ends.  The homeomorphism is the product of `Y` and a
map of the square, whose coordinates are the height `c` in the collar and the height `s` in the
cylinder.  This map preserves the union of the sides `c = 0`, `s = 0` and `s = 1`, and fixes the
side `c = 1`.

## Main definitions

* `PLBlob.CollarTwist.depth`, `PLBlob.CollarTwist.level`: the coordinates of the map of the square.

## Main results

* `PLBlob.exists_homeo_twist`: the homeomorphism.
-/

open Set

noncomputable section

namespace PLBlob.CollarTwist

variable {a b : ℝ} {q : ℝ → ℝ} {c c' s s' : ℝ}

/-- Half of the distance to the interval `[a, b]`. -/
def gap (a b s : ℝ) : ℝ := max 0 (max ((a - s) / 2) ((s - b) / 2))

/-- The first coordinate of the map of the square. -/
def depth (a b c s : ℝ) : ℝ := min (c + gap a b s) ((1 + c) / 2)

/-- The second coordinate of the map of the square. -/
def level (q : ℝ → ℝ) (c s : ℝ) : ℝ := max (min s (q s + c)) (q s - c)

/-- The function `q` expands `[a, b]` to the unit interval and is constant outside of it. -/
structure IsCollapse (a b : ℝ) (q : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ a
  lt : a < b
  le_one : b ≤ 1
  eq_zero : ∀ s ≤ a, q s = 0
  eq_one : ∀ s, b ≤ s → q s = 1
  strictMonoOn : StrictMonoOn q (Icc a b)
  isPLOn : PLTopology.IsPLOn q univ

variable (h : IsCollapse a b q)

theorem gap_of_le (hab : a < b) (hs : s ≤ a) : gap a b s = (a - s) / 2 := by
  rw [gap, max_eq_left (a := (a - s) / 2) (by linarith), max_eq_right (by linarith)]

theorem gap_of_ge (hab : a < b) (hs : b ≤ s) : gap a b s = (s - b) / 2 := by
  rw [gap, max_eq_right (a := (a - s) / 2) (by linarith), max_eq_right (by linarith)]

theorem gap_of_mem (hs : a ≤ s) (hs' : s ≤ b) : gap a b s = 0 := by
  rw [gap, max_eq_left (max_le (by linarith) (by linarith))]

include h

theorem IsCollapse.nonneg_and_le_one (s : ℝ) : 0 ≤ q s ∧ q s ≤ 1 := by
  rcases le_total s a with hs | hs
  · rw [h.eq_zero s hs]; norm_num
  rcases le_total s b with hs' | hs'
  · have h1 := h.strictMonoOn.monotoneOn ⟨le_rfl, h.lt.le⟩ ⟨hs, hs'⟩ hs
    have h2 := h.strictMonoOn.monotoneOn ⟨hs, hs'⟩ ⟨h.lt.le, le_rfl⟩ hs'
    rw [h.eq_zero a le_rfl] at h1
    rw [h.eq_one b le_rfl] at h2
    exact ⟨h1, h2⟩
  · rw [h.eq_one s hs']; norm_num

/-- The second coordinate of a point is determined by the image. -/
theorem eq_of_eq_of_le (hc : 0 ≤ c ∧ c ≤ 1) (hc' : 0 ≤ c' ∧ c' ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1)
    (hs' : 0 ≤ s' ∧ s' ≤ 1) (h1 : depth a b c s = depth a b c' s')
    (h2 : level q c s = level q c' s') (hss : s ≤ s') : s = s' := by
  by_contra hne
  have hlt := lt_of_le_of_ne hss hne
  obtain ⟨hq0, hq1⟩ := h.nonneg_and_le_one s
  obtain ⟨hq0', hq1'⟩ := h.nonneg_and_le_one s'
  have := h.nonneg
  have := h.lt
  have := h.le_one
  unfold depth at h1
  unfold level at h2
  rcases le_total s' a with h3 | h3
  · rw [gap_of_le h.lt h3, gap_of_le h.lt (hss.trans h3)] at h1
    rw [h.eq_zero s (hss.trans h3), h.eq_zero s' h3] at h2
    simp only [min_def, max_def] at h1 h2
    split_ifs at h1 h2 <;> linarith
  rcases le_total b s with h4 | h4
  · rw [gap_of_ge h.lt h4, gap_of_ge h.lt (h4.trans hss)] at h1
    rw [h.eq_one s h4, h.eq_one s' (h4.trans hss)] at h2
    simp only [min_def, max_def] at h1 h2
    split_ifs at h1 h2 <;> linarith
  rcases lt_or_ge s a with h5 | h5 <;> rcases lt_or_ge b s' with h6 | h6
  · rw [h.eq_zero s h5.le, h.eq_one s' h6.le] at h2
    exact ((max_le (min_le_left _ _) (by linarith)).trans_lt hlt).not_ge
      ((le_max_of_le_left (le_min le_rfl (by linarith))).trans h2.ge)
  · rw [gap_of_le h.lt h5.le, gap_of_mem h3 h6, add_zero,
      min_eq_left (a := c') (by linarith)] at h1
    rw [h.eq_zero s h5.le, max_eq_left (le_min (by linarith) (by linarith))] at h2
    have h7 := (min_le_iff.1 ((le_max_left _ _).trans h2.ge)).resolve_left fun h7 =>
      (h7.trans (min_le_left _ _)).not_gt hlt
    obtain ⟨h7, h8⟩ := le_min_iff.1 h7
    exact h1.not_gt (lt_min (by linarith) (by linarith))
  · rw [gap_of_mem h5 h4, gap_of_ge h.lt h6.le, add_zero, min_eq_left (by linarith)] at h1
    rw [h.eq_one s' h6.le, min_eq_left (b := 1 + c') (by linarith)] at h2
    have h7 := (le_max_iff.1 ((le_max_left _ _).trans h2.ge)).resolve_left fun h7 =>
      (h7.trans (min_le_left _ _)).not_gt hlt
    rw [max_eq_right ((min_le_left _ _).trans (hss.trans h7))] at h2
    have h8 := (le_max_right _ _).trans h2.ge
    exact h1.not_lt (lt_min (by linarith) (by linarith))
  · rw [gap_of_mem h5 h4, gap_of_mem h3 h6] at h1
    have hq := h.strictMonoOn ⟨h5, h4⟩ ⟨h3, h6⟩ hlt
    obtain rfl : c = c' := by
      rwa [add_zero, add_zero, min_eq_left (by linarith), min_eq_left (by linarith)] at h1
    exact h2.not_lt (max_lt_max (min_lt_min hlt (by linarith)) (by linarith))

/-- The map of the square is injective. -/
theorem eq_and_eq (hc : 0 ≤ c ∧ c ≤ 1) (hc' : 0 ≤ c' ∧ c' ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1)
    (hs' : 0 ≤ s' ∧ s' ≤ 1) (h1 : depth a b c s = depth a b c' s')
    (h2 : level q c s = level q c' s') : c = c' ∧ s = s' := by
  obtain rfl : s = s' := (le_total s s').elim (eq_of_eq_of_le h hc hc' hs hs' h1 h2) fun hss =>
    (eq_of_eq_of_le h hc' hc hs' hs h1.symm h2.symm hss).symm
  refine ⟨?_, rfl⟩
  unfold depth at h1
  rcases lt_trichotomy c c' with h3 | h3 | h3
  · exact (h1.not_lt (min_lt_min (by linarith) (by linarith))).elim
  · exact h3
  · exact (h1.not_gt (min_lt_min (by linarith) (by linarith))).elim

/-- The map of the square is surjective. -/
theorem exists_eq (hc : 0 ≤ c ∧ c ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) :
    ∃ c' s', (0 ≤ c' ∧ c' ≤ 1) ∧ (0 ≤ s' ∧ s' ≤ 1) ∧ depth a b c' s' = c ∧ level q c' s' = s := by
  have := h.nonneg
  have := h.lt
  have := h.le_one
  unfold depth level
  by_cases h1 : s ≤ min c a
  · obtain ⟨h1, h2⟩ := le_min_iff.1 h1
    refine ⟨max s (max (c - (a - s) / 2) (2 * c - 1)), max s (a - 2 * (c - s)), ?_, ?_, ?_, ?_⟩
    · exact ⟨le_max_of_le_left hs.1, max_le hs.2 (max_le (by linarith) (by linarith))⟩
    · exact ⟨le_max_of_le_left hs.1, max_le hs.2 (by linarith)⟩
    · rw [gap_of_le h.lt (max_le h2 (by linarith))]
      simp only [min_def, max_def]
      split_ifs <;> linarith
    · rw [h.eq_zero _ (max_le h2 (by linarith))]
      simp only [min_def, max_def]
      split_ifs <;> linarith
  by_cases h2 : max (1 - c) b ≤ s
  · obtain ⟨h2, h3⟩ := max_le_iff.1 h2
    refine ⟨max (1 - s) (max (c - (s - b) / 2) (2 * c - 1)), min s (b + 2 * (c - (1 - s))),
      ?_, ?_, ?_, ?_⟩
    · exact ⟨le_max_of_le_left (by linarith),
        max_le (by linarith) (max_le (by linarith) (by linarith))⟩
    · exact ⟨le_min hs.1 (by linarith), min_le_of_left_le hs.2⟩
    · rw [gap_of_ge h.lt (le_min h3 (by linarith))]
      simp only [min_def, max_def]
      split_ifs <;> linarith
    · rw [h.eq_one _ (le_min h3 (by linarith))]
      simp only [min_def, max_def]
      split_ifs <;> linarith
  obtain ⟨t, ht, hts⟩ : s ∈ (fun t => max (min t (q t + c)) (q t - c)) '' Icc a b := by
    have hq := continuousOn_univ.1 h.isPLOn.1
    refine intermediate_value_Icc h.lt.le (by fun_prop) ⟨?_, ?_⟩
    · rw [h.eq_zero a le_rfl]
      refine (max_le ?_ ?_).trans (not_le.1 h1).le
      · rw [zero_add, min_comm]
      · exact le_min (by linarith) (by linarith)
    · rw [h.eq_one b le_rfl]
      refine (not_le.1 h2).le.trans ?_
      rw [min_eq_left (by linarith), max_comm]
  refine ⟨c, t, hc, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, hts⟩
  rw [gap_of_mem ht.1 ht.2, add_zero, min_eq_left (by linarith)]

/-- On the three sides the second coordinate changes by `q`. -/
theorem level_eq (hc : 0 ≤ c) (hcs : c = 0 ∨ s = 0 ∨ s = 1) : level q c s = q s := by
  rcases hcs with rfl | rfl | rfl
  · rw [level, add_zero, sub_zero, max_eq_right (min_le_right _ _)]
  · rw [level, h.eq_zero 0 h.nonneg, zero_add, min_eq_left hc, max_eq_left (by linarith)]
  · rw [level, h.eq_one 1 h.le_one, min_eq_left (by linarith), max_eq_left (by linarith)]

/-- The union of the three sides is preserved. -/
theorem corner_iff (hc : 0 ≤ c ∧ c ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) :
    (depth a b c s = 0 ∨ level q c s = 0 ∨ level q c s = 1) ↔ c = 0 ∨ s = 0 ∨ s = 1 := by
  obtain ⟨hq0, hq1⟩ := h.nonneg_and_le_one s
  constructor
  · intro h'
    by_contra! hne
    have hc0 := lt_of_le_of_ne hc.1 hne.1.symm
    have hs0 := lt_of_le_of_ne hs.1 hne.2.1.symm
    have hs1 := lt_of_le_of_ne hs.2 hne.2.2
    rcases h' with h' | h' | h'
    · have : 0 ≤ gap a b s := le_max_left _ _
      exact h'.not_gt (lt_min (by linarith) (by linarith))
    · exact h'.not_gt (lt_max_of_lt_left (lt_min hs0 (by linarith)))
    · exact h'.not_lt (max_lt (min_lt_of_left_lt hs1) (by linarith))
  · intro h'
    rw [level_eq h hc.1 h']
    rcases le_total s a with h1 | h1
    · exact .inr (.inl (h.eq_zero s h1))
    rcases le_total b s with h2 | h2
    · exact .inr (.inr (h.eq_one s h2))
    rcases h' with rfl | rfl | rfl
    · rw [depth, gap_of_mem h1 h2, add_zero, min_eq_left (by norm_num)]
      exact .inl rfl
    · exact .inr (.inl (h.eq_zero 0 h.nonneg))
    · exact .inr (.inr (h.eq_one 1 h.le_one))

omit h in
theorem depth_mem (hc : 0 ≤ c ∧ c ≤ 1) : 0 ≤ depth a b c s ∧ depth a b c s ≤ 1 := by
  have : 0 ≤ gap a b s := le_max_left _ _
  exact ⟨le_min (by linarith) (by linarith), min_le_of_right_le (by linarith)⟩

theorem level_mem (hc : 0 ≤ c ∧ c ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) :
    0 ≤ level q c s ∧ level q c s ≤ 1 := by
  obtain ⟨hq0, hq1⟩ := h.nonneg_and_le_one s
  exact ⟨le_max_of_le_left (le_min hs.1 (by linarith)), max_le (min_le_of_left_le hs.2)
    (by linarith)⟩

omit h

variable {k : ℕ} {Y : Manifold k}

/-- The cylinder on `Y` with a collar on the whole boundary, in coordinates. -/
theorem mem_collar_cylinder {x : Fin (Y.ambientDim + 1 + 1) → ℝ} :
    x ∈ ((BoundaryPart.whole (Y.cylinder .unit)).collar .unit 0 (.inl rfl)).carrier ↔
      (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) ∧ Fin.tail (Fin.tail x) ∈ Y.carrier ∧
        ((x 0 = 0 ∨ x 1 = 0 ∨ x 1 = 1) ∨ Fin.tail (Fin.tail x) ∈ Y.bdry.carrier) := by
  constructor
  · rintro (⟨h0, h⟩ | ⟨h0, β, hβ⟩)
    · exact ⟨⟨h0.ge, h0.le.trans zero_le_one⟩, h.1, h.2, .inl (.inl h0)⟩
    · have hx : Fin.tail x ∈ (Y.cylinder .unit).carrier := hβ ▸ Subtype.coe_prop _
      refine ⟨h0, hx.1, hx.2, ?_⟩
      rcases Y.mem_range_cylinder_incl.1 ⟨β, rfl⟩ with ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨p, hp⟩
      · exact .inl (.inr (.inl (congrFun (hβ.symm.trans (congrArg Subtype.val hy.symm))
          (0 : Fin (Y.ambientDim + 1)))))
      · exact .inl (.inr (.inr (congrFun (hβ.symm.trans (congrArg Subtype.val hy.symm))
          (0 : Fin (Y.ambientDim + 1)))))
      · right
        have := congrArg (fun z : Fin (Y.ambientDim + 1) → ℝ => Fin.tail z)
          (hβ.symm.trans (congrArg Subtype.val hp.symm))
        exact this ▸ p.2.2
  · rintro ⟨h0, h1, hy, h⟩
    by_cases h0' : x 0 = 0
    · exact .inl ⟨h0', h1, hy⟩
    refine .inr ⟨h0, ?_⟩
    obtain ⟨β, hβ⟩ : (⟨Fin.tail x, h1, hy⟩ : Y.cylinder .unit) ∈ range (Manifold.incl _) := by
      refine Y.mem_range_cylinder_incl.2 ?_
      rcases h with (h | h | h) | h
      · exact (h0' h).elim
      · exact .inl ⟨⟨_, hy⟩, Subtype.ext
          (cons_tail_eq (N := Y.ambientDim) (q := Fin.tail x) (m := 0) h)⟩
      · exact .inr (.inl ⟨⟨_, hy⟩, Subtype.ext
          (cons_tail_eq (N := Y.ambientDim) (q := Fin.tail x) (m := 1) h)⟩)
      · exact .inr (.inr ⟨⟨Fin.tail x, h1, h⟩, rfl⟩)
    exact ⟨β, congrArg Subtype.val hβ⟩

/-- The twist in coordinates. -/
def twist (a b : ℝ) (q : ℝ → ℝ) {N : ℕ} (x : Fin (N + 1 + 1) → ℝ) :
    Fin (N + 1 + 1) → ℝ :=
  Fin.cons (depth a b (x 0) (x 1)) (Fin.cons (level q (x 0) (x 1)) (Fin.tail (Fin.tail x)))

open PLTopology in
include h in
theorem isPLOn_twist {N : ℕ} : IsPLOn (twist a b q (N := N)) univ := by
  have h0 := isPLOn_apply (0 : Fin (N + 1 + 1)) univ
  have h1 := isPLOn_apply (1 : Fin (N + 1 + 1)) univ
  have hc (r : ℝ) := isPLOn_const (E := Fin (N + 1 + 1) → ℝ) r univ
  have hh {f : (Fin (N + 1 + 1) → ℝ) → ℝ} (hf : IsPLOn f univ) : IsPLOn (fun x => f x / 2) univ :=
    (isPLOn_of_isLinearMap (f := fun r : ℝ => r / 2) ⟨fun _ _ => add_div _ _ _, fun _ _ => by
      rw [smul_eq_mul, smul_eq_mul, mul_div_assoc]⟩ univ).comp hf (mapsTo_univ _ _)
  have hq : IsPLOn (fun x : Fin (N + 1 + 1) → ℝ => q (x 1)) univ :=
    h.isPLOn.comp h1 (mapsTo_univ _ _)
  have hg := (hc 0).max ((hh ((hc a).sub h1)).max (hh (h1.sub (hc b))))
  exact isPLOn_pi <| Fin.cases ((h0.add hg).min (hh ((hc 1).add h0))) <|
    Fin.cases ((h1.min (hq.add h0)).max (hq.sub h0)) fun i => isPLOn_apply i.succ.succ _

include h in
/-- **The twist of a collar.** -/
theorem exists_homeo_eq_twist : ∃ κ :
    ((BoundaryPart.whole (Y.cylinder .unit)).collar .unit 0 (.inl rfl)).Homeo
      ((BoundaryPart.whole (Y.cylinder .unit)).collar .unit 0 (.inl rfl)),
    ∀ w, (κ w).1 = twist a b q (N := Y.ambientDim) w.1 := by
  let κ (w : (BoundaryPart.whole (Y.cylinder .unit)).collar .unit 0 (.inl rfl)) :
      (BoundaryPart.whole (Y.cylinder .unit)).collar .unit 0 (.inl rfl) :=
    ⟨twist a b q (N := Y.ambientDim) w.1, by
      obtain ⟨h0, h1, hy, hw⟩ := mem_collar_cylinder.1 w.2
      exact mem_collar_cylinder.2 ⟨depth_mem h0, level_mem h h0 h1, hy,
        hw.imp_left (corner_iff h h0 h1).2⟩⟩
  refine (PLTopology.exists_homeo_of_bijective (w := κ) ?_ ⟨fun w w' hw => ?_, fun w => ?_⟩).imp
    fun κ hκ w => congrArg Subtype.val (congrFun hκ w)
  · refine (PLTopology.isPL_iff_isPLOn (f' := twist a b q (N := Y.ambientDim)) fun _ => rfl).2 ?_
    exact fun _ _ => ⟨univ, Filter.univ_mem, isPLOn_twist h⟩
  · obtain ⟨h0, h1, -⟩ := mem_collar_cylinder.1 w.2
    obtain ⟨h0', h1', -⟩ := mem_collar_cylinder.1 w'.2
    have hv : twist a b q (N := Y.ambientDim) w.1 = twist a b q w'.1 := congrArg Subtype.val hw
    have hv0 := congrFun hv 0
    have hv1 := congrFun hv 1
    have hv2 := congrArg (fun z : Fin (Y.ambientDim + 1 + 1) → ℝ => Fin.tail (Fin.tail z)) hv
    obtain ⟨h2, h3⟩ := eq_and_eq h h0 h0' h1 h1' hv0 hv1
    exact Subtype.ext (funext (Fin.cases h2 (Fin.cases h3 fun i => congrFun hv2 i)))
  · obtain ⟨h0, h1, hy, hw⟩ := mem_collar_cylinder.1 w.2
    obtain ⟨c, s, hc, hs, hc', hs'⟩ := exists_eq h h0 h1
    refine ⟨⟨Fin.cons c (Fin.cons s (Fin.tail (Fin.tail (n := Y.ambientDim + 1) w.1))),
      mem_collar_cylinder.2 ⟨hc, hs, hy, hw.imp_left ?_⟩⟩, Subtype.ext ?_⟩
    · rw [← hc', ← hs']
      exact (corner_iff h hc hs).1
    · exact funext (Fin.cases hc' (Fin.cases hs' fun i => rfl))

/-- The inverse of an embedding of the interval, constant outside the image. -/
theorem exists_isCollapse (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (f : OneBall.unit ⟶ .mk hab) :
    ∃ q, IsCollapse a b q ∧ ∀ t, q (f.1 t) = t := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ x : Icc a b, g x = f.1.symm x :=
    PLTopology.exists_extension f.1.symm
  have hgPL : PLTopology.IsPLOn g (Icc a b) :=
    PLTopology.isPLOn_of_isCompact isCompact_Icc ((PLTopology.isPL_iff_isPLOn hg).1 f.1.symm.isPL)
  have hm {s : ℝ} : max a (min b s) ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hid {s : ℝ} (hs : s ∈ Icc a b) : max a (min b s) = s := by
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have h0 : g a = 0 := by
    have := congrArg f.1.symm (OneBall.map_first f)
    rw [f.1.symm_apply_apply] at this
    exact (hg ⟨a, left_mem_Icc.2 hab.le⟩).trans (congrArg Subtype.val this.symm)
  have h1 : g b = 1 := by
    have := congrArg f.1.symm (OneBall.map_last f)
    rw [f.1.symm_apply_apply] at this
    exact (hg ⟨b, right_mem_Icc.2 hab.le⟩).trans (congrArg Subtype.val this.symm)
  refine ⟨fun s => g (max a (min b s)), ⟨ha, hab, hb, fun s hs => ?_, fun s hs => ?_,
    fun s hs t ht hst => ?_, ?_⟩, fun t => ?_⟩
  · rw [min_eq_right (hs.trans hab.le), max_eq_left hs, h0]
  · rw [min_eq_left hs, max_eq_right hab.le, h1]
  · simp only [hid hs, hid ht]
    rw [hg ⟨s, hs⟩, hg ⟨t, ht⟩]
    exact (OneBall.monotone_symm f).strictMono_of_injective (EquivLike.injective f.1.symm)
      (show (⟨s, hs⟩ : Icc a b) < ⟨t, ht⟩ from hst)
  · exact hgPL.comp ((PLTopology.isPLOn_const a univ).max ((PLTopology.isPLOn_const b univ).min
      (PLTopology.isPLOn_id univ))) fun _ _ => hm
  · simp only [hid (f.1 t).2]
    exact (hg (f.1 t)).trans (congrArg Subtype.val (f.1.symm_apply_apply t))

end PLBlob.CollarTwist

namespace PLBlob

open BoundaryPart CollarTwist

variable {k : ℕ} (Y : Manifold k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
  (f : OneBall.unit ⟶ .mk hab)

/-- **Twisting a collar.**  The cylinder `Y × [0, 1]` with a collar on the whole boundary has a
homeomorphism over `Y` that fixes the boundary and expands the part `Y × [a, b]` to `Y × [0, 1]`. -/
theorem exists_homeo_twist :
    ∃ κ : ((whole (Y.cylinder .unit)).collar .unit 0 (.inl rfl)).Homeo
        ((whole (Y.cylinder .unit)).collar .unit 0 (.inl rfl)),
      (∀ w, Y.cylinderProj .unit (collarProj (κ w)) = Y.cylinderProj .unit (collarProj w)) ∧
      (∀ p, κ ((whole _).base .unit (.inl rfl) (Y.cylinderIncl (J := .mk hab) (J' := .unit)
        (Icc_subset_Icc ha hb) (Y.cylinderHomeo f p))) = (whole _).base .unit (.inl rfl) p) ∧
      (∀ w y, collarProj w = Y.cylinderEnd .unit y → collarProj (κ w) = Y.cylinderEnd .unit y) ∧
      (∀ w y, collarProj w = Y.cylinderStart .unit y →
        collarProj (κ w) = Y.cylinderStart .unit y) ∧
      (∀ p, b ≤ (Y.cylinderHeight .unit p).1 → collarProj (κ ((whole _).base .unit (.inl rfl) p)) =
        Y.cylinderEnd .unit (Y.cylinderProj .unit p)) ∧
      (∀ p, (Y.cylinderHeight .unit p).1 ≤ a → collarProj (κ ((whole _).base .unit (.inl rfl) p)) =
        Y.cylinderStart .unit (Y.cylinderProj .unit p)) ∧
      ∀ β, κ ((whole _).collarCylinder .unit (.inl rfl) (Manifold.cylinderEnd _ .unit β)) =
        (whole _).collarCylinder .unit (.inl rfl) (Manifold.cylinderEnd _ .unit β) := by
  obtain ⟨q, h, hq⟩ := exists_isCollapse ha hab hb f
  obtain ⟨κ, hκ⟩ := exists_homeo_eq_twist h (Y := Y)
  have key (w) {s : ℝ} (hs : level q (w.1 (0 : Fin (Y.ambientDim + 1 + 1)))
      (w.1 (1 : Fin (Y.ambientDim + 1 + 1))) = s) : (collarProj (κ w)).1 =
        (Fin.cons s (Fin.tail (Fin.tail (n := Y.ambientDim + 1) w.1)) :
          Fin (Y.ambientDim + 1) → ℝ) :=
    (congrArg (fun x : Fin (Y.ambientDim + 1 + 1) → ℝ => Fin.tail x) (hκ w)).trans
      (congrArg (fun s : ℝ => (Fin.cons s _ : Fin (Y.ambientDim + 1) → ℝ)) hs)
  have hend (w) (y) {s : ℝ} (hs : s = 0 ∨ s = 1)
      (hw : (collarProj w).1 = (Fin.cons s y : Fin (Y.ambientDim + 1) → ℝ)) :
      (collarProj (κ w)).1 = (Fin.cons s y : Fin (Y.ambientDim + 1) → ℝ) := by
    obtain ⟨h0, -⟩ := mem_collar_cylinder.1 w.2
    have h1 : w.1 (1 : Fin (Y.ambientDim + 1 + 1)) = s :=
      congrFun hw (0 : Fin (Y.ambientDim + 1))
    have h2 : Fin.tail (Fin.tail (n := Y.ambientDim + 1) w.1) = y :=
      congrArg (fun x : Fin (Y.ambientDim + 1) → ℝ => Fin.tail x) hw
    rw [key w (s := s), h2]
    rw [level_eq h h0.1 (.inr (h1 ▸ hs)), h1]
    rcases hs with rfl | rfl
    exacts [h.eq_zero 0 ha, h.eq_one 1 hb]
  refine ⟨κ, fun w => Subtype.ext ?_, fun p => Subtype.ext ?_, fun w y hw => Subtype.ext ?_,
    fun w y hw => Subtype.ext ?_, fun p hp => Subtype.ext ?_, fun p hp => Subtype.ext ?_,
    fun β => Subtype.ext ?_⟩
  · exact congrArg (fun x : Fin (Y.ambientDim + 1) → ℝ => Fin.tail x) (key w rfl)
  · let t := f.1 (Y.cylinderHeight _ p)
    have ht : a ≤ t.1 ∧ t.1 ≤ b := t.2
    refine (hκ _).trans (funext (Fin.cases (?_ : depth a b 0 t = 0)
      (Fin.cases ((level_eq h le_rfl (.inl rfl)).trans (hq _)) fun i => rfl)))
    rw [depth, gap_of_mem ht.1 ht.2, add_zero, min_eq_left (by norm_num)]
  · exact hend w _ (.inr rfl) (congrArg Subtype.val hw)
  · exact hend w _ (.inl rfl) (congrArg Subtype.val hw)
  · exact key _ ((level_eq h le_rfl (.inl rfl)).trans (h.eq_one _ hp))
  · exact key _ ((level_eq h le_rfl (.inl rfl)).trans (h.eq_zero _ hp))
  · let s := Y.cylinderHeight _ (Manifold.incl _ β)
    have hs : 0 ≤ s.1 ∧ s.1 ≤ 1 := s.2
    obtain ⟨hq0, hq1⟩ := h.nonneg_and_le_one s
    have h0 : 0 ≤ gap a b s := le_max_left _ _
    refine (hκ _).trans (funext (Fin.cases (?_ : depth a b 1 s = 1)
      (Fin.cases (?_ : level q 1 s = s) fun i => rfl)))
    · rw [depth, min_eq_right (by linarith)]
      norm_num
    · rw [level, min_eq_left (by linarith), max_eq_left (by linarith)]

end PLBlob

end
