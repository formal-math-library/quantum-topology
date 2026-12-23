/-
The window of an innermost returning arc.
-/
import Canon.Lemmas.Skein.Punctured.ReturnArc
import Canon.Lemmas.Skein.Punctured.Transverse
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The window of an innermost returning arc

Round an innermost returning arc of a lifted simple closed curve, to the right of the wall
`x = m`, there is a window of parameters, shorter than a period, over which the curve stays in a
strip of width less than one and in one row of unit squares and lies to the left of the wall
off the arc, and there is a thin box along the wall segment between the end points of the arc
which the rest of the curve and all its lattice translates avoid
(`Skein.Punctured.IsRightReturn.exists_window`).
-/

open Set Filter Topology
open scoped Pointwise

noncomputable section

namespace Skein.Punctured

variable {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}

/-- **The free box of an innermost returning arc.**  Let the arc of the lifted simple closed
curve `c` between `a` and `b` have its end points on the wall `x = m`, with no point of the curve
or of its lattice translates on the wall strictly between them.  For a window `[sA, sB]` round
`[a, b]`, shorter than a period, the points of the curve at the parameters of `[sB, sA + 1]` and
their lattice translates stay out of a box round the wall segment between the end points. -/
theorem exists_forall_ne_add_of_forall_notMem_openSegment (hc : IsPLoop c w) {a b : ℝ} {m : ℤ}
    (ha : (c a).1 = m) (hb : (c b).1 = m)
    (hin : ∀ s, ∀ v ∈ lattice, c s + v ∉ openSegment ℝ (c a) (c b)) {sA sB : ℝ} (hsA : sA < a)
    (hab : a < b) (hsB : b < sB) :
    ∃ ρ > 0, ∀ z : ℝ × ℝ, |z.1 - m| < ρ → min (c a).2 (c b).2 - ρ < z.2 →
      z.2 < max (c a).2 (c b).2 + ρ → ∀ s ∈ Icc sB (sA + 1), ∀ v ∈ lattice, z ≠ c s + v := by
  set p := (c a).2 with hp
  set q := (c b).2 with hq
  -- the complement of the translates of the rest of the curve is open
  have hclosed : IsClosed (c '' Icc sB (sA + 1) + (lattice : Set (ℝ × ℝ))) :=
    StraightMove.isClosed_lattice.add_left_of_isCompact (isCompact_Icc.image hc.1.continuous)
  -- the wall segment lies in it
  have hsub : ({(m : ℝ)} : Set ℝ) ×ˢ Icc (min p q) (max p q) ⊆
      (c '' Icc sB (sA + 1) + (lattice : Set (ℝ × ℝ)))ᶜ := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ hmem
    obtain ⟨_, ⟨s, hs, rfl⟩, v, hv, hsum'⟩ := hmem
    rw [mem_singleton_iff] at hx
    subst hx
    have hsum : c s + v = ((m : ℝ), y) := hsum'
    simp only at hy
    have hcase : (y = p ∨ y = q) ∨ ((min p q < y ∧ y < max p q) ∧ p ≠ q) := by
      by_cases h1 : y = p
      · exact Or.inl (Or.inl h1)
      by_cases h2 : y = q
      · exact Or.inl (Or.inr h2)
      refine Or.inr ⟨⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩, ?_⟩
      · intro h
        rcases min_choice p q with h3 | h3
        · exact h1 (by rw [← h, h3])
        · exact h2 (by rw [← h, h3])
      · intro h
        rcases max_choice p q with h3 | h3
        · exact h1 (by rw [h, h3])
        · exact h2 (by rw [h, h3])
      · intro h
        rw [h, min_self, max_self] at hy
        exact h2 (le_antisymm hy.2 hy.1)
    rcases hcase with (h | h) | ⟨⟨h1, h2⟩, hpq⟩
    · -- the point is the first end of the arc
      have hca : c a = c s + v := by
        rw [hsum]
        exact Prod.ext ha h.symm
      obtain ⟨k, hk⟩ := hc.2.2.2.2 a s (by
        rw [hca, add_sub_cancel_left]
        exact hv)
      rcases le_or_gt k 0 with hk0 | hk0
      · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
        linarith [hs.1]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        linarith [hs.2]
    · -- the point is the second end of the arc
      have hcb : c b = c s + v := by
        rw [hsum]
        exact Prod.ext hb h.symm
      obtain ⟨k, hk⟩ := hc.2.2.2.2 b s (by
        rw [hcb, add_sub_cancel_left]
        exact hv)
      rcases le_or_gt k 0 with hk0 | hk0
      · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
        linarith [hs.1]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        linarith [hs.2]
    · -- the point lies strictly between the ends
      refine hin s v hv ?_
      rw [hsum]
      have hqp : q - p ≠ 0 := sub_ne_zero.2 (Ne.symm hpq)
      refine ⟨(q - y) / (q - p), (y - p) / (q - p), ?_, ?_, ?_, ?_⟩
      · rcases lt_or_gt_of_ne hpq with h3 | h3
        · rw [min_eq_left h3.le] at h1
          rw [max_eq_right h3.le] at h2
          exact div_pos (by linarith) (by linarith)
        · rw [min_eq_right h3.le] at h1
          rw [max_eq_left h3.le] at h2
          exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · rcases lt_or_gt_of_ne hpq with h3 | h3
        · rw [min_eq_left h3.le] at h1
          rw [max_eq_right h3.le] at h2
          exact div_pos (by linarith) (by linarith)
        · rw [min_eq_right h3.le] at h1
          rw [max_eq_left h3.le] at h2
          exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · field_simp
        ring
      · refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ha, hb]
          field_simp
          ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← hp, ← hq]
          field_simp
          ring
  obtain ⟨ρ, hρ, hthick⟩ := (isCompact_singleton.prod isCompact_Icc).exists_thickening_subset_open
    hclosed.isOpen_compl hsub
  refine ⟨ρ, hρ, fun z hz1 hz2 hz3 s hs v hv hzs => ?_⟩
  refine hthick (Metric.mem_thickening_iff.2
    ⟨((m : ℝ), max (min p q) (min z.2 (max p q))), ⟨rfl, ?_, ?_⟩, ?_⟩)
    ⟨c s, ⟨s, hs, rfl⟩, v, hv, hzs.symm⟩
  · exact le_max_left _ _
  · exact max_le (min_le_max) (min_le_right _ _)
  · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    refine ⟨hz1, ?_⟩
    rw [abs_lt]
    have hmm : min p q ≤ max p q := min_le_max
    rcases le_total z.2 (max p q) with h1 | h1
    · rw [min_eq_left h1]
      rcases le_total (min p q) z.2 with h2 | h2
      · rw [max_eq_right h2]
        constructor <;> linarith
      · rw [max_eq_left h2]
        constructor <;> linarith
    · rw [min_eq_right h1, max_eq_right hmm]
      constructor <;> linarith

/-- **The window of an innermost returning arc.**  Let the arc of the lifted simple closed curve
`c` between `a` and `b` be a returning arc to the right of the wall `x = m`, with no point of the
curve or of its lattice translates on the wall strictly between its end points.  Then there are
a window `[sA, sB]` of parameters round `[a, b]`, shorter than a period, an integer `n`, and real
numbers `M < m + 1` and `0 < η < ρ` such that

* over the window the curve stays in `(M - 1, M] × (n, n + 1)` and meets the half plane `m ≤ x`
  only along the arc;
* the end points of the arc are different;
* the points at the ends of the window lie to the left of the line `x = m - η`;
* the points of the two collars `[sA, a]` and `[b, sB]` in the half plane `m - η ≤ x` have
  heights within `ρ` of the heights of the end points of the arc;
* the points of the curve at the parameters of `[sB, sA + 1]`, the rest of the period, and their
  lattice translates stay out of the box of the points within `ρ` of the wall segment between
  the end points of the arc. -/
theorem IsRightReturn.exists_window (hc : IsPLoop c w) (ht : IsTransverse c) {a b : ℝ} {m : ℤ}
    (hr : IsRightReturn c a b m)
    (hin : ∀ s, ∀ v ∈ lattice, c s + v ∉ openSegment ℝ (c a) (c b)) :
    ∃ (n : ℤ) (M sA sB η ρ : ℝ), sA < a ∧ b < sB ∧ sB < sA + 1 ∧ 0 < η ∧ η < ρ ∧ M < m + 1 ∧
      (∀ s ∈ Icc sA sB, M - 1 < (c s).1 ∧ (c s).1 ≤ M ∧ (n : ℝ) < (c s).2 ∧ (c s).2 < n + 1) ∧
      (∀ s ∈ Icc sA sB, (m : ℝ) ≤ (c s).1 → s ∈ Icc a b) ∧
      (c a).2 ≠ (c b).2 ∧ (c sA).1 < m - η ∧ (c sB).1 < m - η ∧
      (∀ s ∈ Icc sA a, m - η ≤ (c s).1 → |(c s).2 - (c a).2| < ρ) ∧
      (∀ s ∈ Icc b sB, m - η ≤ (c s).1 → |(c s).2 - (c b).2| < ρ) ∧
      ∀ z : ℝ × ℝ, |z.1 - m| < ρ → min (c a).2 (c b).2 - ρ < z.2 →
        z.2 < max (c a).2 (c b).2 + ρ → ∀ s ∈ Icc sB (sA + 1), ∀ v ∈ lattice, z ≠ c s + v := by
  obtain ⟨n, hcell, hba, hpq, ε, hε, hL, hR⟩ := hr.exists_cell hc ht
  have hab : a < b := hr.1
  have hcont : Continuous c := hc.1.continuous
  have hx : Continuous fun s => (c s).1 := continuous_fst.comp hcont
  have hy : Continuous fun s => (c s).2 := continuous_snd.comp hcont
  -- the largest abscissa on the arc
  obtain ⟨sM, hsM, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hx.continuousOn
  have hMm : (c sM).1 < m + 1 := (hcell sM hsM).1
  have hmM : (m : ℝ) ≤ (c sM).1 := hr.le hsM
  have hmaxM : ∀ s ∈ Icc a b, (c s).1 ≤ (c sM).1 := fun s hs => hmax hs
  -- near the ends of the arc the curve stays in the strip and in the row of squares
  have hopen : IsOpen {s : ℝ | (c sM).1 - 1 < (c s).1 ∧ (n : ℝ) < (c s).2 ∧ (c s).2 < n + 1} :=
    (isOpen_lt continuous_const hx).inter
      ((isOpen_lt continuous_const hy).inter (isOpen_lt hy continuous_const))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.1 hopen a
    ⟨by rw [hr.2.1]; linarith, (hcell a (left_mem_Icc.2 hab.le)).2⟩
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.1 hopen b
    ⟨by rw [hr.2.2.1]; linarith, (hcell b (right_mem_Icc.2 hab.le)).2⟩
  obtain ⟨δ, hδ, hδ1, hδ2, hδε, hδab⟩ : ∃ δ > 0, δ < δ₁ ∧ δ < δ₂ ∧ δ < ε ∧ 2 * δ < a + 1 - b := by
    have h0 : 0 < min (min δ₁ δ₂) (min ε ((a + 1 - b) / 2)) :=
      lt_min (lt_min hδ₁ hδ₂) (lt_min hε (by linarith))
    refine ⟨min (min δ₁ δ₂) (min ε ((a + 1 - b) / 2)) / 2, half_pos h0, ?_, ?_, ?_, ?_⟩
    · linarith [min_le_left (min δ₁ δ₂) (min ε ((a + 1 - b) / 2)), min_le_left δ₁ δ₂]
    · linarith [min_le_left (min δ₁ δ₂) (min ε ((a + 1 - b) / 2)), min_le_right δ₁ δ₂]
    · linarith [min_le_right (min δ₁ δ₂) (min ε ((a + 1 - b) / 2)),
        min_le_left ε ((a + 1 - b) / 2)]
    · linarith [min_le_right (min δ₁ δ₂) (min ε ((a + 1 - b) / 2)),
        min_le_right ε ((a + 1 - b) / 2)]
  have hcolL : ∀ s ∈ Ico (a - δ) a, (c s).1 < m ∧ (c sM).1 - 1 < (c s).1 ∧ (n : ℝ) < (c s).2 ∧
      (c s).2 < n + 1 := by
    intro s hs
    have h1 : s ∈ Metric.ball a δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    exact ⟨hL s ⟨by linarith [hs.1], hs.2⟩, hball₁ h1⟩
  have hcolR : ∀ s ∈ Ioc b (b + δ), (c s).1 < m ∧ (c sM).1 - 1 < (c s).1 ∧ (n : ℝ) < (c s).2 ∧
      (c s).2 < n + 1 := by
    intro s hs
    have h1 : s ∈ Metric.ball b δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    exact ⟨hR s ⟨hs.1, by linarith [hs.2]⟩, hball₂ h1⟩
  -- the free box
  obtain ⟨ρ, hρ, hfree⟩ := exists_forall_ne_add_of_forall_notMem_openSegment hc hr.2.1 hr.2.2.1
    hin (sA := a - δ) (sB := b + δ) (by linarith) hab (by linarith)
  -- the collars: far from the ends of the arc they keep away from the wall
  have hgL : Continuous fun s => max (m - (c s).1) (ρ - |(c s).2 - (c a).2|) :=
    (continuous_const.sub hx).max (continuous_const.sub (hy.sub continuous_const).abs)
  have hgR : Continuous fun s => max (m - (c s).1) (ρ - |(c s).2 - (c b).2|) :=
    (continuous_const.sub hx).max (continuous_const.sub (hy.sub continuous_const).abs)
  obtain ⟨s₁, hs₁, hmin₁⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (show a - δ ≤ a by linarith)) hgL.continuousOn
  obtain ⟨s₂, hs₂, hmin₂⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (show b ≤ b + δ by linarith)) hgR.continuousOn
  have hη₁ : 0 < max (m - (c s₁).1) (ρ - |(c s₁).2 - (c a).2|) := by
    rcases hs₁.2.eq_or_lt with h | h
    · rw [h, sub_self, abs_zero, sub_zero]
      exact lt_max_of_lt_right hρ
    · exact lt_max_of_lt_left (by linarith [(hcolL s₁ ⟨hs₁.1, h⟩).1])
  have hη₂ : 0 < max (m - (c s₂).1) (ρ - |(c s₂).2 - (c b).2|) := by
    rcases hs₂.1.eq_or_lt with h | h
    · rw [← h, sub_self, abs_zero, sub_zero]
      exact lt_max_of_lt_right hρ
    · exact lt_max_of_lt_left (by linarith [(hcolR s₂ ⟨h, hs₂.2⟩).1])
  have hη₃ : 0 < m - (c (a - δ)).1 := by
    linarith [(hcolL (a - δ) ⟨le_refl _, by linarith⟩).1]
  have hη₄ : 0 < m - (c (b + δ)).1 := by
    linarith [(hcolR (b + δ) ⟨by linarith, le_refl _⟩).1]
  set η₁ := max (m - (c s₁).1) (ρ - |(c s₁).2 - (c a).2|) with hη₁def
  set η₂ := max (m - (c s₂).1) (ρ - |(c s₂).2 - (c b).2|) with hη₂def
  obtain ⟨η, hη, hηρ, hη1, hη2, hη3, hη4⟩ : ∃ η > 0, η < ρ ∧ η < η₁ ∧ η < η₂ ∧
      η < m - (c (a - δ)).1 ∧ η < m - (c (b + δ)).1 := by
    have h0 : 0 < min (min η₁ η₂) (min (min (m - (c (a - δ)).1) (m - (c (b + δ)).1)) ρ) :=
      lt_min (lt_min hη₁ hη₂) (lt_min (lt_min hη₃ hη₄) hρ)
    refine ⟨min (min η₁ η₂) (min (min (m - (c (a - δ)).1) (m - (c (b + δ)).1)) ρ) / 2,
      half_pos h0, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [min_le_right (min η₁ η₂) (min (min (m - (c (a - δ)).1) (m - (c (b + δ)).1)) ρ),
        min_le_right (min (m - (c (a - δ)).1) (m - (c (b + δ)).1)) ρ]
    · linarith [min_le_left (min η₁ η₂) (min (min (m - (c (a - δ)).1) (m - (c (b + δ)).1)) ρ),
        min_le_left η₁ η₂]
    · linarith [min_le_left (min η₁ η₂) (min (min (m - (c (a - δ)).1) (m - (c (b + δ)).1)) ρ),
        min_le_right η₁ η₂]
    · linarith [min_le_right (min η₁ η₂) (min (min (m - (c (a - δ)).1) (m - (c (b + δ)).1)) ρ),
        min_le_left (min (m - (c (a - δ)).1) (m - (c (b + δ)).1)) ρ,
        min_le_left (m - (c (a - δ)).1) (m - (c (b + δ)).1)]
    · linarith [min_le_right (min η₁ η₂) (min (min (m - (c (a - δ)).1) (m - (c (b + δ)).1)) ρ),
        min_le_left (min (m - (c (a - δ)).1) (m - (c (b + δ)).1)) ρ,
        min_le_right (m - (c (a - δ)).1) (m - (c (b + δ)).1)]
  refine ⟨n, (c sM).1, a - δ, b + δ, η, ρ, by linarith, by linarith, by linarith, hη, hηρ, hMm,
    fun s hs => ?_, fun s hs hm => ⟨?_, ?_⟩, hpq, by linarith, by linarith, fun s hs hm => ?_,
    fun s hs hm => ?_, hfree⟩
  · rcases lt_or_ge s a with h1 | h1
    · obtain ⟨h2, h3, h4, h5⟩ := hcolL s ⟨hs.1, h1⟩
      exact ⟨h3, by linarith, h4, h5⟩
    · rcases le_or_gt s b with h2 | h2
      · exact ⟨by linarith [hr.le ⟨h1, h2⟩], hmaxM s ⟨h1, h2⟩, (hcell s ⟨h1, h2⟩).2⟩
      · obtain ⟨h3, h4, h5, h6⟩ := hcolR s ⟨h2, hs.2⟩
        exact ⟨h4, by linarith, h5, h6⟩
  · by_contra hcon
    exact absurd (hcolL s ⟨hs.1, not_le.1 hcon⟩).1 (not_lt.2 hm)
  · by_contra hcon
    exact absurd (hcolR s ⟨not_le.1 hcon, hs.2⟩).1 (not_lt.2 hm)
  · have h1 : η₁ ≤ max (m - (c s).1) (ρ - |(c s).2 - (c a).2|) := hmin₁ hs
    rcases le_max_iff.1 h1 with h2 | h2
    · linarith
    · linarith
  · have h1 : η₂ ≤ max (m - (c s).1) (ρ - |(c s).2 - (c b).2|) := hmin₂ hs
    rcases le_max_iff.1 h1 with h2 | h2
    · linarith
    · linarith

end Skein.Punctured
