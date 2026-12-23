/-
Periodic functions with the slopes one and minus one as contours of trees.
-/
import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.LocalExtr

/-!
# Contour functions on the line

A periodic function which is not negative, has a zero and has near each point the slopes `1` or
`-1` identifies two points of the line when it has one value at them and no smaller one between
them.  Every point has a successor, whose left neighbourhood is identified with its right one;
away from finitely many values a point has at most one partner; a class is one orbit of the
successor up to the period.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.TreeLine`, `Surface.TreeLine.LineRel`, `Surface.TreeLine.succ`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Surface

/-- A periodic function, not negative and with a zero, which is linear with the slope `1` or `-1`
on both sides of each point and has finitely many values at the points where the slope
changes. -/
structure TreeLine where
  /-- The function. -/
  f : ℝ → ℝ
  /-- The period. -/
  period : ℝ
  period_pos : 0 < period
  periodic : Function.Periodic f period
  nonneg : ∀ x, 0 ≤ f x
  exists_zero : ∃ x, f x = 0
  slope_right : ∀ x, ∃ ε > 0, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ t ∈ Icc 0 ε, f (x + t) = f x + s * t
  slope_left : ∀ x, ∃ ε > 0, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ t ∈ Icc 0 ε, f (x - t) = f x + s * t
  /-- The values at which the slope may change. -/
  crit : Set ℝ
  finite_crit : crit.Finite
  straight : ∀ x, f x ∉ crit → ∃ ε > 0, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ t ∈ Icc (-ε) ε, f (x + t) = f x + s * t

namespace TreeLine

variable (T : TreeLine)

/-- The mirrored function. -/
def reflect : TreeLine where
  f x := T.f (-x)
  period := T.period
  period_pos := T.period_pos
  periodic x := by
    change T.f (-(x + T.period)) = T.f (-x)
    rw [← T.periodic (-(x + T.period))]
    congr 1
    ring
  nonneg x := T.nonneg _
  exists_zero := let ⟨x, hx⟩ := T.exists_zero; ⟨-x, by simpa using hx⟩
  slope_right x := by
    obtain ⟨ε, hε, s, hs, h⟩ := T.slope_left (-x)
    exact ⟨ε, hε, s, hs, fun t ht => by rw [neg_add, ← sub_eq_add_neg]; exact h t ht⟩
  slope_left x := by
    obtain ⟨ε, hε, s, hs, h⟩ := T.slope_right (-x)
    exact ⟨ε, hε, s, hs, fun t ht => by
      simp only [neg_sub]
      rw [show t - x = -x + t by ring]
      exact h t ht⟩
  crit := T.crit
  finite_crit := T.finite_crit
  straight x hx := by
    obtain ⟨ε, hε, s, hs, h⟩ := T.straight (-x) hx
    refine ⟨ε, hε, -s, by rcases hs with rfl | rfl <;> simp, fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := ht
    rw [neg_add, h (-t) ⟨by linarith, by linarith⟩]
    ring

theorem continuous_f : Continuous T.f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨ε, hε, s, hs, h⟩ := T.slope_right x
  obtain ⟨ε', hε', s', hs', h'⟩ := T.slope_left x
  rw [Metric.continuousAt_iff]
  intro δ hδ
  refine ⟨min δ (min ε ε'), by positivity, fun {y} hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  simp only [lt_min_iff] at hy
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonneg (sub_nonneg.2 hxy)] at hy
    have := h (y - x) ⟨sub_nonneg.2 hxy, hy.2.1.le⟩
    rw [add_sub_cancel] at this
    rcases hs with rfl | rfl <;> rw [this] <;>
      simp [abs_of_nonneg (sub_nonneg.2 hxy), abs_of_nonpos (sub_nonpos.2 hxy), hy.1]
  · rw [abs_of_nonpos (sub_nonpos.2 hxy)] at hy
    have := h' (x - y) ⟨sub_nonneg.2 hxy, by linarith [hy.2.2]⟩
    rw [sub_sub_cancel] at this
    rcases hs' with rfl | rfl <;> rw [this] <;>
      simp [abs_of_nonneg (sub_nonneg.2 hxy), abs_of_nonpos (sub_nonpos.2 hxy)] <;> linarith [hy.1]

theorem f_add_zsmul (x : ℝ) (k : ℤ) : T.f (x + k * T.period) = T.f x :=
  (T.periodic.int_mul k) x

/-- The two points are one point of the tree. -/
def LineRel (a b : ℝ) : Prop :=
  T.f a = T.f b ∧ ∀ u ∈ uIcc a b, T.f a ≤ T.f u

theorem lineRel_refl (a : ℝ) : T.LineRel a a :=
  ⟨rfl, fun u hu => by rw [uIcc_self, mem_singleton_iff] at hu; rw [hu]⟩

theorem LineRel.symm {a b : ℝ} (h : T.LineRel a b) : T.LineRel b a :=
  ⟨h.1.symm, fun u hu => h.1 ▸ h.2 u (by rwa [uIcc_comm])⟩

theorem LineRel.trans {a b c : ℝ} (h : T.LineRel a b) (h' : T.LineRel b c) : T.LineRel a c := by
  refine ⟨h.1.trans h'.1, fun u hu => ?_⟩
  rcases uIcc_subset_uIcc_union_uIcc hu with hu' | hu'
  · exact h.2 u hu'
  · exact h.1.le.trans (h'.2 u hu')

theorem lineRel_reflect_iff {a b : ℝ} : T.reflect.LineRel a b ↔ T.LineRel (-a) (-b) := by
  refine and_congr Iff.rfl ⟨fun h u hu => ?_, fun h u hu => ?_⟩
  · have := h (-u) (by
      rw [← neg_neg a, ← neg_neg b, ← Set.image_neg_uIcc]
      exact ⟨u, hu, rfl⟩)
    simpa [reflect] using this
  · have := h (-u) (by
      rw [← Set.image_neg_uIcc]
      exact ⟨u, hu, rfl⟩)
    simpa [reflect] using this

theorem lineRel_add_zsmul {a b : ℝ} (k : ℤ) :
    T.LineRel (a + k * T.period) (b + k * T.period) ↔ T.LineRel a b := by
  have key : ∀ (j : ℤ) {a b : ℝ}, T.LineRel a b →
      T.LineRel (a + j * T.period) (b + j * T.period) := by
    intro j a b h
    refine ⟨by simp [f_add_zsmul, h.1], fun u hu => ?_⟩
    rw [f_add_zsmul, ← T.f_add_zsmul u (-j)]
    refine h.2 _ ?_
    rw [← Set.image_add_const_uIcc] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    simpa using hv
  refine ⟨fun h => ?_, key k⟩
  simpa using key (-k) h

/-- The left neighbourhood of `b` is identified with the right one of `a`. -/
def IsSucc (a b : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), T.LineRel (a + t) (b - t)

theorem exists_isSucc (a : ℝ) : ∃ b, T.IsSucc a b ∧ T.LineRel a b ∧
    (a < b → ∀ u ∈ Ioo a b, T.f a < T.f u) ∧
    (b ≤ a → ∀ t : ℝ, 0 ≤ t → ∃ u ∈ Icc (b - t) b, T.f u ≤ T.f a) := by
  obtain ⟨ε, hε, s, hs, hr⟩ := T.slope_right a
  have hcont := T.continuous_f
  rcases hs with rfl | rfl
  · set A := {u | a + ε ≤ u ∧ T.f u ≤ T.f a}
    have hne : A.Nonempty := by
      obtain ⟨k, hk⟩ := exists_nat_ge (ε / T.period)
      rw [div_le_iff₀ T.period_pos] at hk
      exact ⟨a + ((k : ℤ) : ℝ) * T.period, by push_cast; linarith, (T.f_add_zsmul a k).le⟩
    have hbdd : BddBelow A := ⟨a + ε, fun u hu => hu.1⟩
    have hmem : sInf A ∈ A :=
      (isClosed_Ici.inter (isClosed_le hcont continuous_const)).csInf_mem hne hbdd
    set b := sInf A
    have hab : a + ε ≤ b := hmem.1
    have hgt : ∀ u ∈ Ioo a b, T.f a < T.f u := by
      intro u hu
      rcases le_or_gt u (a + ε) with h1 | h1
      · have h2 := hr (u - a) ⟨by linarith [hu.1], by linarith⟩
        rw [add_sub_cancel] at h2
        linarith [hu.1]
      · exact not_le.1 fun h2 => (csInf_le hbdd ⟨h1.le, h2⟩).not_gt hu.2
    have hfb : T.f b = T.f a := by
      refine le_antisymm hmem.2 ?_
      have h1 : Tendsto T.f (𝓝[<] b) (𝓝 (T.f b)) :=
        hcont.continuousWithinAt.tendsto
      refine ge_of_tendsto h1 ?_
      filter_upwards [Ioo_mem_nhdsLT (show a < b by linarith)] with u hu using (hgt u hu).le
    obtain ⟨ε', hε', s', hs', hl⟩ := T.slope_left b
    have hs1 : s' = 1 := by
      rcases hs' with rfl | rfl
      · rfl
      · exfalso
        set t := min (ε' / 2) ((b - a) / 2)
        have ht : 0 < t := lt_min (by linarith) (by linarith)
        have h1 := hl t ⟨ht.le, (min_le_left _ _).trans (by linarith)⟩
        have h2 := hgt (b - t) ⟨by linarith [min_le_right (ε' / 2) ((b - a) / 2)], by linarith⟩
        linarith
    subst hs1
    refine ⟨b, ?_, ⟨hfb.symm, fun u hu => ?_⟩, fun _ => hgt, fun h => by linarith⟩
    · set m := min ε ε'
      obtain ⟨u₀, hu₀, hmin⟩ : ∃ u₀ ∈ Icc (a + ε) (max (a + ε) (b - ε')),
          ∀ u ∈ Icc (a + ε) (max (a + ε) (b - ε')), T.f u₀ ≤ T.f u :=
        isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (le_max_left _ _)) hcont.continuousOn
      have hu₀' : T.f a < T.f u₀ := by
        rcases le_or_gt (b - ε') (a + ε) with h1 | h1
        · rw [max_eq_left h1, Icc_self, mem_singleton_iff] at hu₀
          rw [hu₀, hr ε ⟨hε.le, le_rfl⟩]
          linarith
        · rw [max_eq_right h1.le] at hu₀
          exact hgt u₀ ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩
      filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min (half_pos hε) hε') (sub_pos.2 hu₀'))]
        with t ht
      simp only [mem_Ioo, lt_min_iff] at ht
      have e1 := hr t ⟨ht.1.le, by linarith [ht.2.1.1]⟩
      have e2 := hl t ⟨ht.1.le, ht.2.1.2.le⟩
      refine ⟨by rw [e1, e2, hfb], fun u hu => ?_⟩
      rw [e1]
      rw [uIcc_of_le (by linarith [ht.2.1.1])] at hu
      rcases le_or_gt u (a + ε) with c1 | c1
      · have h1 := hr (u - a) ⟨by linarith [hu.1], by linarith⟩
        rw [add_sub_cancel] at h1
        linarith [hu.1]
      rcases le_or_gt (b - ε') u with c2 | c2
      · have h5 := hl (b - u) ⟨by linarith [hu.2], by linarith⟩
        rw [sub_sub_cancel, hfb] at h5
        linarith [hu.2]
      · linarith [hmin u ⟨c1.le, c2.le.trans (le_max_right _ _)⟩, ht.2.2]
    · rw [uIcc_of_le (by linarith)] at hu
      rcases hu.1.eq_or_lt with rfl | h1
      · exact le_rfl
      rcases hu.2.eq_or_lt with rfl | h2
      · exact hfb.symm.le
      exact (hgt u ⟨h1, h2⟩).le
  · have hpos : 0 < T.f a := by
      have := T.nonneg (a + ε)
      rw [hr ε ⟨hε.le, le_rfl⟩] at this
      linarith
    set B := {u | u ≤ a ∧ T.f u < T.f a}
    have hne : B.Nonempty := by
      obtain ⟨z, hz⟩ := T.exists_zero
      obtain ⟨k, hk⟩ := exists_nat_ge ((z - a) / T.period)
      rw [div_le_iff₀ T.period_pos] at hk
      refine ⟨z + ((-(k : ℤ) : ℤ) : ℝ) * T.period, by push_cast; linarith, ?_⟩
      rw [T.f_add_zsmul, hz]
      exact hpos
    have hbdd : BddAbove B := ⟨a, fun u hu => hu.1⟩
    set b := sSup B
    have hba : b ≤ a := csSup_le hne fun u hu => hu.1
    have hge : ∀ u ∈ Ioc b a, T.f a ≤ T.f u := fun u hu =>
      not_lt.1 fun h => (le_csSup hbdd ⟨hu.2, h⟩).not_gt hu.1
    have hle : T.f b ≤ T.f a := by
      have : b ∈ closure B := csSup_mem_closure hne hbdd
      exact closure_minimal (fun u hu => hu.2.le) (isClosed_le hcont continuous_const) this
    have hfb : T.f b = T.f a := by
      refine le_antisymm hle ?_
      rcases hba.eq_or_lt with e | h
      · rw [e]
      · refine ge_of_tendsto (hcont.continuousWithinAt.tendsto : Tendsto T.f (𝓝[>] b) _) ?_
        filter_upwards [Ioc_mem_nhdsGT h] with u hu using hge u hu
    obtain ⟨ε', hε', s', hs', hl⟩ := T.slope_left b
    obtain ⟨t₀, ht₀, htB⟩ : ∃ t₀ ∈ Ioc 0 ε', T.f (b - t₀) < T.f a := by
      obtain ⟨u, hu, hu'⟩ := exists_lt_of_lt_csSup hne (show b - ε' < b by linarith)
      have hub := le_csSup hbdd hu
      rcases hub.eq_or_lt with e | h
      · exact absurd hu.2 (by rw [e, hfb]; exact lt_irrefl _)
      · exact ⟨b - u, ⟨by linarith, by linarith⟩, by rw [sub_sub_cancel]; exact hu.2⟩
    have hs1 : s' = -1 := by
      rcases hs' with rfl | rfl
      · have := hl t₀ ⟨ht₀.1.le, ht₀.2⟩
        linarith [ht₀.1]
      · rfl
    subst hs1
    refine ⟨b, ?_, ⟨hfb.symm, fun u hu => ?_⟩, fun h => by linarith, fun _ t ht => ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT (lt_min hε hε')] with t ht
      simp only [mem_Ioo, lt_min_iff] at ht
      have e1 := hr t ⟨ht.1.le, ht.2.1.le⟩
      have e2 := hl t ⟨ht.1.le, ht.2.2.le⟩
      refine ⟨by rw [e1, e2, hfb], fun u hu => ?_⟩
      rw [e1]
      rw [uIcc_of_ge (by linarith)] at hu
      rcases le_or_gt u b with h1 | h1
      · have := hl (b - u) ⟨by linarith, by linarith [hu.1]⟩
        rw [sub_sub_cancel] at this
        linarith [hu.1]
      rcases le_or_gt u a with h2 | h2
      · linarith [hge u ⟨h1, h2⟩]
      · have := hr (u - a) ⟨by linarith, by linarith [hu.2]⟩
        rw [add_sub_cancel] at this
        linarith [hu.2]
    · rw [uIcc_of_ge hba] at hu
      rcases hu.1.eq_or_lt with rfl | h1
      · exact hfb.symm.le
      · exact hge u ⟨h1, hu.2⟩
    · exact ⟨b, ⟨by linarith, le_rfl⟩, hle⟩

theorem isSucc_reflect_iff {a b : ℝ} : T.reflect.IsSucc a b ↔ T.IsSucc (-b) (-a) := by
  refine eventually_congr (Eventually.of_forall fun t => ?_)
  rw [lineRel_reflect_iff, neg_add, neg_sub, ← sub_eq_add_neg, show t - b = -b + t by ring]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- A value off the exceptional ones has one partner at most. -/
theorem eq_or_eq_of_notMem_crit {c e e' : ℝ} (hc : T.f c ∉ T.crit) (h : T.LineRel c e)
    (h' : T.LineRel c e') : e = c ∨ e' = c ∨ e = e' := by
  have key : ∀ {x y z : ℝ}, T.LineRel x z → y ∈ Ioo x z → T.f y = T.f x → T.f x ∈ T.crit := by
    intro x y z hxz hy he
    by_contra hx
    obtain ⟨δ, hδ, s, hs, hst⟩ := T.straight y (he ▸ hx)
    set t := min δ (min (y - x) (z - y))
    have ht : 0 < t := lt_min hδ (lt_min (by linarith [hy.1]) (by linarith [hy.2]))
    have hm := min_le_left δ (min (y - x) (z - y))
    have hm1 : t ≤ y - x := (min_le_right _ _).trans (min_le_left _ _)
    have hm2 : t ≤ z - y := (min_le_right _ _).trans (min_le_right _ _)
    have h1 := hxz.2 (y + t) (Icc_subset_uIcc ⟨by linarith [hy.1], by linarith⟩)
    have h2 := hxz.2 (y + -t) (Icc_subset_uIcc ⟨by linarith, by linarith [hy.2]⟩)
    rw [hst t ⟨by linarith, hm⟩] at h1
    rw [hst (-t) ⟨by linarith, by linarith⟩] at h2
    rcases hs with rfl | rfl <;> linarith
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2, h3⟩ := hne
  have fin : ∀ {x y z : ℝ}, x < y → y < z → T.LineRel x z → T.f y = T.f x →
      T.f x = T.f c → False := fun hxy hyz hxz he hx => hc (hx ▸ key hxz ⟨hxy, hyz⟩ he)
  have hee := LineRel.trans T (LineRel.symm T h) h'
  rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b <;>
    rcases lt_or_gt_of_ne h3 with d | d
  · exact fin d b (LineRel.symm T h) hee.1.symm h.1.symm
  · exact fin d a (LineRel.symm T h') hee.1 h'.1.symm
  · exact fin a b hee h.1 h.1.symm
  · linarith
  · linarith
  · exact fin b a (LineRel.symm T hee) h'.1 h'.1.symm
  · exact fin a d h' h.1.symm rfl
  · exact fin b d h h'.1.symm rfl

/-- Right of a point the function avoids finitely many given values. -/
theorem eventually_notMem {B : Set ℝ} (hB : B.Finite) (a : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), T.f (a + t) ∉ B := by
  obtain ⟨ε, hε, s, hs, hr⟩ := T.slope_right a
  have hfin : ((fun t => T.f a + s * t) ⁻¹' B).Finite :=
    hB.preimage fun x _ y _ h => by rcases hs with rfl | rfl <;> simpa using h
  have h0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∉ (fun t => T.f a + s * t) ⁻¹' B :=
    hfin.eventually_cofinite_notMem.filter_mono ((nhdsGT_le_nhdsNE 0).trans (nhdsNE_le_cofinite 0))
  filter_upwards [h0, Ioo_mem_nhdsGT hε] with t ht ht'
  rw [hr t ⟨ht'.1.le, ht'.2.le⟩]
  exact ht

theorem eventually_notMem_crit (a : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), T.f (a + t) ∉ T.crit :=
  T.eventually_notMem T.finite_crit a

theorem isSucc_right_unique {a b b' : ℝ} (h : T.IsSucc a b) (h' : T.IsSucc a b') : b = b' := by
  by_contra hne
  obtain ⟨t, ⟨⟨⟨h1, h2⟩, h3⟩, ht⟩, ht0⟩ := ((((h.and h').and (T.eventually_notMem_crit a)).and
    (eventually_ne_of_tendsto_ne b b')).and self_mem_nhdsWithin).exists
  rcases T.eq_or_eq_of_notMem_crit h3 h1 h2 with e | e | e
  · exact ht.1 (by linarith)
  · exact ht.2 (by linarith)
  · exact hne (by linarith)
where
  eventually_ne_of_tendsto_ne (b b' : ℝ) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), a + 2 * t ≠ b ∧ a + 2 * t ≠ b' := by
    have key : ∀ c : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), a + 2 * t ≠ c := by
      intro c
      rcases lt_or_ge a c with hc | hc
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 hc))] with t ht
        linarith [ht.2]
      · filter_upwards [self_mem_nhdsWithin] with t ht
        linarith [mem_Ioi.1 ht]
    exact (key b).and (key b')

theorem isSucc_left_unique {a a' b : ℝ} (h : T.IsSucc a b) (h' : T.IsSucc a' b) : a = a' := by
  have h1 := T.reflect.isSucc_right_unique (a := -b) (b := -a) (b' := -a')
    (T.isSucc_reflect_iff.2 (by simpa using h)) (T.isSucc_reflect_iff.2 (by simpa using h'))
  linarith

theorem exists_isPred (b : ℝ) : ∃ a, T.IsSucc a b := by
  obtain ⟨c, hc, -⟩ := T.reflect.exists_isSucc (-b)
  exact ⟨-c, by simpa using T.isSucc_reflect_iff.1 hc⟩

/-- The point whose left neighbourhood is identified with the right one of `a`. -/
def succ (a : ℝ) : ℝ :=
  (T.exists_isSucc a).choose

theorem isSucc_succ (a : ℝ) : T.IsSucc a (T.succ a) :=
  (T.exists_isSucc a).choose_spec.1

theorem lineRel_succ (a : ℝ) : T.LineRel a (T.succ a) :=
  (T.exists_isSucc a).choose_spec.2.1

theorem succ_add_zsmul (a : ℝ) (k : ℤ) :
    T.succ (a + k * T.period) = T.succ a + k * T.period := by
  refine T.isSucc_right_unique (T.isSucc_succ _) ?_
  filter_upwards [T.isSucc_succ a] with t ht
  have := (T.lineRel_add_zsmul k).2 ht
  rwa [show a + t + k * T.period = a + k * T.period + t by ring,
    show T.succ a - t + k * T.period = T.succ a + k * T.period - t by ring] at this

theorem injective_succ : Function.Injective T.succ := fun x y e =>
  T.isSucc_left_unique (T.isSucc_succ x) (e ▸ T.isSucc_succ y)

theorem lineRel_iterate_succ (a : ℝ) (i : ℕ) : T.LineRel a (T.succ^[i] a) := by
  induction i with
  | zero => exact T.lineRel_refl a
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact LineRel.trans T ih (T.lineRel_succ _)

theorem finite_level (c p q : ℝ) : {x ∈ Icc p q | T.f x = c}.Finite := by
  have hK : IsCompact {x ∈ Icc p q | T.f x = c} :=
    isCompact_Icc.inter_right (isClosed_eq T.continuous_f continuous_const)
  refine hK.finite (isDiscrete_iff_discreteTopology.2
    (discreteTopology_iff_isOpen_singleton.2 fun ⟨x, hx⟩ => ?_))
  obtain ⟨ε, hε, s, hs, hr⟩ := T.slope_right x
  obtain ⟨ε', hε', s', hs', hl⟩ := T.slope_left x
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  rw [mem_singleton_iff] at hy
  subst hy
  rw [nhds_subtype_eq_comap, mem_comap]
  refine ⟨Ioo (x - ε') (x + ε), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  rintro ⟨y, hy⟩ ⟨h1, h2⟩
  simp only at h1 h2
  refine Subtype.ext ?_
  rcases le_total x y with h | h
  · have := hr (y - x) ⟨sub_nonneg.2 h, by linarith⟩
    rw [add_sub_cancel, hy.2, hx.2] at this
    rcases hs with rfl | rfl <;> linarith
  · have := hl (x - y) ⟨sub_nonneg.2 h, by linarith⟩
    rw [sub_sub_cancel, hy.2, hx.2] at this
    rcases hs' with rfl | rfl <;> linarith

/-- Up to the period a class is one orbit of the successor. -/
theorem exists_iterate_eq {a b : ℝ} (h : T.LineRel a b) :
    ∃ (n : ℕ) (k : ℤ), T.succ^[n] a = b + k * T.period := by
  have up : ∀ (N : ℕ) {a b : ℝ}, T.LineRel a b → a ≤ b →
      {x ∈ Icc a b | T.f x = T.f a}.ncard ≤ N → ∃ n, T.succ^[n] a = b := by
    intro N
    induction N with
    | zero =>
      intro a b _ hab hN
      have hfin := T.finite_level (T.f a) a b
      have := (Set.ncard_pos hfin).2 ⟨a, ⟨le_rfl, hab⟩, rfl⟩
      omega
    | succ N ih =>
      intro a b h hab hN
      rcases hab.eq_or_lt with rfl | hlt
      · exact ⟨0, rfl⟩
      obtain ⟨-, hl, hup, hdown⟩ := (T.exists_isSucc a).choose_spec
      change T.LineRel a (T.succ a) at hl
      change a < T.succ a → _ at hup
      change T.succ a ≤ a → _ at hdown
      obtain ⟨ε, hε, s, hs, hr⟩ := T.slope_right a
      have hs1 : s = 1 := by
        rcases hs with rfl | rfl
        · rfl
        · have ht : 0 < min ε (b - a) := lt_min hε (by linarith)
          have h1 := hr _ ⟨ht.le, min_le_left _ _⟩
          have h2 := h.2 (a + min ε (b - a))
            (Icc_subset_uIcc ⟨by linarith, by linarith [min_le_right ε (b - a)]⟩)
          linarith
      subst hs1
      have hnext : a < T.succ a := by
        by_contra hle
        push Not at hle
        obtain ⟨t, ⟨h1, ht⟩⟩ := ((T.isSucc_succ a).and (Ioo_mem_nhdsGT hε)).exists
        have h4 := h1.2 a (by
          rw [uIcc_of_ge (by linarith [ht.1])]
          constructor <;> linarith [ht.1])
        rw [hr t ⟨ht.1.le, ht.2.le⟩] at h4
        linarith [ht.1]
      have hle : T.succ a ≤ b := by
        by_contra hgt
        push Not at hgt
        linarith [hup hnext b ⟨hlt, hgt⟩, h.1]
      have hbr : T.LineRel (T.succ a) b := LineRel.trans T (LineRel.symm T hl) h
      have hlt' : {x ∈ Icc (T.succ a) b | T.f x = T.f (T.succ a)}.ncard <
          {x ∈ Icc a b | T.f x = T.f a}.ncard := by
        refine Set.ncard_lt_ncard ⟨fun x hx => ⟨⟨by linarith [hx.1.1], hx.1.2⟩,
          hx.2.trans hl.1.symm⟩, fun hsub => ?_⟩ (T.finite_level _ _ _)
        linarith [(hsub ⟨⟨le_rfl, hlt.le⟩, rfl⟩).1.1]
      obtain ⟨n, hn⟩ := ih hbr hle (by omega)
      exact ⟨n + 1, by rw [Function.iterate_succ_apply, hn]⟩
  rcases le_total a b with hab | hab
  · obtain ⟨n, hn⟩ := up _ h hab le_rfl
    exact ⟨n, 0, by simp [hn]⟩
  -- the orbit of `b` reaches `a` and, the classes being finite up to the period, comes back
  obtain ⟨n, hn⟩ := up _ (LineRel.symm T h) hab le_rfl
  have hfin := T.finite_level (T.f b) 0 T.period
  obtain ⟨i, j, hij, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun i => toIcoMod T.period_pos 0 (T.succ^[i] b))
    (t := {x ∈ Icc 0 T.period | T.f x = T.f b}) (fun i => by
      have hm := toIcoMod_mem_Ico T.period_pos 0 (T.succ^[i] b)
      rw [zero_add] at hm
      refine ⟨Ico_subset_Icc_self hm, ?_⟩
      rw [(T.lineRel_iterate_succ b i).1, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      simpa [sub_eq_add_neg] using T.f_add_zsmul (T.succ^[i] b)
        (-toIcoDiv T.period_pos 0 (T.succ^[i] b))) hfin
  simp only [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul] at he
  have hshift : ∀ (m : ℕ) (x : ℝ) (k : ℤ),
      T.succ^[m] (x + k * T.period) = T.succ^[m] x + k * T.period := by
    intro m x k
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, T.succ_add_zsmul,
        Function.iterate_succ_apply']
  set k₀ : ℤ := toIcoDiv T.period_pos 0 (T.succ^[j] b) - toIcoDiv T.period_pos 0 (T.succ^[i] b)
  have hper : T.succ^[j - i] b = b + k₀ * T.period := by
    apply T.injective_succ.iterate i
    rw [hshift, ← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]
    simp only [k₀]
    push_cast
    linarith
  have hper' : ∀ M : ℕ, T.succ^[M * (j - i)] b = b + ((M * k₀ : ℤ) : ℝ) * T.period := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hper, hshift, ih]
      push_cast
      ring
  refine ⟨(n + 1) * (j - i) - n, (n + 1) * k₀, ?_⟩
  have hle : n ≤ (n + 1) * (j - i) :=
    le_trans (by omega) (Nat.le_mul_of_pos_right (n + 1) (by omega : 0 < j - i))
  rw [← hn, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  have := hper' (n + 1)
  push_cast at this ⊢
  exact this

end TreeLine

end Surface

end
