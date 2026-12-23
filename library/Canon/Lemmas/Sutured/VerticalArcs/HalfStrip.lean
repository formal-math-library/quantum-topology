/-
Paths in half a strip from its middle line to an edge, off a curve made vertical by a motion.
-/
import Canon.Lemmas.Sutured.VerticalArcs.StripMotion
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Paths in half a strip

Let a strip motion carry the part of a closed set in the strip to vertical segments, each of which
came from a part that meets the middle line at most once.  Then off the set every point of an edge
is joined through the open half strip to a point of the middle line, and every point of the middle
line to a point of each edge: follow the vertical line, or go sideways to the first obstacle and
follow it.

## Main results

* `Sutured.IsStripMotion.exists_descent`: from an edge down to a level.
* `Sutured.IsStripMotion.exists_ascent`: from the middle line up to an edge.
-/

open Complex Set Filter Topology

noncomputable section

namespace Sutured.IsStripMotion

variable {G : ℝ → ℂ → ℂ} {Γ : Set ℂ} {s : ℝ}

/-- The height of a point of the strip is strictly inside before it reaches the edge. -/
theorem abs_im_lt_one_iff (hG : IsStripMotion G) (τ : ℝ) (z : ℂ) :
    |(G τ z).im| < 1 ↔ |z.im| < 1 := by
  have h1 := hG.edge 1 (by simp) τ z
  have h2 := hG.edge (-1) (by simp) τ z
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hG.abs_im_le_one_iff τ z, ne_eq, ne_eq,
    abs_eq zero_le_one, abs_eq zero_le_one, h1, h2]

/-- **Down from an edge:** a point of an edge off the set is joined through the strip, above a
given level, to a point of that level. -/
theorem exists_descent (hG : IsStripMotion G)
    (hvert : ∀ w w' : ℂ, |w.im| ≤ 1 → |w'.im| ≤ 1 → w.re = w'.re → w ∈ G 1 '' Γ → w' ∈ G 1 '' Γ)
    (hs : s = 1 ∨ s = -1) {z : ℂ} (hz : z.im = s) (hzΓ : z ∉ Γ) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l < 1) : ∃ z' : ℂ, s * z'.im = l ∧ z' ∉ Γ ∧
      JoinedIn ({w | l < s * w.im ∧ s * w.im < 1 ∧ w ∉ Γ} ∪ {z, z'}) z z' := by
  obtain ⟨G', hG', hGG⟩ := hG.exists_symm
  have hinv : ∀ w, G' 1 (G 1 w) = w := fun w => (hGG 1 w).1
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hse : s ∈ ({-1, 1} : Set ℝ) := by rcases hs with rfl | rfl <;> simp
  set p : ℝ → ℂ := fun v => G' 1 ((G 1 z).re + (v * s : ℝ) * I) with hp
  have hpc : Continuous p := (hG'.contDiff_stage 1).continuous.comp (by fun_prop)
  have hzim : (G 1 z).im = s := (hG.edge s hse 1 z).2 hz
  have hp1 : p 1 = z := by
    rw [hp]
    show G' 1 _ = z
    conv_rhs => rw [← hinv z]
    exact congrArg (G' 1) (Complex.ext (by simp) (by simp [hzim]))
  have hfree : ∀ v ∈ Icc (-1 : ℝ) 1, p v ∉ Γ := fun v hv h => hzΓ (by
    have habs : |v * s| ≤ 1 := by
      rcases hs with rfl | rfl <;> simpa [abs_le] using (by constructor <;> linarith [hv.1, hv.2])
    obtain ⟨y, hy, hye⟩ := hvert ((G 1 z).re + (v * s : ℝ) * I) (G 1 z) (by simpa using habs)
      (by rw [hzim]; rcases hs with rfl | rfl <;> norm_num) (by simp)
      ⟨p v, h, (hGG 1 _).2⟩
    exact (hG.bijective 1).1 hye ▸ hy)
  have hlt : ∀ v ∈ Ioo (-1 : ℝ) 1, |(p v).im| < 1 := fun v hv => by
    rw [hp, ← hG.abs_im_lt_one_iff 1]
    simp only [(hGG 1 _).2]
    rcases hs with rfl | rfl <;> simpa [abs_lt] using (by constructor <;> linarith [hv.1, hv.2])
  have hbot : (p (-1)).im = -s := by
    have he : -s ∈ ({-1, 1} : Set ℝ) := by rcases hs with rfl | rfl <;> simp
    rw [← hG.edge (-s) he 1, hp]
    simp only [(hGG 1 _).2]
    simp
  -- the last time at which the level is reached
  set S : Set ℝ := Icc (-1) 1 ∩ {v | s * (p v).im ≤ l} with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right
    (isClosed_le (continuous_const.mul (continuous_im.comp hpc)) continuous_const)
  have hSne : S.Nonempty :=
    ⟨-1, ⟨le_rfl, by norm_num⟩, by simp only [mem_ofPred_eq, hbot, mul_neg, hss]; linarith⟩
  obtain ⟨v₁, hv₁, hmax⟩ := hSc.exists_isGreatest hSne
  have h11 : s * (p 1).im = 1 := by rw [hp1, hz, hss]
  have hv₁1 : v₁ < 1 := lt_of_le_of_ne hv₁.1.2 fun h => by
    have := hv₁.2; simp only [mem_ofPred_eq, h, h11] at this; linarith
  have hgt : ∀ v ∈ Ioc v₁ 1, l < s * (p v).im := fun v hv => by
    by_contra h
    have hvS : v ∈ S := ⟨⟨by linarith [hv₁.1.1, hv.1], hv.2⟩, not_lt.1 h⟩
    linarith [hmax hvS, hv.1]
  have hval : s * (p v₁).im = l := by
    refine le_antisymm hv₁.2 ?_
    have hc : ContinuousWithinAt (fun v => s * (p v).im) (Ioi v₁) v₁ :=
      (continuous_const.mul (continuous_im.comp hpc)).continuousWithinAt
    exact ge_of_tendsto hc (Filter.eventually_of_mem (Ioc_mem_nhdsGT hv₁1)
      fun v hv => (hgt v hv).le)
  refine ⟨p v₁, hval, hfree v₁ hv₁.1, JoinedIn.ofLine (f := fun t => p (1 + t * (v₁ - 1)))
    (hpc.comp (by fun_prop)).continuousOn (by simp [hp1]) (by simp) ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact Or.inr (Or.inl (by simp [hp1]))
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · exact Or.inr (Or.inr (by simp))
  have hv : 1 + t * (v₁ - 1) ∈ Ioo v₁ 1 := ⟨by nlinarith, by nlinarith⟩
  have hvI : 1 + t * (v₁ - 1) ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hv₁.1.1, hv.1], hv.2⟩
  refine Or.inl ⟨hgt _ (Ioo_subset_Ioc_self hv), ?_, hfree _ (Ioo_subset_Icc_self hvI)⟩
  have := abs_lt.1 (hlt _ hvI)
  rcases hs with rfl | rfl <;> linarith [this.1, this.2]

/-- **Up from the middle line:** a point of the middle line off the set is joined through the open
half strip to a point of its edge off the set, when no two points of the set on the middle line
come to one vertical line. -/
theorem exists_ascent (hG : IsStripMotion G) (hΓ : IsClosed Γ)
    (hvert : ∀ w w' : ℂ, |w.im| ≤ 1 → |w'.im| ≤ 1 → w.re = w'.re → w ∈ G 1 '' Γ → w' ∈ G 1 '' Γ)
    (hone : ∀ w ∈ Γ, ∀ w' ∈ Γ, w.im = 0 → w'.im = 0 → (G 1 w).re = (G 1 w').re → w = w')
    (hs : s = 1 ∨ s = -1) {z : ℂ} (hz : z.im = 0) (hzΓ : z ∉ Γ) :
    ∃ z' : ℂ, z'.im = s ∧ z' ∉ Γ ∧
      JoinedIn ({w | 0 < s * w.im ∧ s * w.im < 1 ∧ w ∉ Γ} ∪ {z, z'}) z z' := by
  obtain ⟨G', hG', hGG⟩ := hG.exists_symm
  have hinv : ∀ w, G' 1 (G 1 w) = w := fun w => (hGG 1 w).1
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hse : s ∈ ({-1, 1} : Set ℝ) := by rcases hs with rfl | rfl <;> simp
  have hGc := (hG.contDiff_stage 1).continuous
  have hG'c := (hG'.contDiff_stage 1).continuous
  -- a short step off the line
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΓ.isOpen_compl z hzΓ
  set ε := min (r / 2) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (half_pos hr) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set a : ℂ := z.re + (s * ε : ℝ) * I with ha
  have hshort : ∀ t ∈ Icc (0 : ℝ) 1, (z.re : ℂ) + (s * ε * t : ℝ) * I ∉ Γ := fun t ht => by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, show (z.re : ℂ) + (s * ε * t : ℝ) * I - z =
      ((s * ε * t : ℝ) : ℂ) * I from Complex.ext (by simp) (by simp [hz]), norm_mul, norm_I,
      mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hε0,
      abs_of_nonneg ht.1]
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    rw [hs1]
    nlinarith [(min_le_left (r / 2) (1 / 2 : ℝ) : ε ≤ r / 2), ht.2]
  set F : Set ℂ := {w | 0 < s * w.im ∧ s * w.im < 1 ∧ w ∉ Γ} with hF
  have hεF : ∀ x : ℝ, (x : ℂ) + (s * ε : ℝ) * I ∉ Γ → (x : ℂ) + (s * ε : ℝ) * I ∈ F := fun x hx =>
    ⟨by simp [← mul_assoc, hss, hε0], by simp [← mul_assoc, hss, hε1], hx⟩
  have haF : a ∈ F := hεF _ (by simpa [ha] using hshort 1 (by simp))
  have hza : ∀ z', JoinedIn (F ∪ {z, z'}) z a := fun z' => by
    refine JoinedIn.ofLine (f := fun t => (z.re : ℂ) + (s * ε * t : ℝ) * I)
      (by fun_prop) (Complex.ext (by simp) (by simp [hz])) (by simp [ha]) ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact Or.inr (Or.inl (Complex.ext (by simp) (by simp [hz])))
    refine Or.inl ⟨?_, ?_, hshort t ht⟩
    · simp [← mul_assoc, hss, mul_pos hε0 ht0]
    · simp [← mul_assoc, hss]; nlinarith [ht.2]
  suffices h : ∃ b ∈ F, ∃ z' : ℂ, z'.im = s ∧ z' ∉ Γ ∧ JoinedIn F a b ∧
      JoinedIn (F ∪ {z'}) b z' by
    obtain ⟨b, hb, z', h1, h2, hab, hbz⟩ := h
    exact ⟨z', h1, h2, ((hza z').trans (hab.mono subset_union_left)).trans
      (hbz.mono (union_subset_union_right _ (by simp)))⟩
  -- upwards along the vertical line of a point
  have hup : ∀ b ∈ F, (∀ v ∈ uIcc (G 1 b).im s, 0 < s * (G' 1 ((G 1 b).re + v * I)).im) →
      ∃ z' : ℂ, z'.im = s ∧ z' ∉ Γ ∧ JoinedIn (F ∪ {z'}) b z' := by
    intro b hb hpos
    have hbs : |b.im| < 1 := by
      rw [abs_lt]; rcases hs with rfl | rfl <;> constructor <;> linarith [hb.1, hb.2.1]
    have hGb := (hG.abs_im_lt_one_iff 1 b).2 hbs
    set q : ℝ → ℂ := fun t =>
      G' 1 ((G 1 b).re + (((G 1 b).im + t * (s - (G 1 b).im) : ℝ) : ℂ) * I) with hq
    have hq0 : q 0 = b := by
      show G' 1 _ = b
      conv_rhs => rw [← hinv b]
      exact congrArg (G' 1) (Complex.ext (by simp) (by simp))
    have hq1 : (q 1).im = s := by
      rw [← hG.edge s hse 1, hq]
      simp only [(hGG 1 _).2]
      simp
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, |(G 1 b).im + t * (s - (G 1 b).im)| ≤ 1 := fun t ht => by
      obtain ⟨h1, h2⟩ := abs_lt.1 hGb
      rcases hs with rfl | rfl <;> rw [abs_le] <;> constructor <;> nlinarith [ht.1, ht.2]
    have hnot : ∀ t ∈ Icc (0 : ℝ) 1, q t ∉ Γ := fun t ht h => hb.2.2 (by
      obtain ⟨y, hy, hye⟩ := hvert _ (G 1 b) (by simpa using hmem t ht) hGb.le (by simp)
        ⟨q t, h, (hGG 1 _).2⟩
      exact (hG.bijective 1).1 hye ▸ hy)
    refine ⟨q 1, hq1, hnot 1 (by simp), JoinedIn.ofLine (f := q)
      (hG'c.comp (by fun_prop)).continuousOn hq0 rfl ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact Or.inr rfl
    refine Or.inl ⟨hpos _ ?_, ?_, hnot t ht⟩
    · rw [mem_uIcc]
      rcases le_total (G 1 b).im s with hle | hle
      · exact Or.inl ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      · exact Or.inr ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
    · have h : |(q t).im| < 1 := by
        rw [hq, ← hG.abs_im_lt_one_iff 1]
        simp only [(hGG 1 _).2]
        obtain ⟨h1, h2⟩ := abs_lt.1 hGb
        simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, mul_zero, mul_one, zero_add,
          add_zero]
        rcases hs with rfl | rfl <;> rw [abs_lt] <;> constructor <;> nlinarith [ht.1]
      have := abs_lt.1 h
      rcases hs with rfl | rfl <;> linarith [this.1, this.2]
  by_cases hempty : ∀ x : ℝ, (x : ℂ) + (s * ε : ℝ) * I ∉ Γ
  · -- the line at that height is free: come down to it
    have hne : ∃ x : ℝ, ((x : ℂ) + (s : ℝ) * I) ∉ Γ := by
      by_contra h
      push Not at h
      have hedge : G 1 a ∈ G 1 '' Γ → False := fun ⟨y, hy, hye⟩ =>
        haF.2.2 ((hG.bijective 1).1 hye ▸ hy)
      refine hedge (hvert ((G 1 a).re + (s : ℝ) * I) _
        (by rcases hs with rfl | rfl <;> simp) ?_ (by simp) ?_)
      · refine ((hG.abs_im_lt_one_iff 1 a).2 ?_).le
        rcases hs with rfl | rfl <;> simpa [ha, abs_lt] using And.intro (by linarith) hε1
      · set y := G' 1 ((G 1 a).re + (s : ℝ) * I)
        have hy : y.im = s := by
          rw [← hG.edge s hse 1, (hGG 1 _).2]
          simp
        refine ⟨y, ?_, (hGG 1 _).2⟩
        convert h y.re
        exact Complex.ext (by simp) (by simp [hy])
    obtain ⟨x, hx⟩ := hne
    obtain ⟨w, hw, hwΓ, hj⟩ := hG.exists_descent hvert hs (z := (x : ℂ) + (s : ℝ) * I)
      (by simp) hx hε0.le hε1
    have hwre : w = (w.re : ℂ) + (s * ε : ℝ) * I := by
      refine Complex.ext (by simp) ?_
      simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, mul_zero, mul_one, zero_add,
        add_zero]
      calc w.im = s * (s * w.im) := by rw [← mul_assoc, hss, one_mul]
        _ = s * ε := by rw [hw]
    refine ⟨w, hwre ▸ hεF _ (hempty _), _, by simp, hx, ?_, ?_⟩
    · refine JoinedIn.ofLine (f := fun t : ℝ => ((z.re + t * (w.re - z.re) : ℝ) : ℂ) +
        (s * ε : ℝ) * I) (by fun_prop) (by simp [ha])
        (by conv_rhs => rw [hwre]
            simp) ?_
      rintro _ ⟨t, -, rfl⟩
      exact hεF _ (hempty _)
    · refine hj.symm.mono ?_
      rintro y (⟨h1, h2, h3⟩ | rfl | rfl)
      · exact Or.inl ⟨hε0.trans h1, h2, h3⟩
      · exact Or.inr rfl
      · exact Or.inl (hwre ▸ hεF _ (hempty _))
  push Not at hempty
  obtain ⟨x, hx⟩ := hempty
  -- go sideways to the first obstacle
  set l : ℝ → ℂ := fun t => ((z.re + t * (x - z.re) : ℝ) : ℂ) + (s * ε : ℝ) * I with hl
  have hlc : Continuous l := by fun_prop
  set T : Set ℝ := Icc 0 1 ∩ l ⁻¹' Γ with hT
  obtain ⟨t₁, ht₁, hmin⟩ := (isCompact_Icc.inter_right (hΓ.preimage hlc)).exists_isLeast
    (show T.Nonempty from ⟨1, by simp, by simpa [hl] using hx⟩)
  have ht₁0 : 0 < t₁ := lt_of_le_of_ne ht₁.1.1 fun h => haF.2.2 (by
    have := ht₁.2
    simpa [mem_preimage, ← h, hl, ha] using this)
  set c := G 1 (l t₁) with hc
  have hl1 : |(l t₁).im| < 1 := by
    rcases hs with rfl | rfl <;> simpa [hl, abs_lt] using And.intro (by linarith) hε1
  have hcabs := (hG.abs_im_lt_one_iff 1 (l t₁)).2 hl1
  -- the obstacle stays in the half strip up to the edge
  set h' : ℝ → ℝ := fun v => s * (G' 1 (c.re + v * I)).im with hh'
  have hh'c : Continuous h' := continuous_const.mul (continuous_im.comp (hG'c.comp (by fun_prop)))
  have hin : ∀ v ∈ Icc (-1 : ℝ) 1, G' 1 (c.re + v * I) ∈ Γ := fun v hv => by
    obtain ⟨y, hy, hye⟩ := hvert c (c.re + v * I) hcabs.le (by simpa [abs_le] using hv) (by simp)
      (mem_image_of_mem _ ht₁.2)
    rw [← hye, hinv]
    exact hy
  have hcv : h' c.im = ε := by
    rw [hh']
    simp only [re_add_im, hc, hinv]
    simp [hl, ← mul_assoc, hss]
  have hend : ∀ e ∈ ({-1, 1} : Set ℝ), h' e = s * e := fun e he => by
    show s * (G' 1 (c.re + e * I)).im = s * e
    congr 1
    rw [← hG.edge e he 1, (hGG 1 _).2]
    simp
  have hseg : ∀ v ∈ uIcc c.im s, 0 < h' v := by
    intro v hv
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨h1, h2⟩ := abs_lt.1 hcabs
    have hsI : s ∈ Icc (-1 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num
    have hvI : v ∈ Icc (-1 : ℝ) 1 := (uIcc_subset_Icc ⟨h1.le, h2.le⟩ hsI) hv
    have h0 : h' (-s) ≤ 0 := by
      rw [hend _ (by rcases hs with rfl | rfl <;> simp), mul_neg, hss]
      norm_num
    -- one zero beyond the point and one before it
    obtain ⟨a₁, ha₁, e₁⟩ := intermediate_value_uIcc hh'c.continuousOn
      (show (0 : ℝ) ∈ uIcc (h' (-s)) (h' c.im) by rw [hcv, mem_uIcc]; exact Or.inl ⟨h0, hε0.le⟩)
    obtain ⟨a₂, ha₂, e₂⟩ := intermediate_value_uIcc hh'c.continuousOn
      (show (0 : ℝ) ∈ uIcc (h' v) (h' c.im) by rw [hcv, mem_uIcc]; exact Or.inl ⟨hcon, hε0.le⟩)
    have hsI' : -s ∈ Icc (-1 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num
    have i₁ : a₁ ∈ Icc (-1 : ℝ) 1 := (uIcc_subset_Icc hsI' ⟨h1.le, h2.le⟩) ha₁
    have i₂ : a₂ ∈ Icc (-1 : ℝ) 1 := (uIcc_subset_Icc hvI ⟨h1.le, h2.le⟩) ha₂
    have hzero : ∀ a, h' a = 0 → (G' 1 (c.re + a * I)).im = 0 := fun a h => by
      rcases hs with rfl | rfl <;> simpa [hh'] using h
    have he := hone _ (hin a₁ i₁) _ (hin a₂ i₂) (hzero _ e₁) (hzero _ e₂)
      (by simp only [(hGG 1 _).2]; simp)
    have ha : a₁ = a₂ := by
      have := congrArg (fun w => (G 1 w).im) he
      simpa [(hGG 1 _).2] using this
    have hac : a₁ = c.im := by
      rw [mem_uIcc] at ha₁ ha₂ hv
      rw [← ha] at ha₂
      rcases hs with rfl | rfl <;> rcases ha₁ with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
        rcases ha₂ with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> rcases hv with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> linarith
    rw [hac, hcv] at e₁
    exact hε0.ne' e₁
  have hcpt : IsCompact ((fun v : ℝ => (c.re : ℂ) + v * I) '' uIcc c.im s) :=
    isCompact_uIcc.image (by fun_prop)
  obtain ⟨δ, hδ, hthick⟩ := hcpt.exists_thickening_subset_open
    (isOpen_lt continuous_const (continuous_const.mul (continuous_im.comp hG'c)))
    (show (fun v : ℝ => (c.re : ℂ) + v * I) '' uIcc c.im s ⊆ {w | 0 < s * (G' 1 w).im} from
      image_subset_iff.2 hseg)
  obtain ⟨d, hd, hclose⟩ := Metric.continuous_iff.1 (hGc.comp hlc) t₁ δ hδ
  set t := max 0 (t₁ - d / 2) with ht
  have ht0 : 0 ≤ t := le_max_left _ _
  have htt : t < t₁ := max_lt ht₁0 (by linarith)
  have hfree : ∀ t' ∈ Icc 0 t, l t' ∈ F := fun t' ht' => hεF _ fun h => by
    have := hmin (show t' ∈ T from ⟨⟨ht'.1, by linarith [ht'.2, ht₁.1.2]⟩, h⟩)
    linarith [ht'.2]
  have hdist : ‖G 1 (l t) - c‖ < δ := by
    rw [← dist_eq_norm]
    exact hclose t (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right 0 (t₁ - d / 2)])
  have hbF := hfree t ⟨ht0, le_rfl⟩
  obtain ⟨z', h1, h2, h3⟩ := hup (l t) hbF fun v hv => hthick (by
    rw [Metric.mem_thickening_iff]
    set b := G 1 (l t)
    by_cases hvin : v ∈ uIcc c.im s
    · refine ⟨c.re + v * I, mem_image_of_mem _ hvin, ?_⟩
      rw [dist_eq_norm, show (b.re : ℂ) + v * I - (c.re + v * I) = ((b - c).re : ℂ) by simp,
        norm_real, Real.norm_eq_abs]
      exact (abs_re_le_norm _).trans_lt hdist
    -- outside the segment the height lies between those of the two points
    have hbet : |v - c.im| ≤ |b.im - c.im| := by
      rw [uIcc, mem_Icc] at hvin hv
      obtain ⟨hv1, hv2⟩ := hv
      rw [inf_le_iff] at hv1
      rw [le_sup_iff] at hv2
      rcases not_and_or.1 hvin with h | h
      · rw [inf_le_iff, not_or, not_le, not_le] at h
        have hb : b.im ≤ v := hv1.resolve_right (not_le.2 h.2)
        rw [abs_of_nonpos (by linarith [h.1]), abs_of_nonpos (by linarith [h.1])]
        linarith
      · rw [le_sup_iff, not_or, not_le, not_le] at h
        have hb : v ≤ b.im := hv2.resolve_right (not_le.2 h.2)
        rw [abs_of_nonneg (by linarith [h.1]), abs_of_nonneg (by linarith [h.1])]
        linarith
    refine ⟨c.re + c.im * I, mem_image_of_mem _ left_mem_uIcc, lt_of_le_of_lt ?_ hdist⟩
    rw [re_add_im, dist_eq_norm, Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [normSq_apply, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, mul_re,
      mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
    nlinarith [sq_le_sq.2 hbet])
  refine ⟨l t, hbF, z', h1, h2, ?_, h3⟩
  refine JoinedIn.ofLine (f := fun u => l (u * t)) (by fun_prop) (by simp [hl, ha]) (by simp) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact hfree _ ⟨mul_nonneg hu.1 ht0, mul_le_of_le_one_left ht0 hu.2⟩

end Sutured.IsStripMotion

end
