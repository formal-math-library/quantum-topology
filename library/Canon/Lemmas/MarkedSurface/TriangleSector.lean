/-
The triangle with corners `0`, `1`, `i` as a Jordan domain, and the straightening of its
crosscuts.
-/
import Canon.Lemmas.MarkedSurface.ArcSystem
import Canon.Lemmas.MarkedSurface.CrosscutSchoenflies
import Canon.Lemmas.Jordan.DiscNormal

/-!
# Crosscuts of a triangle

The closed triangle with corners `0`, `1`, `i` is the closed Jordan domain of its boundary.  An
arc from a point of the side `[0, 1]` to a point of the side `[0, i]` through the open triangle
is a crosscut, and any two such crosscuts are exchanged by a homeomorphism of the triangle that
fixes the third side pointwise and is piecewise linear on the two other sides.

* `MarkedSurface.isJordanCurve_sectorBoundary`, `MarkedSurface.inside_sectorBoundary`,
  `MarkedSurface.cell_sectorBoundary`: the triangle as a Jordan domain.
* `MarkedSurface.isCut_sector`: the crosscuts.
* `MarkedSurface.exists_homeomorph_sector`: straightening a crosscut.
-/

open Set Topology Complex

namespace MarkedSurface

/-! ### The triangle as a Jordan domain -/

/-- The segment between two points of the real axis, in coordinates. -/
theorem segment_ofReal_eq {s t : ℝ} (hst : s ≤ t) :
    segment ℝ (s : ℂ) (t : ℂ) = {z | z.im = 0 ∧ s ≤ z.re ∧ z.re ≤ t} := by
  ext z
  simp only [mem_segment_iff_exists_re_im, ofReal_re, ofReal_im, mul_zero, add_zero,
    mem_ofPred_eq]
  constructor
  · rintro ⟨θ, h0, h1, h2, h3⟩
    have h4 : 0 ≤ θ * (t - s) := mul_nonneg h0 (sub_nonneg.2 hst)
    have h5 : θ * (t - s) ≤ 1 * (t - s) := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hst)
    exact ⟨h3, by linarith, by linarith⟩
  · rintro ⟨him, hs, ht⟩
    rcases hst.eq_or_lt with rfl | hlt
    · exact ⟨0, le_rfl, zero_le_one, by linarith, him⟩
    · have hts : 0 < t - s := sub_pos.2 hlt
      refine ⟨(z.re - s) / (t - s), div_nonneg (by linarith) hts.le,
        (div_le_one hts).2 (by linarith), ?_, him⟩
      field_simp
      ring

/-- The segment between two points of the imaginary axis, in coordinates. -/
theorem segment_ofReal_mul_I_eq {s t : ℝ} (hst : s ≤ t) :
    segment ℝ ((s : ℂ) * I) ((t : ℂ) * I) = {z | z.re = 0 ∧ s ≤ z.im ∧ z.im ≤ t} := by
  ext z
  simp only [mem_segment_iff_exists_re_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, mul_one, sub_self, add_zero, mem_ofPred_eq]
  constructor
  · rintro ⟨θ, h0, h1, h2, h3⟩
    have h4 : 0 ≤ θ * (t - s) := mul_nonneg h0 (sub_nonneg.2 hst)
    have h5 : θ * (t - s) ≤ 1 * (t - s) := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hst)
    exact ⟨h2, by linarith, by linarith⟩
  · rintro ⟨hre, hs, ht⟩
    rcases hst.eq_or_lt with rfl | hlt
    · exact ⟨0, le_rfl, zero_le_one, hre, by linarith⟩
    · have hts : 0 < t - s := sub_pos.2 hlt
      refine ⟨(z.im - s) / (t - s), div_nonneg (by linarith) hts.le,
        (div_le_one hts).2 (by linarith), hre, ?_⟩
      field_simp
      ring

/-- The segment from `1` to `i`, in coordinates. -/
theorem segment_one_I_eq :
    segment ℝ (1 : ℂ) I = {z | z.re + z.im = 1 ∧ 0 ≤ z.re ∧ 0 ≤ z.im} := by
  ext z
  have h := mem_segment_ofReal_mul_I_iff one_pos z
  rw [ofReal_one, one_mul] at h
  rw [h, mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨h1, h2, h3⟩⟩

/-- The side of the triangle from `0` to `1`, in coordinates. -/
theorem segment_zero_one_eq :
    segment ℝ (0 : ℂ) 1 = {z | z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1} := by
  simpa using segment_ofReal_eq (s := 0) (t := 1) zero_le_one

/-- The side of the triangle from `0` to `i`, in coordinates. -/
theorem segment_zero_I_eq :
    segment ℝ (0 : ℂ) I = {z | z.re = 0 ∧ 0 ≤ z.im ∧ z.im ≤ 1} := by
  simpa using segment_ofReal_mul_I_eq (s := 0) (t := 1) zero_le_one

/-- The boundary of the triangle, in coordinates. -/
theorem sectorBoundary_eq :
    sectorBoundary = {z | z ∈ sector ∧ (z.im = 0 ∨ z.re + z.im = 1 ∨ z.re = 0)} := by
  rw [sectorBoundary, segment_zero_one_eq, segment_one_I_eq, segment_zero_I_eq]
  ext z
  simp only [sector, mem_union, mem_ofPred_eq]
  constructor
  · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩)
    · exact ⟨⟨h2, h1.ge, by linarith⟩, Or.inl h1⟩
    · exact ⟨⟨h2, h3, h1.le⟩, Or.inr (Or.inl h1)⟩
    · exact ⟨⟨h1.ge, h2, by linarith⟩, Or.inr (Or.inr h1)⟩
  · rintro ⟨⟨h1, h2, h3⟩, h | h | h⟩
    · exact Or.inl (Or.inl ⟨h, h1, by linarith⟩)
    · exact Or.inl (Or.inr ⟨h, h1, h2⟩)
    · exact Or.inr ⟨h, h2, by linarith⟩

/-- The open triangle lies in the closed triangle. -/
theorem openSector_subset_sector : openSector ⊆ sector :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

/-- A point of the closed triangle that is not in the open triangle lies on the boundary. -/
theorem mem_sectorBoundary_of_notMem_openSector {z : ℂ} (hz : z ∈ sector)
    (hzo : z ∉ openSector) : z ∈ sectorBoundary := by
  rw [sectorBoundary_eq]
  refine ⟨hz, ?_⟩
  by_cases h1 : z.im = 0
  · exact Or.inl h1
  by_cases h2 : z.re + z.im = 1
  · exact Or.inr (Or.inl h2)
  by_cases h3 : z.re = 0
  · exact Or.inr (Or.inr h3)
  exact absurd ⟨lt_of_le_of_ne hz.1 (Ne.symm h3), lt_of_le_of_ne hz.2.1 (Ne.symm h1),
    lt_of_le_of_ne hz.2.2 h2⟩ hzo

/-- The open triangle is open. -/
theorem isOpen_openSector : IsOpen openSector :=
  (isOpen_lt continuous_const continuous_re).and
    ((isOpen_lt continuous_const continuous_im).and
      (isOpen_lt (continuous_re.add continuous_im) continuous_const))

/-- The closed triangle is closed. -/
theorem isClosed_sector : IsClosed sector :=
  (isClosed_le continuous_const continuous_re).and
    ((isClosed_le continuous_const continuous_im).and
      (isClosed_le (continuous_re.add continuous_im) continuous_const))

/-- The open triangle is convex. -/
theorem convex_openSector : Convex ℝ openSector := by
  have h3 : Convex ℝ {z : ℂ | z.re + z.im < 1} :=
    convex_halfSpace_lt
      ⟨fun x y => by simp only [add_re, add_im]; ring, fun c x => by simp [mul_add]⟩ 1
  exact (convex_halfSpace_re_gt 0).inter ((convex_halfSpace_im_gt 0).inter h3)

/-- The boundary of the triangle with corners `0`, `1`, `i` is a Jordan curve. -/
theorem isJordanCurve_sectorBoundary : Jordan.IsJordanCurve sectorBoundary := by
  have h1I : (1 : ℂ) ≠ I := fun h => by simpa using congrArg Complex.im h
  have hA : Jordan.IsArc (segment ℝ (0 : ℂ) 1 ∪ segment ℝ 1 I) 0 I := by
    refine (Jordan.isArc_segment zero_ne_one).union (Jordan.isArc_segment h1I) ?_
    rw [segment_zero_one_eq, segment_one_I_eq]
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, Complex.ext_iff, one_re, one_im]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
      exact ⟨by linarith, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  refine hA.isJordanCurve_union (Jordan.isArc_segment I_ne_zero.symm).symm ?_
  rw [segment_zero_one_eq, segment_one_I_eq, segment_zero_I_eq]
  ext z
  simp only [mem_inter_iff, mem_union, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
    Complex.ext_iff, zero_re, zero_im, I_re, I_im]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩, h4, h5, h6⟩
    · exact Or.inl ⟨h4, h1⟩
    · exact Or.inr ⟨h4, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl ⟨h2, by linarith, by linarith⟩, h1, by linarith, by linarith⟩
    · exact ⟨Or.inr ⟨by linarith, by linarith, by linarith⟩, h1, by linarith, by linarith⟩

/-- The inside of the boundary of the triangle is the open triangle. -/
theorem inside_sectorBoundary : Jordan.inside sectorBoundary = openSector := by
  refine isJordanCurve_sectorBoundary.inside_eq_of_frontier_subset isOpen_openSector
    ⟨⟨(⟨1 / 4, 1 / 4⟩ : ℂ), by norm_num [openSector]⟩, convex_openSector.isPreconnected⟩
    ?_ ?_ ?_
  · refine Jordan.isBounded_unitSquare.subset fun z hz => ?_
    obtain ⟨h1, h2, h3⟩ := hz
    exact ⟨h1.le, by linarith, h2.le, by linarith⟩
  · intro z hz
    refine mem_sectorBoundary_of_notMem_openSector
      (closure_minimal openSector_subset_sector isClosed_sector hz.1) ?_
    have h := hz.2
    rwa [isOpen_openSector.interior_eq] at h
  · rw [sectorBoundary_eq, Set.disjoint_left]
    rintro z ⟨h1, h2, h3⟩ ⟨-, h | h | h⟩
    · exact h2.ne' h
    · exact h3.ne h
    · exact h1.ne' h

/-- The closed Jordan domain of the boundary of the triangle is the closed triangle. -/
theorem cell_sectorBoundary : Jordan.cell sectorBoundary = sector := by
  rw [Jordan.cell, inside_sectorBoundary]
  ext z
  constructor
  · rintro (h | h)
    · exact openSector_subset_sector h
    · rw [sectorBoundary_eq] at h
      exact h.1
  · intro h
    by_cases ho : z ∈ openSector
    · exact Or.inl ho
    · exact Or.inr (mem_sectorBoundary_of_notMem_openSector h ho)
/-- An arc in the triangle with corners `0`, `1`, `i` from the point `a` of the side `[0, 1]` to
the point `b * i` of the side `[0, i]`, which apart from its end points lies in the open
triangle, is a crosscut of the boundary of the triangle; it separates the broken line from `a`
through `0` to `b * i` from the broken line from `a` through `1` and `i` to `b * i`. -/
theorem isCut_sector {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    {β : Set ℂ} (hβ : Jordan.IsArc β a (b * I))
    (hβs : β ⊆ openSector ∪ {(a : ℂ), (b : ℂ) * I}) :
    Jordan.IsCut sectorBoundary (segment ℝ 0 (a : ℂ) ∪ segment ℝ 0 ((b : ℂ) * I))
      (segment ℝ (a : ℂ) 1 ∪ segment ℝ 1 I ∪ segment ℝ ((b : ℂ) * I) I) β a (b * I) := by
  have e1 : segment ℝ 0 (a : ℂ) = {z | z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ a} := by
    simpa using segment_ofReal_eq ha.le
  have e2 : segment ℝ 0 ((b : ℂ) * I) = {z | z.re = 0 ∧ 0 ≤ z.im ∧ z.im ≤ b} := by
    simpa using segment_ofReal_mul_I_eq hb.le
  have e3 : segment ℝ (a : ℂ) 1 = {z | z.im = 0 ∧ a ≤ z.re ∧ z.re ≤ 1} := by
    simpa using segment_ofReal_eq ha1.le
  have e4 : segment ℝ ((b : ℂ) * I) I = {z | z.re = 0 ∧ b ≤ z.im ∧ z.im ≤ 1} := by
    simpa using segment_ofReal_mul_I_eq hb1.le
  have hza : ∀ z : ℂ, z = a ↔ z.re = a ∧ z.im = 0 := fun z => by simp [Complex.ext_iff]
  have hzb : ∀ z : ℂ, z = b * I ↔ z.re = 0 ∧ z.im = b := fun z => by simp [Complex.ext_iff]
  have h0a : (0 : ℂ) ≠ a := (ofReal_ne_zero.2 ha.ne').symm
  have h0b : (0 : ℂ) ≠ b * I := (mul_ne_zero (ofReal_ne_zero.2 hb.ne') I_ne_zero).symm
  have ha1' : (a : ℂ) ≠ 1 := fun h => ha1.ne (by exact_mod_cast h)
  have h1I : (1 : ℂ) ≠ I := fun h => by simpa using congrArg Complex.im h
  have hbI : (b : ℂ) * I ≠ I := fun h => hb1.ne (by simpa using congrArg Complex.im h)
  refine ⟨isJordanCurve_sectorBoundary, ?_, ?_, ?_, ?_, hβ, ?_⟩
  · refine (Jordan.isArc_segment h0a).symm.union (Jordan.isArc_segment h0b) ?_
    rw [e1, e2]
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, Complex.ext_iff, zero_re,
      zero_im]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
      exact ⟨h4, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, h1.ge, by linarith⟩, h1, h2.ge, by linarith⟩
  · have hA : Jordan.IsArc (segment ℝ (a : ℂ) 1 ∪ segment ℝ 1 I) a I := by
      refine (Jordan.isArc_segment ha1').union (Jordan.isArc_segment h1I) ?_
      rw [e3, segment_one_I_eq]
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, Complex.ext_iff, one_re,
        one_im]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
        exact ⟨by linarith, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h2, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
    refine hA.union (Jordan.isArc_segment hbI).symm ?_
    rw [e3, segment_one_I_eq, e4]
    ext z
    simp only [mem_inter_iff, mem_union, mem_ofPred_eq, mem_singleton_iff, Complex.ext_iff,
      I_re, I_im]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩, h4, h5, h6⟩
      · exfalso
        linarith
      · exact ⟨h4, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr ⟨by linarith, by linarith, by linarith⟩, h1, by linarith, by linarith⟩
  · rw [sectorBoundary, e1, e2, e3, e4, segment_zero_one_eq, segment_one_I_eq, segment_zero_I_eq]
    ext z
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩))
      · exact Or.inl (Or.inl ⟨h1, h2, by linarith⟩)
      · exact Or.inr ⟨h1, h2, by linarith⟩
      · exact Or.inl (Or.inl ⟨h1, by linarith, h3⟩)
      · exact Or.inl (Or.inr ⟨h1, h2, h3⟩)
      · exact Or.inr ⟨h1, by linarith, h3⟩
    · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩)
      · rcases le_total z.re a with h | h
        · exact Or.inl (Or.inl ⟨h1, h2, h⟩)
        · exact Or.inr (Or.inl (Or.inl ⟨h1, h, h3⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨h1, h2, h3⟩))
      · rcases le_total z.im b with h | h
        · exact Or.inl (Or.inr ⟨h1, h2, h⟩)
        · exact Or.inr (Or.inr ⟨h1, h, h3⟩)
  · rw [e1, e2, e3, e4, segment_one_I_eq]
    ext z
    simp only [mem_inter_iff, mem_union, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, hza,
      hzb]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩, (⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩) | ⟨h4, h5, h6⟩⟩
      · exact Or.inl ⟨le_antisymm h3 h5, h1⟩
      · exfalso
        linarith
      · exfalso
        linarith
      · exfalso
        linarith
      · exfalso
        linarith
      · exact Or.inr ⟨h1, le_antisymm h3 h5⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl ⟨h2, by linarith, h1.le⟩, Or.inl (Or.inl ⟨h2, h1.ge, by linarith⟩)⟩
      · exact ⟨Or.inr ⟨h1, by linarith, h2.le⟩, Or.inr ⟨h1, h2.ge, by linarith⟩⟩
  · rw [inside_sectorBoundary]
    exact hβs

/-! ### Straightening a crosscut -/

/-- A segment of the plane is closed. -/
private theorem isClosed_segment (x y : ℂ) : IsClosed (segment ℝ x y) := by
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

/-- The radial profile through `(ρ, r)` and `(1, 1)` vanishes at `0`. -/
theorem radialProfile_zero {ρ r : ℝ} (hρ : 0 < ρ) :
    Jordan.radialProfile ρ r 1 0 = 0 := by
  rw [Jordan.radialProfile_of_le hρ.le, mul_zero]

/-- The radial profile through `(ρ, r)` and `(1, 1)` maps `[0, ρ]` into `[0, r]`. -/
theorem radialProfile_mapsTo_left {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) :
    MapsTo (Jordan.radialProfile ρ r 1) (Icc 0 ρ) (Icc 0 r) := by
  intro s hs
  rw [Jordan.radialProfile_of_le hs.2]
  refine ⟨by have := hs.1; positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hρ]
  exact mul_le_mul_of_nonneg_left hs.2 hr.le

/-- The radial profile through `(ρ, r)` and `(1, 1)` maps `[ρ, 1]` into `[r, 1]`. -/
theorem radialProfile_mapsTo_right {ρ r : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hr1 : r < 1) : MapsTo (Jordan.radialProfile ρ r 1) (Icc ρ 1) (Icc r 1) := by
  intro s hs
  have h1ρ : 0 < 1 - ρ := by linarith
  unfold Jordan.radialProfile
  split_ifs with h1 h2
  · have hsρ : s = ρ := le_antisymm h1 hs.1
    rw [hsρ, div_mul_cancel₀ _ hρ.ne']
    exact ⟨le_rfl, hr1.le⟩
  · have h0 : 0 ≤ (1 - r) / (1 - ρ) * (s - ρ) :=
      mul_nonneg (div_nonneg (by linarith) h1ρ.le) (by linarith [hs.1])
    have hle : (1 - r) / (1 - ρ) * (s - ρ) ≤ 1 - r := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h1ρ]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩
  · exact absurd hs.2 h2

/-- A map of the plane which on the real axis is given by a function `f` with inverse `g` maps
the segment `[c, d]` of the axis onto the segment `[c', d']` if `f` and `g` map the intervals
into each other. -/
private theorem image_segment_ofReal {h : ℂ → ℂ} {f g : ℝ → ℝ}
    (hh : ∀ z : ℂ, z.im = 0 → h z = (f z.re : ℝ)) {c d c' d' : ℝ} (hcd : c ≤ d) (hcd' : c' ≤ d')
    (hf : MapsTo f (Icc c d) (Icc c' d')) (hg : MapsTo g (Icc c' d') (Icc c d))
    (hfg : ∀ t, f (g t) = t) :
    h '' segment ℝ (c : ℂ) (d : ℂ) = segment ℝ (c' : ℂ) (d' : ℂ) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [segment_ofReal_eq hcd] at hz
    rw [hh z hz.1, segment_ofReal_eq hcd']
    exact ⟨Complex.ofReal_im _, by simpa using (hf ⟨hz.2.1, hz.2.2⟩).1,
      by simpa using (hf ⟨hz.2.1, hz.2.2⟩).2⟩
  · intro hw
    rw [segment_ofReal_eq hcd'] at hw
    have hgm := hg ⟨hw.2.1, hw.2.2⟩
    refine ⟨((g w.re : ℝ) : ℂ), (segment_ofReal_eq hcd).superset
      ⟨Complex.ofReal_im _, by simpa using hgm.1, by simpa using hgm.2⟩, ?_⟩
    rw [hh _ (Complex.ofReal_im _), Complex.ofReal_re, hfg]
    exact Complex.ext rfl (by simpa using hw.1.symm)

/-- A map of the plane which on the imaginary axis is given by a function `f` with inverse `g`
maps the segment `[c * i, d * i]` of the axis onto the segment `[c' * i, d' * i]` if `f` and `g`
map the intervals into each other. -/
private theorem image_segment_ofReal_mul_I {h : ℂ → ℂ} {f g : ℝ → ℝ}
    (hh : ∀ z : ℂ, z.re = 0 → h z = (f z.im : ℝ) * I) {c d c' d' : ℝ} (hcd : c ≤ d)
    (hcd' : c' ≤ d') (hf : MapsTo f (Icc c d) (Icc c' d')) (hg : MapsTo g (Icc c' d') (Icc c d))
    (hfg : ∀ t, f (g t) = t) :
    h '' segment ℝ ((c : ℂ) * I) ((d : ℂ) * I) = segment ℝ ((c' : ℂ) * I) ((d' : ℂ) * I) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [segment_ofReal_mul_I_eq hcd] at hz
    rw [hh z hz.1, segment_ofReal_mul_I_eq hcd']
    exact ⟨by simp, by simpa using (hf ⟨hz.2.1, hz.2.2⟩).1,
      by simpa using (hf ⟨hz.2.1, hz.2.2⟩).2⟩
  · intro hw
    rw [segment_ofReal_mul_I_eq hcd'] at hw
    have hgm := hg ⟨hw.2.1, hw.2.2⟩
    refine ⟨((g w.im : ℝ) : ℂ) * I, (segment_ofReal_mul_I_eq hcd).superset
      ⟨by simp, by simpa using hgm.1, by simpa using hgm.2⟩, ?_⟩
    rw [hh _ (by simp)]
    have him : (((g w.im : ℝ) : ℂ) * I).im = g w.im := by simp
    rw [him, hfg]
    exact Complex.ext (by simpa using hw.1.symm) (by simp)

/-- **Straightening a crosscut of the triangle.**  Let `β` be an arc in the triangle with corners
`0`, `1`, `i` from `a` to `b * i`, and `β'` one from `a'` to `b' * i`, each lying in the open
triangle apart from its end points.  There is a homeomorphism `H` of the closed triangle which
fixes the side from `1` to `i` pointwise, is piecewise linear on the sides `[0, 1]` and `[0, i]`
with `a ↦ a'` and `b * i ↦ b' * i`, and maps `β` onto `β'`. -/
theorem exists_homeomorph_sector {a b a' b' : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hb1 : b < 1) (ha' : 0 < a') (ha1' : a' < 1) (hb' : 0 < b') (hb1' : b' < 1) {β β' : Set ℂ}
    (hβ : Jordan.IsArc β a (b * I)) (hβs : β ⊆ openSector ∪ {(a : ℂ), (b : ℂ) * I})
    (hβ' : Jordan.IsArc β' a' (b' * I)) (hβs' : β' ⊆ openSector ∪ {(a' : ℂ), (b' : ℂ) * I}) :
    ∃ H : ℂ → ℂ, ContinuousOn H sector ∧ InjOn H sector ∧ H '' sector = sector ∧
      (∀ z ∈ sector, z.re + z.im = 1 → H z = z) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, H (r : ℂ) = (Jordan.radialProfile a a' 1 r : ℝ)) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, H ((r : ℂ) * I) = (Jordan.radialProfile b b' 1 r : ℝ) * I) ∧
      H '' β = β' := by
  classical
  -- the boundary map and its values on the three sides
  set h₀ : ℂ → ℂ := fun z => if z.im = 0 then ((Jordan.radialProfile a a' 1 z.re : ℝ) : ℂ)
    else if z.re = 0 then ((Jordan.radialProfile b b' 1 z.im : ℝ) : ℂ) * I else z with hh₀
  have hφa0 := radialProfile_zero (r := a') ha
  have hφb0 := radialProfile_zero (r := b') hb
  have hφa1 : Jordan.radialProfile a a' 1 1 = 1 := Jordan.radialProfile_of_ge ha1 le_rfl
  have hφb1 : Jordan.radialProfile b b' 1 1 = 1 := Jordan.radialProfile_of_ge hb1 le_rfl
  have hφaa : Jordan.radialProfile a a' 1 a = a' := by
    rw [Jordan.radialProfile_of_le le_rfl, div_mul_cancel₀ _ ha.ne']
  have hφbb : Jordan.radialProfile b b' 1 b = b' := by
    rw [Jordan.radialProfile_of_le le_rfl, div_mul_cancel₀ _ hb.ne']
  have hre : ∀ z : ℂ, z.im = 0 → h₀ z = (Jordan.radialProfile a a' 1 z.re : ℝ) :=
    fun z hz => if_pos hz
  have him : ∀ z : ℂ, z.re = 0 → h₀ z = (Jordan.radialProfile b b' 1 z.im : ℝ) * I := by
    intro z hz
    by_cases h : z.im = 0
    · rw [hre z h, hz, h, hφa0, hφb0]
      simp
    · simp only [hh₀, if_neg h, if_pos hz]
  have hid : ∀ z ∈ segment ℝ (1 : ℂ) I, h₀ z = z := by
    intro z hz
    rw [segment_one_I_eq] at hz
    by_cases h : z.im = 0
    · have hz1 : z.re = 1 := by linarith [hz.1]
      rw [hre z h, hz1, hφa1]
      exact Complex.ext (by simp [hz1]) (by simp [h])
    · by_cases h' : z.re = 0
      · have hz1 : z.im = 1 := by linarith [hz.1]
        rw [him z h', hz1, hφb1]
        exact Complex.ext (by simp [h']) (by simp [hz1])
      · simp only [hh₀, if_neg h, if_neg h']
  -- the three sides in coordinates
  have hs01 : ∀ {z : ℂ}, z ∈ segment ℝ (0 : ℂ) 1 ↔ z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1 := by
    intro z
    rw [segment_zero_one_eq, mem_ofPred_eq]
  have hs0I : ∀ {z : ℂ}, z ∈ segment ℝ (0 : ℂ) I ↔ z.re = 0 ∧ 0 ≤ z.im ∧ z.im ≤ 1 := by
    intro z
    rw [segment_zero_I_eq, mem_ofPred_eq]
  -- continuity
  have hc : ContinuousOn h₀ sectorBoundary := by
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_segment _ _) (isClosed_segment _ _)) ?_
      ((isClosed_segment _ _).union (isClosed_segment _ _)) (isClosed_segment _ _)
    · have hcont : Continuous fun z : ℂ => ((Jordan.radialProfile a a' 1 z.re : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp
          ((Jordan.continuous_radialProfile ha ha1).comp Complex.continuous_re)
      exact hcont.continuousOn.congr fun z hz => hre z (hs01.1 hz).1
    · exact continuousOn_id.congr hid
    · have hcont : Continuous fun z : ℂ => ((Jordan.radialProfile b b' 1 z.im : ℝ) : ℂ) * I :=
        (Complex.continuous_ofReal.comp
          ((Jordan.continuous_radialProfile hb hb1).comp Complex.continuous_im)).mul
          continuous_const
      exact hcont.continuousOn.congr fun z hz => him z (hs0I.1 hz).1
  -- injectivity: an inverse map
  have hinj : InjOn h₀ sectorBoundary := by
    refine Function.Injective.injOn (Function.LeftInverse.injective (g := fun w : ℂ =>
      if w.im = 0 then ((Jordan.radialProfile a' a 1 w.re : ℝ) : ℂ)
      else if w.re = 0 then ((Jordan.radialProfile b' b 1 w.im : ℝ) : ℂ) * I else w) fun z => ?_)
    by_cases h : z.im = 0
    · rw [hre z h]
      simp only [Complex.ofReal_im, if_true, Complex.ofReal_re]
      rw [Jordan.radialProfile_radialProfile ha ha1 ha' ha1']
      exact Complex.ext rfl (by simpa using h.symm)
    · by_cases h' : z.re = 0
      · have hne : Jordan.radialProfile b b' 1 z.im ≠ 0 := by
          intro h0
          apply h
          have := Jordan.radialProfile_radialProfile hb hb1 hb' hb1' z.im
          rw [h0, radialProfile_zero hb'] at this
          exact this.symm
        rw [him z h']
        have e1 : (((Jordan.radialProfile b b' 1 z.im : ℝ) : ℂ) * I).im =
            Jordan.radialProfile b b' 1 z.im := by simp
        have e2 : (((Jordan.radialProfile b b' 1 z.im : ℝ) : ℂ) * I).re = 0 := by simp
        simp only [e1, e2, if_neg hne, if_true]
        rw [Jordan.radialProfile_radialProfile hb hb1 hb' hb1']
        exact Complex.ext (by simpa using h'.symm) (by simp)
      · simp only [hh₀, if_neg h, if_neg h']
  -- the images of the two parts of the boundary
  have hfa := Jordan.radialProfile_radialProfile ha' ha1' ha ha1
  have hfb := Jordan.radialProfile_radialProfile hb' hb1' hb hb1
  have h₁ : h₀ '' (segment ℝ 0 (a : ℂ) ∪ segment ℝ 0 ((b : ℂ) * I)) =
      segment ℝ 0 (a' : ℂ) ∪ segment ℝ 0 ((b' : ℂ) * I) := by
    rw [image_union]
    congr 1
    · have := image_segment_ofReal hre ha.le ha'.le (radialProfile_mapsTo_left ha ha')
        (radialProfile_mapsTo_left ha' ha) hfa
      simpa using this
    · have := image_segment_ofReal_mul_I him hb.le hb'.le
        (radialProfile_mapsTo_left hb hb') (radialProfile_mapsTo_left hb' hb) hfb
      simpa using this
  have h₂ : h₀ '' (segment ℝ (a : ℂ) 1 ∪ segment ℝ 1 I ∪ segment ℝ ((b : ℂ) * I) I) =
      segment ℝ (a' : ℂ) 1 ∪ segment ℝ 1 I ∪ segment ℝ ((b' : ℂ) * I) I := by
    rw [image_union, image_union]
    congr 1
    · congr 1
      · have := image_segment_ofReal hre ha1.le ha1'.le
          (radialProfile_mapsTo_right ha ha1 ha1')
          (radialProfile_mapsTo_right ha' ha1' ha1) hfa
        simpa using this
      · exact (image_congr hid).trans (image_id _)
    · have := image_segment_ofReal_mul_I him hb1.le hb1'.le
        (radialProfile_mapsTo_right hb hb1 hb1')
        (radialProfile_mapsTo_right hb' hb1' hb1) hfb
      simpa using this
  have hp : h₀ (a : ℂ) = (a' : ℂ) := by
    rw [hre _ (Complex.ofReal_im a), Complex.ofReal_re, hφaa]
  have hq : h₀ ((b : ℂ) * I) = (b' : ℂ) * I := by
    rw [him _ (by simp)]
    have : ((b : ℂ) * I).im = b := by simp
    rw [this, hφbb]
  -- the Schoenflies theorem with a crosscut
  obtain ⟨H, hHc, hHi, hHim, hHeq, hHβ⟩ :=
    (isCut_sector ha ha1 hb hb1 hβ hβs).exists_homeomorph_cell
      (isCut_sector ha' ha1' hb' hb1' hβ' hβs') hc hinj h₁ h₂ hp hq
  rw [cell_sectorBoundary] at hHc hHi hHim
  refine ⟨H, hHc, hHi, hHim, fun z hz hz1 => ?_, fun r hr => ?_, fun r hr => ?_, hHβ⟩
  · have hzs : z ∈ segment ℝ (1 : ℂ) I := segment_one_I_eq.superset ⟨hz1, hz.1, hz.2.1⟩
    rw [hHeq (Or.inl (Or.inr hzs)), hid z hzs]
  · have hrs : (r : ℂ) ∈ segment ℝ (0 : ℂ) 1 :=
      hs01.2 ⟨Complex.ofReal_im r, by simpa using hr.1, by simpa using hr.2⟩
    rw [hHeq (Or.inl (Or.inl hrs)), hre _ (Complex.ofReal_im r), Complex.ofReal_re]
  · have hrs : (r : ℂ) * I ∈ segment ℝ (0 : ℂ) I :=
      hs0I.2 ⟨by simp, by simpa using hr.1, by simpa using hr.2⟩
    rw [hHeq (Or.inr hrs), him _ (by simp)]
    have : ((r : ℂ) * I).im = r := by simp
    rw [this]

end MarkedSurface
