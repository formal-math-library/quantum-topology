/-
A one-sided collar of an arc of a Jordan curve, pinched along a closed set.
-/
import Canon.Lemmas.MarkedSurface.TriangleSector

/-!
# A pinched strip along an arc of a Jordan curve

Let `α ∪ Γ` be a Jordan curve made of two arcs from `a` to `b`, and let `K` be a closed set that
meets `α` only in a closed subset `Z` of `α` containing `a` and `b`.  Then `α` can be pushed into
the Jordan domain, keeping `Z` fixed, to an arc `α'` such that the closed strip between `α` and
`α'` meets `K` only in `Z`.

The Schoenflies theorem moves the closed Jordan domain onto the triangle with corners `0`, `1`,
`i`, the arc `α` onto the side `[0, 1]`.  There the arc `α'` is the graph of half the distance
to the image of `K ∪ Γ ∪ Z`, and the strip is the part of the triangle below the graph.

* `MarkedSurface.exists_homeomorph_cell_sector`: the chart onto the triangle.
* `MarkedSurface.exists_strip_sector`: the strip in the triangle.
* `MarkedSurface.exists_strip`: the strip in the Jordan domain.
-/

open Set Topology Metric Complex

namespace MarkedSurface

/-! ### The chart onto the triangle -/

/-- The broken line from `0` through `i` to `1` is an arc. -/
theorem isArc_segment_zero_I_union_segment_one_I :
    Jordan.IsArc (segment ℝ (0 : ℂ) I ∪ segment ℝ 1 I) 0 1 := by
  have h1I : (1 : ℂ) ≠ I := fun h => by simpa using congrArg Complex.im h
  refine (Jordan.isArc_segment I_ne_zero.symm).union (Jordan.isArc_segment h1I).symm ?_
  rw [segment_zero_I_eq, segment_one_I_eq]
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, Complex.ext_iff, I_re, I_im]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

/-- The side `[0, 1]` of the triangle meets the two other sides in the corners `0` and `1`. -/
theorem segment_zero_one_inter_sides :
    segment ℝ (0 : ℂ) 1 ∩ (segment ℝ 0 I ∪ segment ℝ 1 I) = {0, 1} := by
  rw [segment_zero_one_eq, segment_zero_I_eq, segment_one_I_eq]
  ext z
  simp only [mem_inter_iff, mem_union, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
    Complex.ext_iff, zero_re, zero_im, one_re, one_im]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩⟩
    · exact Or.inl ⟨h4, h1⟩
    · exact Or.inr ⟨by linarith, h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨h2, h1.ge, by linarith⟩, Or.inl ⟨h1, h2.ge, by linarith⟩⟩
    · exact ⟨⟨h2, by linarith, h1.le⟩, Or.inr ⟨by linarith, by linarith, h2.ge⟩⟩

/-- **The chart of a Jordan domain onto the triangle.**  For a Jordan curve made of two arcs
`α`, `Γ` from `a` to `b` there is a homeomorphism `Φ` of its closed Jordan domain onto the closed
triangle with corners `0`, `1`, `i` that maps `α` onto the side `[0, 1]`, with `a ↦ 0` and
`b ↦ 1`, the arc `Γ` onto the two other sides, and the Jordan domain onto the open triangle. -/
theorem exists_homeomorph_cell_sector {α Γ : Set ℂ} {a b : ℂ} (hα : Jordan.IsArc α a b)
    (hΓ : Jordan.IsArc Γ a b) (hαΓ : α ∩ Γ = {a, b}) :
    ∃ Φ : ℂ → ℂ, ContinuousOn Φ (Jordan.cell (α ∪ Γ)) ∧ InjOn Φ (Jordan.cell (α ∪ Γ)) ∧
      Φ '' Jordan.cell (α ∪ Γ) = sector ∧ Φ '' α = segment ℝ 0 1 ∧
      Φ '' Γ = segment ℝ 0 I ∪ segment ℝ 1 I ∧ Φ a = 0 ∧ Φ b = 1 ∧
      Φ '' Jordan.inside (α ∪ Γ) = openSector := by
  classical
  obtain ⟨f, hfc, hfi, hfim, hfa, hfb⟩ :=
    hα.exists_map (Jordan.isArc_segment (zero_ne_one (α := ℂ)))
  obtain ⟨g, hgc, hgi, hgim, hga, hgb⟩ := hΓ.exists_map isArc_segment_zero_I_union_segment_one_I
  -- the boundary map
  set h₀ : ℂ → ℂ := fun z => if z ∈ α then f z else g z with hh₀
  have hα₀ : EqOn h₀ f α := fun z hz => if_pos hz
  have hΓ₀ : EqOn h₀ g Γ := by
    intro z hz
    by_cases h : z ∈ α
    · have hzab : z ∈ ({a, b} : Set ℂ) := hαΓ ▸ ⟨h, hz⟩
      rcases hzab with rfl | rfl
      · simp only [hh₀, if_pos h, hfa, hga]
      · simp only [hh₀, if_pos h, hfb, hgb]
    · simp only [hh₀, if_neg h]
  have hc : ContinuousOn h₀ (α ∪ Γ) :=
    (hfc.congr hα₀).union_of_isClosed (hgc.congr hΓ₀) hα.isCompact.isClosed
      hΓ.isCompact.isClosed
  have himα : h₀ '' α = segment ℝ 0 1 := (image_congr hα₀).trans hfim
  have himΓ : h₀ '' Γ = segment ℝ 0 I ∪ segment ℝ 1 I := (image_congr hΓ₀).trans hgim
  have hinj : InjOn h₀ (α ∪ Γ) := by
    have key : ∀ x ∈ α, ∀ y ∈ Γ, h₀ x = h₀ y → x = y := by
      intro x hx y hy hxy
      have hmem : h₀ x ∈ segment ℝ (0 : ℂ) 1 ∩ (segment ℝ 0 I ∪ segment ℝ 1 I) :=
        ⟨himα ▸ mem_image_of_mem h₀ hx, by rw [hxy, ← himΓ]; exact mem_image_of_mem h₀ hy⟩
      rw [segment_zero_one_inter_sides] at hmem
      rcases hmem with h | h
      · have hxa : x = a := hfi hx hα.left_mem (by rw [← hα₀ hx, h, hfa])
        have hya : y = a := hgi hy hΓ.left_mem (by rw [← hΓ₀ hy, ← hxy, h, hga])
        rw [hxa, hya]
      · have hxb : x = b := hfi hx hα.right_mem (by rw [← hα₀ hx, h, hfb])
        have hyb : y = b := hgi hy hΓ.right_mem (by rw [← hΓ₀ hy, ← hxy, h, hgb])
        rw [hxb, hyb]
    rintro x (hx | hx) y (hy | hy) hxy
    · exact hfi hx hy (by rw [← hα₀ hx, ← hα₀ hy, hxy])
    · exact key x hx y hy hxy
    · exact (key y hy x hx hxy.symm).symm
    · exact hgi hx hy (by rw [← hΓ₀ hx, ← hΓ₀ hy, hxy])
  have himg : h₀ '' (α ∪ Γ) = sectorBoundary := by
    rw [image_union, himα, himΓ, sectorBoundary, union_assoc, union_comm (segment ℝ (0 : ℂ) I)]
  -- the Schoenflies theorem
  obtain ⟨Φ, hΦc, hΦi, hΦim, hΦeq⟩ :=
    Jordan.exists_homeomorph_cell (hα.isJordanCurve_union hΓ.symm hαΓ)
      isJordanCurve_sectorBoundary hc hinj himg
  rw [cell_sectorBoundary] at hΦim
  have hJ : Φ '' (α ∪ Γ) = sectorBoundary := (image_congr hΦeq).trans himg
  refine ⟨Φ, hΦc, hΦi, hΦim, (image_congr fun z hz => hΦeq (Or.inl hz)).trans himα,
    (image_congr fun z hz => hΦeq (Or.inr hz)).trans himΓ, ?_, ?_, Subset.antisymm ?_ ?_⟩
  · rw [hΦeq (Or.inl hα.left_mem), hα₀ hα.left_mem, hfa]
  · rw [hΦeq (Or.inl hα.right_mem), hα₀ hα.right_mem, hfb]
  · rintro _ ⟨x, hx, rfl⟩
    have hxs : Φ x ∈ sector := hΦim ▸ mem_image_of_mem Φ (Jordan.inside_subset_cell _ hx)
    by_contra hxo
    have hxb : Φ x ∈ sectorBoundary := mem_sectorBoundary_of_notMem_openSector hxs hxo
    rw [← hJ] at hxb
    obtain ⟨y, hy, hyx⟩ := hxb
    have hyx' : y = x := hΦi (Jordan.subset_cell _ hy) (Jordan.inside_subset_cell _ hx) hyx
    exact (Jordan.disjoint_inside (α ∪ Γ)).le_bot ⟨hx, hyx' ▸ hy⟩
  · intro w hw
    have hws : w ∈ Φ '' Jordan.cell (α ∪ Γ) := hΦim ▸ openSector_subset_sector hw
    obtain ⟨x, hx, rfl⟩ := hws
    rcases hx with hx | hx
    · exact mem_image_of_mem Φ hx
    · exfalso
      have hxb : Φ x ∈ sectorBoundary := hJ ▸ mem_image_of_mem Φ hx
      rw [← inside_sectorBoundary] at hw
      exact (Jordan.disjoint_inside sectorBoundary).le_bot ⟨hw, hxb⟩

/-! ### The strip in the triangle -/

/-- The distance from a point of the plane to its projection to the real axis. -/
theorem dist_ofReal_re (z : ℂ) : dist (z.re : ℂ) z = |z.im| := by
  rw [Complex.dist_eq_re_im]
  simp [Real.sqrt_sq_eq_abs]

/-- **The strip in the triangle.**  Let `C` be a closed set that contains the two sides
`[0, i]` and `[1, i]` of the triangle with corners `0`, `1`, `i`.  The graph `A` over the side
`[0, 1]` of half the distance to `C` is an arc from `0` to `1` through the open triangle and
the points of `C` on the side `[0, 1]`; the part `R` of the triangle below the graph meets `C`
only on that side, and the rest of the triangle is connected and contains the two other sides
without the corners `0` and `1`. -/
theorem exists_strip_sector {C : Set ℂ} (hC : IsClosed C)
    (hΓC : segment ℝ (0 : ℂ) I ∪ segment ℝ 1 I ⊆ C) :
    ∃ A R : Set ℂ, Jordan.IsArc A 0 1 ∧ C ∩ segment ℝ 0 1 ⊆ A ∧
      A ⊆ openSector ∪ C ∩ segment ℝ 0 1 ∧ IsClosed R ∧ segment ℝ 0 1 ∪ A ⊆ R ∧ R ⊆ sector ∧
      IsPreconnected (sector \ R) ∧
      (segment ℝ (0 : ℂ) I ∪ segment ℝ 1 I) \ {0, 1} ⊆ sector \ R ∧
      C ∩ R ⊆ segment ℝ 0 1 := by
  -- the height of the strip
  set ε : ℝ → ℝ := fun t => infDist (t : ℂ) C / 2 with hε
  have h0C : (0 : ℂ) ∈ C := hΓC (Or.inl (left_mem_segment ℝ 0 I))
  have h1C : (1 : ℂ) ∈ C := hΓC (Or.inr (left_mem_segment ℝ 1 I))
  have hCne : C.Nonempty := ⟨0, h0C⟩
  have hεc : Continuous ε :=
    ((continuous_infDist_pt C).comp continuous_ofReal).div_const 2
  have hε0 : ∀ t, 0 ≤ ε t := fun t => div_nonneg infDist_nonneg zero_le_two
  have hεle : ∀ t : ℝ, ∀ w ∈ C, ε t ≤ dist (t : ℂ) w / 2 := fun t w hw =>
    div_le_div_of_nonneg_right (infDist_le_dist_of_mem hw) zero_le_two
  have hεim : ∀ z ∈ C, ε z.re ≤ |z.im| / 2 := fun z hz => by
    simpa [dist_ofReal_re] using hεle z.re z hz
  have hεt : ∀ t : ℝ, ε t ≤ |t| / 2 := fun t => by
    simpa using hεle t 0 h0C
  have hε1 : ∀ t : ℝ, ε t ≤ |t - 1| / 2 := fun t => by
    have h := hεle t 1 h1C
    rwa [← ofReal_one, Complex.dist_eq, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  -- the graph
  set γ : ℝ → ℂ := fun t => (t : ℂ) + (ε t : ℂ) * I with hγ
  have hγre : ∀ t, (γ t).re = t := fun t => by simp [hγ]
  have hγim : ∀ t, (γ t).im = ε t := fun t => by simp [hγ]
  have hγc : Continuous γ :=
    continuous_ofReal.add ((continuous_ofReal.comp hεc).mul continuous_const)
  have hγ0 : γ 0 = 0 := by
    have h : ε 0 = 0 := le_antisymm (by simpa using hεt 0) (hε0 0)
    simp [hγ, h]
  have hγ1 : γ 1 = 1 := by
    have h : ε 1 = 0 := le_antisymm (by simpa using hε1 1) (hε0 1)
    simp [hγ, h]
  have hγs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ sector := by
    intro t ht
    refine ⟨by rw [hγre]; exact ht.1, by rw [hγim]; exact hε0 t, ?_⟩
    rw [hγre, hγim]
    have h := hε1 t
    rw [abs_of_nonpos (by linarith [ht.2])] at h
    linarith [ht.2]
  refine ⟨γ '' Icc 0 1, {z | z ∈ sector ∧ z.im ≤ ε z.re},
    ⟨γ, hγc.continuousOn, ?_, rfl, hγ0, hγ1⟩, ?_, ?_, ?_, ?_, fun z hz => hz.1, ?_, ?_, ?_⟩
  · intro s _ t _ hst
    simpa [hγre] using congrArg Complex.re hst
  · -- the points of `C` on the side `[0, 1]` lie on the graph
    rintro z ⟨hzC, hz⟩
    rw [segment_zero_one_eq] at hz
    have hzre : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [hz.1])
    have hεz : ε z.re = 0 := by
      have h := hεim z hzC
      rw [hz.1, abs_zero, zero_div] at h
      exact le_antisymm h (hε0 _)
    refine ⟨z.re, ⟨hz.2.1, hz.2.2⟩, ?_⟩
    simp only [hγ, hεz, ofReal_zero, zero_mul, add_zero, hzre]
  · -- the graph runs through the open triangle and these points
    rintro _ ⟨t, ht, rfl⟩
    rcases (hε0 t).eq_or_lt with h | h
    · right
      have htC : (t : ℂ) ∈ C := by
        refine (hC.mem_iff_infDist_zero hCne).2 ?_
        have h' : infDist (t : ℂ) C / 2 = 0 := h.symm
        linarith
      have hγt : γ t = t := by simp [hγ, ← h]
      rw [hγt]
      exact ⟨htC, segment_zero_one_eq.superset
        ⟨ofReal_im t, by simpa using ht.1, by simpa using ht.2⟩⟩
    · left
      have h0 : 0 < t := by
        refine lt_of_le_of_ne ht.1 fun h' => ?_
        have h'' := hεt t
        rw [← h', abs_zero, zero_div] at h''
        rw [← h'] at h
        linarith
      have h1 : t < 1 := by
        refine lt_of_le_of_ne ht.2 fun h' => ?_
        have h'' := hε1 t
        rw [h', sub_self, abs_zero, zero_div] at h''
        rw [h'] at h
        linarith
      refine ⟨by rw [hγre]; exact h0, by rw [hγim]; exact h, ?_⟩
      rw [hγre, hγim]
      have h'' := hε1 t
      rw [abs_of_neg (by linarith)] at h''
      linarith
  · exact isClosed_sector.inter (isClosed_le continuous_im (hεc.comp continuous_re))
  · rintro z (hz | ⟨t, ht, rfl⟩)
    · rw [segment_zero_one_eq] at hz
      exact ⟨⟨hz.2.1, hz.1.ge, by linarith [hz.2.2, hz.1]⟩, by rw [hz.1]; exact hε0 _⟩
    · exact ⟨hγs t ht, by rw [hγim, hγre]⟩
  · -- every point above the graph is joined to `i` by a vertical segment and a part of the
    -- side from `1` to `i`
    refine isPreconnected_of_forall I fun y hy => ?_
    obtain ⟨hys, hyR⟩ := hy
    have hyR' : ε y.re < y.im := by
      by_contra h
      exact hyR ⟨hys, not_lt.1 h⟩
    set v : ℝ → ℂ := fun s => (y.re : ℂ) + (s : ℂ) * I with hv
    set d : ℝ → ℂ := fun t => (t : ℂ) + ((1 - t : ℝ) : ℂ) * I with hd
    have hvc : Continuous v := continuous_const.add (continuous_ofReal.mul continuous_const)
    have hdc : Continuous d := continuous_ofReal.add
      ((continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const)
    refine ⟨v '' Icc y.im (1 - y.re) ∪ d '' Icc 0 y.re, ?_, ?_, ?_, ?_⟩
    · rintro _ (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
      · have hre : (v s).re = y.re := by simp [hv]
        have him : (v s).im = s := by simp [hv]
        refine ⟨⟨by rw [hre]; exact hys.1, by rw [him]; linarith [hys.2.1, hs.1],
          by rw [hre, him]; linarith [hs.2]⟩, fun h => ?_⟩
        have h2 := h.2
        rw [hre, him] at h2
        linarith [hs.1]
      · have hre : (d t).re = t := by simp [hd]
        have him : (d t).im = 1 - t := by simp [hd]
        have ht1 : t < 1 := by linarith [ht.2, hε0 y.re, hys.2.2]
        refine ⟨⟨by rw [hre]; exact ht.1, by rw [him]; linarith,
          by rw [hre, him]; linarith⟩, fun h => ?_⟩
        have h2 := h.2
        rw [hre, him] at h2
        have h3 := hε1 t
        rw [abs_of_neg (by linarith)] at h3
        linarith
    · exact Or.inr ⟨0, ⟨le_rfl, hys.1⟩, by simp [hd]⟩
    · exact Or.inl ⟨y.im, ⟨le_rfl, by linarith [hys.2.2]⟩, by simp [hv]⟩
    · refine IsPreconnected.union (v (1 - y.re)) ?_ ?_
        (isPreconnected_Icc.image v hvc.continuousOn) (isPreconnected_Icc.image d hdc.continuousOn)
      · exact ⟨1 - y.re, ⟨by linarith [hys.2.2], le_rfl⟩, rfl⟩
      · exact ⟨y.re, ⟨hys.1, le_rfl⟩, by simp [hv, hd]⟩
  · -- the two other sides lie above the graph
    rintro z ⟨hz, hz01⟩
    have hzC := hΓC hz
    have hzs : z ∈ sector ∧ 0 < z.im := by
      simp only [mem_insert_iff, mem_singleton_iff, Complex.ext_iff, zero_re, zero_im, one_re,
        one_im, not_or, not_and] at hz01
      rw [segment_zero_I_eq, segment_one_I_eq] at hz
      rcases hz with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact ⟨⟨h1.ge, h2, by linarith⟩, lt_of_le_of_ne h2 (Ne.symm (hz01.1 h1))⟩
      · refine ⟨⟨h2, h3, h1.le⟩, lt_of_le_of_ne h3 fun h => hz01.2 (by linarith) h.symm⟩
    refine ⟨hzs.1, fun hzR => ?_⟩
    have h := hεim z hzC
    rw [abs_of_pos hzs.2] at h
    linarith [hzR.2, hzs.2]
  · -- a point of `C` below the graph lies on the side `[0, 1]`
    rintro z ⟨hzC, hzs, hzR⟩
    have h := hεim z hzC
    rw [abs_of_nonneg hzs.2.1] at h
    have him : z.im = 0 := le_antisymm (by linarith) hzs.2.1
    exact segment_zero_one_eq.superset ⟨him, hzs.1, by linarith [hzs.2.2]⟩

/-! ### The strip in a Jordan domain -/

/-- **A one-sided collar, pinched along a closed set.**  Let `α ∪ Γ` be a Jordan curve made of
two arcs from `a` to `b`, and let the closed set `K` meet `α` only in the closed subset `Z` of
`α`, which contains `a` and `b`.  Then there are an arc `α'` from `a` to `b` through the Jordan
domain and `Z`, and a closed set `R` (the strip between `α` and `α'`) that contains `α ∪ α'` and
meets `K` only in `Z`, whose complement in the closed Jordan domain is connected and contains
`Γ` without its end points. -/
theorem exists_strip {K α Γ Z : Set ℂ} {a b : ℂ} (hK : IsClosed K)
    (hα : Jordan.IsArc α a b) (hΓ : Jordan.IsArc Γ a b) (hαΓ : α ∩ Γ = {a, b})
    (hZ : IsClosed Z) (hZα : Z ⊆ α) (haZ : a ∈ Z) (hbZ : b ∈ Z) (hKα : K ∩ α ⊆ Z) :
    ∃ α' R : Set ℂ, Jordan.IsArc α' a b ∧ Z ⊆ α' ∧ α' ⊆ Jordan.inside (α ∪ Γ) ∪ Z ∧
      IsClosed R ∧ α ∪ α' ⊆ R ∧ R ⊆ Jordan.cell (α ∪ Γ) ∧
      IsPreconnected (Jordan.cell (α ∪ Γ) \ R) ∧ Γ \ {a, b} ⊆ Jordan.cell (α ∪ Γ) \ R ∧
      K ∩ R ⊆ Z := by
  obtain ⟨Φ, hΦc, hΦi, hΦim, hΦα, hΦΓ, hΦa, hΦb, hΦin⟩ :=
    exists_homeomorph_cell_sector hα hΓ hαΓ
  have hcell : IsCompact (Jordan.cell (α ∪ Γ)) :=
    (hα.isJordanCurve_union hΓ.symm hαΓ).isCompact_cell
  have hsec : IsCompact sector := hΦim ▸ hcell.image_of_continuousOn hΦc
  have hαc : α ⊆ Jordan.cell (α ∪ Γ) := subset_union_left.trans (Jordan.subset_cell _)
  have hΓc : Γ ⊆ Jordan.cell (α ∪ Γ) := subset_union_right.trans (Jordan.subset_cell _)
  -- the inverse chart
  set Ψ : ℂ → ℂ := Function.invFunOn Φ (Jordan.cell (α ∪ Γ)) with hΨ
  have hΨc : ContinuousOn Ψ sector := hΦim ▸ Jordan.continuousOn_invFunOn hcell hΦc hΦi
  have hΨΦ : ∀ x ∈ Jordan.cell (α ∪ Γ), Ψ (Φ x) = x := fun x hx => hΦi.leftInvOn_invFunOn hx
  have hΨm : ∀ w ∈ sector, Ψ w ∈ Jordan.cell (α ∪ Γ) := fun w hw =>
    Function.invFunOn_mem (hΦim ▸ hw : w ∈ Φ '' Jordan.cell (α ∪ Γ))
  have hΦΨ : ∀ w ∈ sector, Φ (Ψ w) = w := fun w hw =>
    Function.invFunOn_eq (hΦim ▸ hw : w ∈ Φ '' Jordan.cell (α ∪ Γ))
  have hΨi : InjOn Ψ sector := fun w hw w' hw' h => by rw [← hΦΨ w hw, ← hΦΨ w' hw', h]
  have hΨ0 : Ψ 0 = a := by rw [← hΦa]; exact hΨΦ a (hαc hα.left_mem)
  have hΨ1 : Ψ 1 = b := by rw [← hΦb]; exact hΨΦ b (hαc hα.right_mem)
  -- the closed set to be avoided, in the triangle
  set C : Set ℂ := Φ '' (K ∩ Jordan.cell (α ∪ Γ) ∪ Γ ∪ Z) with hC
  have hCc : IsClosed C := by
    have h1 : IsCompact (K ∩ Jordan.cell (α ∪ Γ) ∪ Γ ∪ Z) :=
      ((hcell.inter_left hK).union hΓ.isCompact).union (hα.isCompact.of_isClosed_subset hZ hZα)
    refine (h1.image_of_continuousOn (hΦc.mono ?_)).isClosed
    exact union_subset (union_subset inter_subset_right hΓc) (hZα.trans hαc)
  have hΓC : segment ℝ (0 : ℂ) I ∪ segment ℝ 1 I ⊆ C := by
    rw [← hΦΓ]
    exact image_mono (subset_union_right.trans subset_union_left)
  -- a point of the domain that the chart maps into `C` and to the side `[0, 1]` lies in `Z`
  have hCα : ∀ x ∈ Jordan.cell (α ∪ Γ), Φ x ∈ C → Φ x ∈ segment ℝ (0 : ℂ) 1 → x ∈ Z := by
    intro x hx hxC hxs
    have hxα : x ∈ α := by
      rw [← hΦα] at hxs
      obtain ⟨y, hy, hyx⟩ := hxs
      rw [← hΦi (hαc hy) hx hyx]
      exact hy
    obtain ⟨y, hy, hyx⟩ := hxC
    have hyc : y ∈ Jordan.cell (α ∪ Γ) := by
      rcases hy with (hy | hy) | hy
      · exact hy.2
      · exact hΓc hy
      · exact hαc (hZα hy)
    have hyx' : y = x := hΦi hyc hx hyx
    subst hyx'
    rcases hy with (hy | hy) | hy
    · exact hKα ⟨hy.1, hxα⟩
    · have hyab : y ∈ ({a, b} : Set ℂ) := hαΓ ▸ ⟨hxα, hy⟩
      rcases hyab with rfl | rfl
      · exact haZ
      · exact hbZ
    · exact hy
  obtain ⟨A, R, hA, hCA, hAs, hRc, hAR, hRs, hpre, hsides, hCR⟩ := exists_strip_sector hCc hΓC
  have hAsec : A ⊆ sector := (subset_union_right.trans hAR).trans hRs
  refine ⟨Ψ '' A, Ψ '' R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hA.image (hΨc.mono hAsec) (hΨi.mono hAsec)
    rwa [hΨ0, hΨ1] at h
  · intro z hz
    exact ⟨Φ z, hCA ⟨mem_image_of_mem Φ (Or.inr hz), hΦα ▸ mem_image_of_mem Φ (hZα hz)⟩,
      hΨΦ z (hαc (hZα hz))⟩
  · rintro _ ⟨w, hw, rfl⟩
    rcases hAs hw with h | ⟨hwC, hws⟩
    · left
      rw [← hΦin] at h
      obtain ⟨x, hx, rfl⟩ := h
      rw [hΨΦ x (Jordan.inside_subset_cell _ hx)]
      exact hx
    · right
      have hwsec := hAsec hw
      exact hCα (Ψ w) (hΨm w hwsec) (by rw [hΦΨ w hwsec]; exact hwC)
        (by rw [hΦΨ w hwsec]; exact hws)
  · exact ((hsec.of_isClosed_subset hRc hRs).image_of_continuousOn (hΨc.mono hRs)).isClosed
  · rintro x (hx | ⟨w, hw, rfl⟩)
    · exact ⟨Φ x, hAR (Or.inl (hΦα ▸ mem_image_of_mem Φ hx)), hΨΦ x (hαc hx)⟩
    · exact ⟨w, hAR (Or.inr hw), rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hΨm w (hRs hw)
  · have heq : Jordan.cell (α ∪ Γ) \ Ψ '' R = Ψ '' (sector \ R) := by
      ext x
      constructor
      · rintro ⟨hx, hxR⟩
        have hΦx : Φ x ∈ sector := hΦim ▸ mem_image_of_mem Φ hx
        exact ⟨Φ x, ⟨hΦx, fun h => hxR ⟨Φ x, h, hΨΦ x hx⟩⟩, hΨΦ x hx⟩
      · rintro ⟨w, ⟨hw, hwR⟩, rfl⟩
        refine ⟨hΨm w hw, ?_⟩
        rintro ⟨w', hw', h⟩
        exact hwR (hΨi (hRs hw') hw h ▸ hw')
    rw [heq]
    exact hpre.image Ψ (hΨc.mono sdiff_subset)
  · rintro x ⟨hx, hxab⟩
    refine ⟨hΓc hx, ?_⟩
    rintro ⟨w, hw, hwx⟩
    have hΦx : Φ x = w := by rw [← hwx, hΦΨ w (hRs hw)]
    have hmem : Φ x ∈ (segment ℝ (0 : ℂ) I ∪ segment ℝ 1 I) \ {0, 1} := by
      refine ⟨hΦΓ ▸ mem_image_of_mem Φ hx, ?_⟩
      rintro (h | h)
      · exact hxab (Or.inl (hΦi (hΓc hx) (hαc hα.left_mem) (by rw [h, hΦa])))
      · exact hxab (Or.inr (hΦi (hΓc hx) (hαc hα.right_mem) (by rw [h, hΦb])))
    exact (hsides hmem).2 (hΦx ▸ hw)
  · rintro _ ⟨hxK, w, hw, rfl⟩
    have hws := hRs hw
    have hwC : w ∈ C := ⟨Ψ w, Or.inl (Or.inl ⟨hxK, hΨm w hws⟩), hΦΨ w hws⟩
    exact hCα (Ψ w) (hΨm w hws) (by rw [hΦΨ w hws]; exact hwC)
      (by rw [hΦΨ w hws]; exact hCR ⟨hwC, hw⟩)

end MarkedSurface
