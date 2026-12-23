/-
Corner charts of the total space of a bundle of intervals over a surface.
-/
import Canon.Lemmas.Skein.Relative.Rails.Defs
import Canon.Lemmas.Manifold.IBundleBoundary
import Canon.Lemmas.Manifold.IntervalBundle
import Canon.Lemmas.Manifold.MobiusBand
import Canon.Lemmas.Manifold.BoundaryLevelSet

/-!
# Corner charts of a bundle of intervals over a surface

Let `p : W → F` and `s : F → W` form a smooth bundle of intervals with zero section over a
surface `F` with boundary (`Manifold.IsIBundleWithZeroSection`).  Near each of its points the
total space `W` looks like the corner region `x ≥ 0`, `y ≥ 0` of `ℝ³`: the coordinates are the
two coordinates `(x, z)` of the base point in a chart of the surface, whose boundary is `x = 0`,
and the level `y` in a local trivialisation, read from the nearer end of the fibre.  This file
constructs these corner charts (`Skein.IsCornerBoxChart`).

## Main results

* `Skein.exists_isCornerBoxChart_of_trivialization`: the corner chart given by a smooth local
  trivialisation, at a point which is not at the level `1`.
* `Skein.exists_isCornerBoxChart`: every point of the total space has arbitrarily small
  neighbourhoods which are domains of corner charts.
* `Skein.exists_isCornerBoxChart_zeroSection`: at a point of the zero section over the boundary
  of the surface, the corner chart can be chosen so that the zero section over the boundary is
  the line `x = 0`, `y = 1 / 2`.
* `Skein.exists_isCornerBoxChart_zeroSection_extChartAt`: the same chart, with the coordinates
  of the points of the zero section: the height `1 / 2` and the coordinates of the base point in
  the chart of the surface.
* `Skein.exists_isCornerBoxChart_zeroSection_level`: the same chart, in which moreover the
  points at the height `1 / 2` are the points of the zero section.
-/

open scoped Manifold ContDiff Topology
open Set Bundle

noncomputable section

namespace Skein

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W}

/-- The open box is open. -/
theorem isOpen_openBox (a b : ℝ × ℝ × ℝ) : IsOpen (openBox a b) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

/-- Every neighbourhood of a point of `ℝ × ℝ × ℝ` contains an open box around the point. -/
theorem exists_openBox_subset {q₀ : ℝ × ℝ × ℝ} {S : Set (ℝ × ℝ × ℝ)} (hS : S ∈ 𝓝 q₀) :
    ∃ a b : ℝ × ℝ × ℝ, q₀ ∈ openBox a b ∧ openBox a b ⊆ S := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS
  refine ⟨(q₀.1 - ε, q₀.2.1 - ε, q₀.2.2 - ε), (q₀.1 + ε, q₀.2.1 + ε, q₀.2.2 + ε), ?_, ?_⟩
  · exact ⟨⟨by simp [hε], by simp [hε]⟩, ⟨by simp [hε], by simp [hε]⟩, ⟨by simp [hε], by simp [hε]⟩⟩
  · rintro q ⟨h1, h2, h3⟩
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [max_lt_iff, abs_lt]
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩,
      ⟨by linarith [h3.1], by linarith [h3.2]⟩⟩

/-- **The corner chart of a trivialisation.**  Let `T` be a smooth local trivialisation of a
bundle of intervals over a surface `F`, and `y` a point of its domain which is not at the level
`1`.  Every neighbourhood of `y` contains the domain `N` of a corner chart `Φ` whose three
coordinates are the first coordinate of the base point in the chart of `F` around `p y`, the
level in the trivialisation, and the second coordinate of the base point. -/
theorem exists_isCornerBoxChart_of_trivialization {T : Trivialization unitInterval p}
    (hT : ContMDiffOn I ((𝓡∂ 2).prod (𝓡∂ 1)) ∞ T T.source)
    (hTs : ContMDiffOn ((𝓡∂ 2).prod (𝓡∂ 1)) I ∞ T.toOpenPartialHomeomorph.symm T.target)
    {y : W} (hy : y ∈ T.source) (hlt : ((T y).2 : ℝ) < 1) {U : Set W} (hU : U ∈ 𝓝 y) :
    ∃ (Ψ : ℝ × ℝ × ℝ → W) (Φ : W → ℝ × ℝ × ℝ) (a b : ℝ × ℝ × ℝ) (N : Set W),
      IsCornerBoxChart I Ψ Φ a b N ∧ y ∈ N ∧ N ⊆ U ∧ N ⊆ T.source ∧
      ∀ w ∈ N, p w ∈ (chartAt (EuclideanHalfSpace 2) (p y)).source ∧
        Φ w = (extChartAt (𝓡∂ 2) (p y) (p w) 0, ((T w).2 : ℝ),
          extChartAt (𝓡∂ 2) (p y) (p w) 1) := by
  set φ := extChartAt (𝓡∂ 2) (p y) with hφ
  set c := chartAt (EuclideanHalfSpace 2) (p y) with hc
  have hφsrc : φ.source = c.source := extChartAt_source (𝓡∂ 2) (p y)
  have hrange : ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ range (𝓡∂ 2) ↔ 0 ≤ v 0 := fun v => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    rfl
  have hφnn : ∀ x : F, 0 ≤ φ x 0 := fun x => (hrange _).1 (mem_range_self _)
  -- the open set on which the coordinates are defined
  have hps : ContMDiffOn I (𝓡∂ 2) ∞ p T.source :=
    (contMDiff_fst.comp_contMDiffOn hT).congr fun w hw => (T.coe_fst hw).symm
  have hOopen : IsOpen (T.source ∩ p ⁻¹' c.source) :=
    hps.continuousOn.isOpen_inter_preimage T.open_source c.open_source
  have hyO : y ∈ T.source ∩ p ⁻¹' c.source := ⟨hy, mem_chart_source _ (p y)⟩
  -- the chart and its parametrisation
  set Φ : W → ℝ × ℝ × ℝ := fun w => (φ (p w) 0, ((T w).2 : ℝ), φ (p w) 1) with hΦ
  set pl : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => !₂[q.1, q.2.2] with hpl
  set Ψ : ℝ × ℝ × ℝ → W := fun q =>
    T.toOpenPartialHomeomorph.symm (φ.symm (pl q), projIcc 0 1 zero_le_one q.2.1) with hΨ
  have hpls : ContDiff ℝ ∞ pl := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd.comp contDiff_snd
  have hplΦ : ∀ w, pl (Φ w) = φ (p w) := fun w => by
    ext i
    fin_cases i <;> rfl
  have hΨΦ : ∀ w ∈ T.source ∩ p ⁻¹' c.source, Ψ (Φ w) = w := by
    intro w hw
    change T.toOpenPartialHomeomorph.symm (φ.symm (pl (Φ w)),
      projIcc 0 1 zero_le_one ((T w).2 : ℝ)) = w
    rw [hplΦ, φ.left_inv (by rw [hφsrc]; exact hw.2), projIcc_val]
    exact T.symm_apply_mk_proj hw.1
  -- the parametrisation is continuous at the point of `y`
  have h1 : ContinuousAt (fun q => φ.symm (pl q)) (Φ y) :=
    (continuousAt_extChartAt_symm (I := 𝓡∂ 2) (p y)).comp_of_eq hpls.continuous.continuousAt
      (hplΦ y)
  have h1y : φ.symm (pl (Φ y)) = p y := by
    rw [hplΦ]
    exact extChartAt_to_inv (I := 𝓡∂ 2) (p y)
  have hΨc : ContinuousAt Ψ (Φ y) := by
    have h2 : ContinuousAt (fun q : ℝ × ℝ × ℝ =>
        (φ.symm (pl q), projIcc 0 1 zero_le_one q.2.1)) (Φ y) :=
      h1.prodMk (continuous_projIcc.comp (continuous_fst.comp continuous_snd)).continuousAt
    have h3 : ContinuousAt T.toOpenPartialHomeomorph.symm
        (φ.symm (pl (Φ y)), projIcc 0 1 zero_le_one (Φ y).2.1) := by
      refine T.toOpenPartialHomeomorph.continuousAt_symm ?_
      rw [h1y]
      exact T.mem_target.2 (T.mem_source.1 hy)
    exact ContinuousAt.comp (f := fun q : ℝ × ℝ × ℝ =>
      (φ.symm (pl q), projIcc 0 1 zero_le_one q.2.1)) h3 h2
  -- a box around the point of `y` on which everything is defined
  obtain ⟨V, hV, hyV, hVt⟩ := mem_nhdsWithin.1 (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) (p y))
  have hS : (Ψ ⁻¹' (U ∩ (T.source ∩ p ⁻¹' c.source)) ∩ pl ⁻¹' V) ∩
      ((fun q => φ.symm (pl q)) ⁻¹' T.baseSet ∩ {q : ℝ × ℝ × ℝ | q.2.1 < 1}) ∈ 𝓝 (Φ y) := by
    refine Filter.inter_mem (Filter.inter_mem ?_ ?_) (Filter.inter_mem ?_ ?_)
    · refine hΨc.preimage_mem_nhds ?_
      rw [hΨΦ y hyO]
      exact Filter.inter_mem hU (hOopen.mem_nhds hyO)
    · refine hpls.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds ?_)
      rw [hplΦ]
      exact hyV
    · refine h1.preimage_mem_nhds (T.open_baseSet.mem_nhds ?_)
      rw [h1y]
      exact T.mem_source.1 hy
    · exact (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).mem_nhds hlt
  obtain ⟨a, b, hyab, hab⟩ := exists_openBox_subset hS
  -- what holds on the part of the corner region in the box
  have hqV : ∀ q ∈ openBox a b ∩ cornerRegion, pl q ∈ φ.target := fun q hq =>
    hVt ⟨(hab hq.1).1.2, (hrange _).2 hq.2.1⟩
  have hqB : ∀ q ∈ openBox a b ∩ cornerRegion, φ.symm (pl q) ∈ T.baseSet := fun q hq =>
    (hab hq.1).2.1
  have hqI : ∀ q ∈ openBox a b ∩ cornerRegion, q.2.1 ∈ Icc (0 : ℝ) 1 := fun q hq =>
    ⟨hq.2.2, (hab hq.1).2.2.le⟩
  have hqΨ : ∀ q ∈ openBox a b ∩ cornerRegion, Ψ q ∈ U ∩ (T.source ∩ p ⁻¹' c.source) :=
    fun q hq => (hab hq.1).1.1
  have hTΨ : ∀ q ∈ openBox a b ∩ cornerRegion,
      T (Ψ q) = (φ.symm (pl q), projIcc 0 1 zero_le_one q.2.1) := fun q hq =>
    T.apply_symm_apply' (hqB q hq)
  have hpΨ : ∀ q ∈ openBox a b ∩ cornerRegion, p (Ψ q) = φ.symm (pl q) := fun q hq =>
    T.proj_symm_apply' (hqB q hq)
  have hlev : ∀ q ∈ openBox a b ∩ cornerRegion, ((T (Ψ q)).2 : ℝ) = q.2.1 := fun q hq => by
    rw [hTΨ q hq, projIcc_of_mem zero_le_one (hqI q hq)]
  have hΦΨ : ∀ q ∈ openBox a b ∩ cornerRegion, Φ (Ψ q) = q := by
    intro q hq
    change (φ (p (Ψ q)) 0, ((T (Ψ q)).2 : ℝ), φ (p (Ψ q)) 1) = q
    rw [hpΨ q hq, φ.right_inv (hqV q hq), hlev q hq]
    rfl
  have hΦcorner : ∀ w, Φ w ∈ cornerRegion := fun w => ⟨hφnn _, (T w).2.2.1⟩
  -- smoothness of the chart
  have hΦs : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Φ (T.source ∩ p ⁻¹' c.source) := by
    have hφp : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun w => φ (p w))
        (T.source ∩ p ⁻¹' c.source) :=
      (contMDiffOn_extChartAt (I := 𝓡∂ 2) (x := p y)).comp (hps.mono inter_subset_left)
        fun w hw => hw.2
    have hcoord : ∀ i : Fin 2, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun w => φ (p w) i)
        (T.source ∩ p ⁻¹' c.source) := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contMDiff.comp_contMDiffOn hφp
    have hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun w => ((T w).2 : ℝ)) (T.source ∩ p ⁻¹' c.source) :=
      (contMDiff_subtypeVal_Icc.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hT)).mono
        inter_subset_left
    exact (hcoord 0).prodMk_space (hh.prodMk_space (hcoord 1))
  refine ⟨Ψ, Φ, a, b, (T.source ∩ p ⁻¹' c.source) ∩ Φ ⁻¹' openBox a b,
    { isOpen := hΦs.continuousOn.isOpen_inter_preimage hOopen (isOpen_openBox a b)
      contMDiffOn_symm := ?_
      contMDiffOn := hΦs.mono inter_subset_left
      mapsTo := fun w hw => ⟨hw.2, hΦcorner w⟩
      mapsTo_symm := fun q hq => ⟨(hqΨ q hq).2, by
        change Φ (Ψ q) ∈ openBox a b
        rw [hΦΨ q hq]
        exact hq.1⟩
      left_inv := fun w hw => hΨΦ w hw.1
      right_inv := hΦΨ
      boundary := fun q hq => ?_ }, ⟨hyO, hyab⟩, fun w hw => ?_, fun w hw => hw.1.1,
    fun w hw => ⟨hw.1.2, rfl⟩⟩
  · -- smoothness of the parametrisation
    have hfst : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ (fun q => φ.symm (pl q))
        (openBox a b ∩ cornerRegion) :=
      (contMDiffOn_extChartAt_symm (I := 𝓡∂ 2) (p y)).comp hpls.contMDiff.contMDiffOn hqV
    have hsnd : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 1) ∞
        (fun q : ℝ × ℝ × ℝ => projIcc 0 1 zero_le_one q.2.1) (openBox a b ∩ cornerRegion) :=
      contMDiffOn_projIcc.comp (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn hqI
    exact hTs.comp (hfst.prodMk hsnd) fun q hq => T.mem_target.2 (hqB q hq)
  · -- the boundary
    have hsrc : Ψ q ∈ T.source := (hqΨ q hq).2.1
    have hcs : φ.symm (pl q) ∈ c.source := by
      rw [← hφsrc]
      exact φ.map_target (hqV q hq)
    rw [Manifold.IsIBundleWithZeroSection.mem_boundary_iff_of_trivialization hT hTs hsrc,
      hlev q hq, hpΨ q hq]
    have hb : φ.symm (pl q) ∈ (𝓡∂ 2).boundary F ↔ q.1 = 0 := by
      have h := Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hcs
      rw [← hφ, φ.right_inv (hqV q hq)] at h
      exact h
    rw [hb]
    have hne : q.2.1 ≠ 1 := (hab hq.1).2.2.ne
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hne
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · -- the domain lies in the given neighbourhood
    have h := (hqΨ (Φ w) ⟨hw.2, hΦcorner w⟩).1
    rwa [hΨΦ w hw.1] at h

/-- **Corner charts exist.**  Every point of the total space of a bundle of intervals over a
surface has arbitrarily small neighbourhoods which are domains of corner charts. -/
theorem exists_isCornerBoxChart (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (y : W)
    {U : Set W} (hU : U ∈ 𝓝 y) :
    ∃ (Ψ : ℝ × ℝ × ℝ → W) (Φ : W → ℝ × ℝ × ℝ) (a b : ℝ × ℝ × ℝ) (N : Set W),
      IsCornerBoxChart I Ψ Φ a b N ∧ y ∈ N ∧ N ⊆ U := by
  obtain ⟨T, hy, hT, hTs⟩ := hps.exists_trivialization_mem_source y
  by_cases hlt : ((T y).2 : ℝ) < 1
  · obtain ⟨Ψ, Φ, a, b, N, hch, hyN, hNU, -, -⟩ :=
      exists_isCornerBoxChart_of_trivialization hT hTs hy hlt hU
    exact ⟨Ψ, Φ, a, b, N, hch, hyN, hNU⟩
  · -- at the level `1`, turn the fibre over
    have hT' := T.contMDiffOn_transFiberHomeomorph hT unitInterval.symmHomeomorph
      unitInterval.contMDiff_symm
    have hTs' := T.contMDiffOn_transFiberHomeomorph_symm hTs unitInterval.symmHomeomorph
      unitInterval.contMDiff_symm
    have hy' : y ∈ (T.transFiberHomeomorph unitInterval.symmHomeomorph).source := hy
    have hlt' : (((T.transFiberHomeomorph unitInterval.symmHomeomorph) y).2 : ℝ) < 1 := by
      change ((unitInterval.symm (T y).2 : unitInterval) : ℝ) < 1
      rw [unitInterval.coe_symm_eq]
      linarith [not_lt.1 hlt]
    obtain ⟨Ψ, Φ, a, b, N, hch, hyN, hNU, -, -⟩ :=
      exists_isCornerBoxChart_of_trivialization hT' hTs' hy' hlt' hU
    exact ⟨Ψ, Φ, a, b, N, hch, hyN, hNU⟩

/-- **Corner charts at the zero section over the boundary, with the zero section as a level.**
A point `s z` of the zero section of a bundle of intervals over a boundary point `z` of the
surface has arbitrarily small neighbourhoods which are domains of corner charts in which `s z`
lies on the coordinate plane `x = 0` at the height `y = 1 / 2`, in which the points of that
plane at that height belong to the zero section over the boundary of the surface, which read the
zero section at the height `1 / 2` through the chart of the surface around `z`, and in which
every point at the height `1 / 2` is a point of the zero section. -/
theorem exists_isCornerBoxChart_zeroSection_level
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) {z : F}
    (hz : z ∈ (𝓡∂ 2).boundary F) {U : Set W} (hU : U ∈ 𝓝 (s z)) :
    ∃ (Ψ : ℝ × ℝ × ℝ → W) (Φ : W → ℝ × ℝ × ℝ) (a b : ℝ × ℝ × ℝ) (N : Set W),
      IsCornerBoxChart I Ψ Φ a b N ∧ s z ∈ N ∧ N ⊆ U ∧ a.1 < 0 ∧ 0 < b.1 ∧ a.2.1 < 1 / 2 ∧
      1 / 2 < b.2.1 ∧
      (∀ q ∈ openBox a b ∩ cornerRegion, q.1 = 0 → q.2.1 = 1 / 2 →
        Ψ q ∈ s '' (𝓡∂ 2).boundary F) ∧
      (∀ y : F, s y ∈ N → y ∈ (chartAt (EuclideanHalfSpace 2) z).source ∧
        Φ (s y) = (extChartAt (𝓡∂ 2) z y 0, 1 / 2, extChartAt (𝓡∂ 2) z y 1)) ∧
      ∀ q ∈ openBox a b ∩ cornerRegion, q.2.1 = 1 / 2 → s (p (Ψ q)) = Ψ q := by
  obtain ⟨T, hzb, hT, hTs, hs⟩ := hps z
  obtain ⟨hpz, hlev⟩ := hs z hzb
  have hsec : ∀ y : F, p (s y) = y := fun y => by
    obtain ⟨e, hye, -, -, he⟩ := hps y
    exact (he y hye).1
  have hy : s z ∈ T.source := T.mem_source.2 (by rw [hpz]; exact hzb)
  obtain ⟨Ψ, Φ, a, b, N, hch, hyN, hNU, hNT, hΦ⟩ :=
    exists_isCornerBoxChart_of_trivialization hT hTs hy (by rw [hlev]; norm_num) hU
  rw [hpz] at hΦ
  have hbox : Φ (s z) ∈ openBox a b := (hch.mapsTo hyN).1
  have hx0 : extChartAt (𝓡∂ 2) z z 0 = 0 :=
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ _)).1 hz
  rw [(hΦ _ hyN).2, hpz] at hbox
  -- a point at the height `1 / 2` is the point of the zero section over its projection
  have hlevel : ∀ q ∈ openBox a b ∩ cornerRegion, q.2.1 = 1 / 2 → s (p (Ψ q)) = Ψ q := by
    intro q hq hq2
    have hw : Ψ q ∈ N := hch.mapsTo_symm hq
    obtain ⟨-, hΦw⟩ := hΦ _ hw
    rw [hch.right_inv q hq] at hΦw
    have hlevw : ((T (Ψ q)).2 : ℝ) = 1 / 2 :=
      (congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) hΦw).symm.trans hq2
    have hwT : Ψ q ∈ T.source := hNT hw
    have hbw : p (Ψ q) ∈ T.baseSet := T.mem_source.1 hwT
    obtain ⟨hps', hlev'⟩ := hs _ hbw
    have hsT : s (p (Ψ q)) ∈ T.source := T.mem_source.2 (by rw [hps']; exact hbw)
    refine T.toOpenPartialHomeomorph.injOn hsT hwT (Prod.ext ?_ (Subtype.ext ?_))
    · exact (T.coe_fst hsT).trans (hps'.trans (T.coe_fst hwT).symm)
    · exact hlev'.trans hlevw.symm
  refine ⟨Ψ, Φ, a, b, N, hch, hyN, hNU, ?_, ?_, ?_, ?_, fun q hq hq1 hq2 => ?_,
    fun y hyN' => ?_, hlevel⟩
  · have h := hbox.1.1
    rwa [hx0] at h
  · have h := hbox.1.2
    rwa [hx0] at h
  · have h := hbox.2.1.1
    rwa [hlev] at h
  · have h := hbox.2.1.2
    rwa [hlev] at h
  · have hw : Ψ q ∈ N := hch.mapsTo_symm hq
    obtain ⟨hwc, hΦw⟩ := hΦ _ hw
    rw [hch.right_inv q hq] at hΦw
    have hx : extChartAt (𝓡∂ 2) z (p (Ψ q)) 0 = 0 :=
      (congrArg Prod.fst hΦw).symm.trans hq1
    exact ⟨p (Ψ q), (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hwc).2 hx,
      hlevel q hq hq2⟩
  · obtain ⟨hyc, hΦy⟩ := hΦ _ hyN'
    rw [hsec y] at hyc hΦy
    have hyb : y ∈ T.baseSet := by
      have h := T.mem_source.1 (hNT hyN')
      rwa [hsec y] at h
    rw [(hs y hyb).2] at hΦy
    exact ⟨hyc, hΦy⟩

/-- **Corner charts at the zero section over the boundary, with the coordinates of the zero
section.**  A point `s z` of the zero section of a bundle of intervals over a boundary point `z`
of the surface has arbitrarily small neighbourhoods which are domains of corner charts in which
`s z` lies on the coordinate plane `x = 0` at the height `y = 1 / 2`, in which the points of that
plane at that height belong to the zero section over the boundary of the surface, and which read
the zero section at the height `1 / 2` through the chart of the surface around `z`. -/
theorem exists_isCornerBoxChart_zeroSection_extChartAt
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) {z : F}
    (hz : z ∈ (𝓡∂ 2).boundary F) {U : Set W} (hU : U ∈ 𝓝 (s z)) :
    ∃ (Ψ : ℝ × ℝ × ℝ → W) (Φ : W → ℝ × ℝ × ℝ) (a b : ℝ × ℝ × ℝ) (N : Set W),
      IsCornerBoxChart I Ψ Φ a b N ∧ s z ∈ N ∧ N ⊆ U ∧ a.1 < 0 ∧ 0 < b.1 ∧ a.2.1 < 1 / 2 ∧
      1 / 2 < b.2.1 ∧
      (∀ q ∈ openBox a b ∩ cornerRegion, q.1 = 0 → q.2.1 = 1 / 2 →
        Ψ q ∈ s '' (𝓡∂ 2).boundary F) ∧
      ∀ y : F, s y ∈ N → y ∈ (chartAt (EuclideanHalfSpace 2) z).source ∧
        Φ (s y) = (extChartAt (𝓡∂ 2) z y 0, 1 / 2, extChartAt (𝓡∂ 2) z y 1) := by
  obtain ⟨Ψ, Φ, a, b, N, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ :=
    exists_isCornerBoxChart_zeroSection_level hps hz hU
  exact ⟨Ψ, Φ, a, b, N, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **Corner charts at the zero section over the boundary.**  A point `s z` of the zero section
of a bundle of intervals over a boundary point `z` of the surface has arbitrarily small
neighbourhoods which are domains of corner charts in which `s z` lies on the coordinate plane
`x = 0` at the height `y = 1 / 2`, and in which the points of that plane at that height belong to
the zero section over the boundary of the surface. -/
theorem exists_isCornerBoxChart_zeroSection
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) {z : F}
    (hz : z ∈ (𝓡∂ 2).boundary F) {U : Set W} (hU : U ∈ 𝓝 (s z)) :
    ∃ (Ψ : ℝ × ℝ × ℝ → W) (Φ : W → ℝ × ℝ × ℝ) (a b : ℝ × ℝ × ℝ) (N : Set W),
      IsCornerBoxChart I Ψ Φ a b N ∧ s z ∈ N ∧ N ⊆ U ∧ a.1 < 0 ∧ 0 < b.1 ∧ a.2.1 < 1 / 2 ∧
      1 / 2 < b.2.1 ∧ ∀ q ∈ openBox a b ∩ cornerRegion, q.1 = 0 → q.2.1 = 1 / 2 →
        Ψ q ∈ s '' (𝓡∂ 2).boundary F := by
  obtain ⟨Ψ, Φ, a, b, N, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ :=
    exists_isCornerBoxChart_zeroSection_extChartAt hps hz hU
  exact ⟨Ψ, Φ, a, b, N, h1, h2, h3, h4, h5, h6, h7, h8⟩

end Skein
