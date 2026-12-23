/-
Riemann surfaces with boundary with finitely many more points.
-/
import Canon.Lemmas.Complex.InverseHolomorphic
import Canon.Lemmas.RiemannSurface.BorderedCharts
import Canon.Lemmas.RiemannSurface.BorderedInterior

/-!
# Filled points

Let a Hausdorff space consist of an open part, which is a Riemann surface with boundary, and of
finitely many more points, about each of which there is a chart that is holomorphic on this part.
Then the space is a Riemann surface with boundary.

## Main definition

* `BorderedRiemannSurface.IsChartOver`: charts that are holomorphic on the open part.

## Main result

* `BorderedRiemannSurface.exists_atlas_eq`: they are the charts of a Riemann surface with boundary.
-/

open EuclideanHalfSpace Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace BorderedRiemannSurface

variable {R S : Type*} [TopologicalSpace R] [ChartedSpace (EuclideanHalfSpace 2) R]
  [TopologicalSpace S]

/-- The chart `φ` of the space `S`, which contains the Riemann surface `R` with boundary by `ι`, is
holomorphic on `R` and takes the boundary of `R` to the real line. -/
structure IsChartOver (ι : R → S) (φ : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) : Prop where
  isHolomorphicInside : ∀ c ∈ atlas (EuclideanHalfSpace 2) R,
    IsHolomorphicInside (φ ∘ ι ∘ c.symm) (c.target ∩ c.symm ⁻¹' (ι ⁻¹' φ.source))
  im_eq_zero : ∀ x ∈ (𝓡∂ 2).boundary R, ι x ∈ φ.source → (toComplex (φ (ι x))).im = 0

variable [BorderedRiemannSurface R] {ι : R → S}

omit [ChartedSpace (EuclideanHalfSpace 2) R] [BorderedRiemannSurface R] in
/-- The points at which the composite of a chart with the inclusion is holomorphic. -/
private theorem isOpen_inside (hι : Continuous ι)
    (c : OpenPartialHomeomorph R (EuclideanHalfSpace 2))
    (φ : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) :
    IsOpen {w : ℂ | 0 < w.im ∧ ofComplex w ∈ c.target ∩ c.symm ⁻¹' (ι ⁻¹' φ.source)} :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    ((c.symm.isOpen_inter_preimage (φ.open_source.preimage hι)).preimage continuous_ofComplex)

/-- The changes of charts are holomorphic on the open part. -/
private theorem differentiableAt_change (hι : IsOpenEmbedding ι)
    {φ φ' : OpenPartialHomeomorph S (EuclideanHalfSpace 2)} (h : IsChartOver ι φ)
    (h' : IsChartOver ι φ') {z : ℂ} (hz : 0 < z.im) (hzφ : ofComplex z ∈ (φ.symm ≫ₕ φ').source)
    {x : R} (hx : ι x = φ.symm (ofComplex z)) :
    DifferentiableAt ℂ (toComplex ∘ (φ' ∘ φ.symm) ∘ ofComplex) z := by
  have : Nonempty R := ⟨x⟩
  let j := hι.toOpenPartialHomeomorph ι
  have hj (y : R) : j.symm (ι y) = y := j.left_inv (mem_univ y)
  set c := chartAt (EuclideanHalfSpace 2) x
  have hc : c ∈ atlas (EuclideanHalfSpace 2) R := chart_mem_atlas _ x
  -- the inverse of the chart `φ`, in the coordinate of `R`
  let f : ℂ → ℂ := toComplex ∘ (φ ∘ ι ∘ c.symm) ∘ ofComplex
  let g : ℂ → ℂ := fun w => toComplex (c (j.symm (φ.symm (ofComplex w))))
  let U : Set ℂ := {w | 0 < w.im ∧ ofComplex w ∈ c.target ∩ c.symm ⁻¹' (ι ⁻¹' φ.source)}
  let V : Set ℂ := {w | 0 < w.im ∧ ofComplex w ∈ φ.target ∩ φ.symm ⁻¹' (ι '' c.source)}
  have hU : IsOpen U := isOpen_inside hι.continuous c φ
  have hV : IsOpen V := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((φ.symm.isOpen_inter_preimage (hι.isOpenMap _ c.open_source)).preimage continuous_ofComplex)
  have hf : DifferentiableOn ℂ f U := h.isHolomorphicInside c hc
  have hVy {w : ℂ} (hw : w ∈ V) : ∃ y ∈ c.source, ι y = φ.symm (ofComplex w) ∧
      g w = toComplex (c y) ∧ 0 < (toComplex (c y)).im := by
    obtain ⟨hw0, hwφ, y, hy, hyw⟩ := hw
    refine ⟨y, hy, hyw, by simp only [g, ← hyw, hj], (isInteriorPoint_iff hc hy).1 ?_⟩
    by_contra hb
    have h1 := h.im_eq_zero y (by rwa [← (𝓡∂ 2).compl_interior]) (hyw ▸ φ.map_target hwφ)
    rw [hyw, φ.right_inv hwφ, toComplex_ofComplex hw0.le] at h1
    exact hw0.ne' h1
  have hinv {w : ℂ} (hw : w ∈ U) : φ.symm (ofComplex (f w)) = ι (c.symm (ofComplex w)) ∧
      ofComplex (f w) ∈ φ.target := by
    have h1 : ofComplex (f w) = φ (ι (c.symm (ofComplex w))) := ofComplex_toComplex _
    rw [h1]
    exact ⟨φ.left_inv hw.2.2, φ.map_source hw.2.2⟩
  have hfg : InvOn g f (U ∩ f ⁻¹' {w | 0 < w.im}) V := by
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · simp only [g, (hinv hw.1).1, hj]
      rw [c.right_inv hw.1.2.1, toComplex_ofComplex hw.1.1.le]
    · obtain ⟨y, hy, hyw, h1, -⟩ := hVy hw
      rw [h1]
      show toComplex (φ (ι (c.symm (ofComplex (toComplex (c y)))))) = w
      rw [ofComplex_toComplex, c.left_inv hy, hyw, φ.right_inv hw.2.1, toComplex_ofComplex hw.1.le]
  have hgU {w : ℂ} (hw : w ∈ V) : 0 < (g w).im ∧ ofComplex (g w) ∈ c.target ∧
      ι (c.symm (ofComplex (g w))) = φ.symm (ofComplex w) := by
    obtain ⟨y, hy, hyw, h1, h2⟩ := hVy hw
    rw [h1, ofComplex_toComplex, c.left_inv hy]
    exact ⟨h2, c.map_source hy, hyw⟩
  have hg : DifferentiableOn ℂ g V := by
    refine Complex.differentiableOn_of_bijOn_of_invOn (hf.continuousOn.isOpen_inter_preimage hU
      (isOpen_lt continuous_const Complex.continuous_im)) hV (hf.mono inter_subset_left)
      (hfg.bijOn (fun w hw => ⟨hw.2, (hinv hw.1).2, ?_⟩) fun w hw => ?_) hfg ?_
    · rw [mem_preimage, (hinv hw.1).1]
      exact ⟨_, c.map_target hw.1.2.1, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hgU hw
      refine ⟨⟨h1, h2, ?_⟩, ?_⟩
      · rw [mem_preimage, mem_preimage, h3]
        exact φ.map_target hw.2.1
      · rw [mem_preimage, hfg.2 hw]
        exact hw.1
    · intro w hw
      obtain ⟨y, hy, hyw, -⟩ := hVy hw
      refine ContinuousAt.continuousWithinAt (continuous_toComplex.continuousAt.comp ?_)
      refine ContinuousAt.comp (g := c) (f := fun w => j.symm (φ.symm (ofComplex w))) ?_
        (ContinuousAt.comp (g := j.symm) (f := fun w => φ.symm (ofComplex w)) ?_
          ((φ.continuousAt_symm hw.2.1).comp continuous_ofComplex.continuousAt))
      · rw [← hyw, hj]
        exact c.continuousAt hy
      · rw [← hyw]
        exact j.continuousAt_symm (j.map_source (mem_univ y))
  have hzV : z ∈ V := ⟨hz, hzφ.1, x, mem_chart_source _ x, hx⟩
  obtain ⟨h1, h2, h3⟩ := hgU hzV
  refine (((h'.isHolomorphicInside c hc).differentiableAt
    ((isOpen_inside hι.continuous c φ').mem_nhds ⟨h1, h2, ?_⟩)).comp z
      (hg.differentiableAt (hV.mem_nhds hzV))).congr_of_eventuallyEq ?_
  · rw [mem_preimage, mem_preimage, h3]
    exact hzφ.2
  · filter_upwards [hV.mem_nhds hzV] with w hw
    exact congrArg (fun s => toComplex (φ' s)) (hgU hw).2.2.symm

/-- The changes of charts are holomorphic. -/
private theorem isHolomorphicInside_change (hι : IsOpenEmbedding ι) (hfin : (range ι)ᶜ.Finite)
    [T2Space S] {φ φ' : OpenPartialHomeomorph S (EuclideanHalfSpace 2)} (h : IsChartOver ι φ)
    (h' : IsChartOver ι φ') : IsHolomorphicInside (φ' ∘ φ.symm) (φ.symm ≫ₕ φ').source := by
  rintro z ⟨hz, hzs⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hx : φ.symm (ofComplex z) ∈ range ι
  · obtain ⟨x, hx⟩ := hx
    exact differentiableAt_change hι h h' hz hzs hx
  -- near the point there is no other one off `R`
  have hF : IsOpen ((range ι)ᶜ \ {φ.symm (ofComplex z)})ᶜ :=
    (hfin.subset sdiff_subset).isClosed.isOpen_compl
  let W : Set ℂ := {w | 0 < w.im ∧ ofComplex w ∈ (φ.symm ≫ₕ φ').source ∩
    φ.symm ⁻¹' ((range ι)ᶜ \ {φ.symm (ofComplex z)})ᶜ}
  have hW : IsOpen W := (isOpen_lt continuous_const Complex.continuous_im).inter
    (((φ.continuousOn_symm.mono inter_subset_left).isOpen_inter_preimage
      (φ.symm ≫ₕ φ').open_source hF).preimage continuous_ofComplex)
  have hzW : W ∈ 𝓝 z := hW.mem_nhds ⟨hz, hzs, fun h => h.2 rfl⟩
  refine ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hzW).1
    ⟨fun w hw => ?_, ?_⟩).differentiableAt hzW
  · obtain ⟨⟨hw0, hws, hwF⟩, hwz⟩ := hw
    have h1 : φ.symm (ofComplex w) ∈ range ι := by
      by_contra h1
      refine hwF ⟨h1, fun h2 => hwz ?_⟩
      rw [mem_singleton_iff, ← toComplex_ofComplex hw0.le, ← toComplex_ofComplex hz.le]
      exact congrArg toComplex (φ.symm.injOn hws.1 hzs.1 h2)
    obtain ⟨x, hx⟩ := h1
    exact (differentiableAt_change hι h h' hw0 hws hx).differentiableWithinAt
  · exact continuous_toComplex.continuousAt.comp
      (((φ.symm ≫ₕ φ').continuousAt hzs).comp continuous_ofComplex.continuousAt)

/-- The charts of `R` are charts of the space that contains it. -/
theorem isChartOver_symm_trans [Nonempty R] (hι : IsOpenEmbedding ι)
    {e : OpenPartialHomeomorph R (EuclideanHalfSpace 2)} (he : e ∈ atlas (EuclideanHalfSpace 2) R) :
    IsChartOver ι ((hι.toOpenPartialHomeomorph ι).symm ≫ₕ e) := by
  set j := hι.toOpenPartialHomeomorph ι
  have hj (y : R) : j.symm (ι y) = y := j.left_inv (mem_univ y)
  refine ⟨fun c hc => ?_, fun x hx hxs => ?_⟩
  · refine ((isHolomorphicInside c hc e he).mono ?_).congr ?_
    · rintro z ⟨hz, hzc, hze⟩
      have h1 : j.symm (ι (c.symm (ofComplex z))) ∈ e.source := hze.2
      exact ⟨hz, hzc, by rwa [hj] at h1⟩
    · rintro z -
      exact congrArg (fun y => toComplex (e y)) (hj _)
  · have h1 : j.symm (ι x) ∈ e.source := hxs.2
    rw [hj] at h1
    rw [← (𝓡∂ 2).compl_interior] at hx
    have h2 : ¬ 0 < (toComplex (e x)).im := fun h2 => hx ((isInteriorPoint_iff he h1).2 h2)
    exact (congrArg (fun y => (toComplex (e y)).im) (hj x)).trans
      (le_antisymm (not_lt.1 h2) (e x).2)

/-- **Filled points.**  A Hausdorff space which consists of a Riemann surface with boundary and of
finitely many more points with charts is a Riemann surface with boundary. -/
theorem exists_atlas_eq [T2Space S] (hι : IsOpenEmbedding ι) (hfin : (range ι)ᶜ.Finite)
    (h : ∀ s ∉ range ι, ∃ φ, s ∈ φ.source ∧ IsChartOver ι φ) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 2) S, BorderedRiemannSurface S ∧
      atlas (EuclideanHalfSpace 2) S = {φ | IsChartOver ι φ} := by
  have h1 (s : S) : ∃ φ, s ∈ φ.source ∧ IsChartOver ι φ := by
    by_cases hs : s ∈ range ι
    · obtain ⟨x, rfl⟩ := hs
      have : Nonempty R := ⟨x⟩
      set j := hι.toOpenPartialHomeomorph ι
      have h1 : j.symm (ι x) = x := j.left_inv (mem_univ x)
      refine ⟨j.symm ≫ₕ chartAt (EuclideanHalfSpace 2) x, ⟨j.map_source (mem_univ x), ?_⟩,
        isChartOver_symm_trans hι (chart_mem_atlas _ x)⟩
      show j.symm (ι x) ∈ (chartAt (EuclideanHalfSpace 2) x).source
      rw [h1]
      exact mem_chart_source _ x
    · exact h s hs
  choose φ hφs hφ using h1
  let _ : ChartedSpace (EuclideanHalfSpace 2) S :=
    { atlas := {φ | IsChartOver ι φ}
      chartAt := φ
      mem_chart_source := hφs
      chart_mem_atlas := hφ }
  exact ⟨inferInstance, (iff_isHolomorphicInside S).2 ⟨inferInstance, fun e he e' he' =>
    isHolomorphicInside_change hι hfin he he'⟩, rfl⟩

/-- A map of the filled surface is smooth at a point of `R` if its restriction to `R` is. -/
theorem contMDiffAt_of_comp [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] (hι : IsOpenEmbedding ι)
    (hat : atlas (EuclideanHalfSpace 2) S = {φ | IsChartOver ι φ}) {g : S → M} {x : R}
    (hg : ContMDiffAt (𝓡∂ 2) I ∞ (g ∘ ι) x) : ContMDiffAt (𝓡∂ 2) I ∞ g (ι x) := by
  have : Nonempty R := ⟨x⟩
  set j := hι.toOpenPartialHomeomorph ι
  have hj (y : R) : j.symm (ι y) = y := j.left_inv (mem_univ y)
  set e := chartAt (EuclideanHalfSpace 2) x
  set φ := j.symm ≫ₕ e with hφ
  have hφa : φ ∈ atlas (EuclideanHalfSpace 2) S :=
    hat ▸ isChartOver_symm_trans hι (chart_mem_atlas _ x)
  have hφy (y : R) : φ (ι y) = e y := congrArg e (hj y)
  have hx : ι x ∈ φ.source := by
    refine ⟨j.map_source (mem_univ x), ?_⟩
    show j.symm (ι x) ∈ e.source
    rw [hj]
    exact mem_chart_source _ x
  have h1 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (e.symm ∘ φ) (ι x) :=
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
      (φ.map_source hx).1).comp _
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφa) hx)
  have h2 : (e.symm ∘ φ) (ι x) = x := by
    rw [Function.comp_apply, hφy, e.left_inv (mem_chart_source _ x)]
  refine (ContMDiffAt.comp (g := g ∘ ι) (f := e.symm ∘ φ) _ (h2.symm ▸ hg)
    h1).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hx] with s hs
  obtain ⟨y, rfl⟩ : s ∈ range ι := by simpa [hφ, j] using hs.1
  have hy : j.symm (ι y) ∈ e.source := hs.2
  rw [hj] at hy
  simp only [Function.comp_apply, hφy, e.left_inv hy]

end BorderedRiemannSurface
