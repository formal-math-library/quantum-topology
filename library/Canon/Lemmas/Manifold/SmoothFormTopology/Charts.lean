/-
The smooth topology on forms does not depend on the charts.
-/
import Canon.Lemmas.Manifold.SmoothFormTopology.Complete

/-!
# The smooth topology in any charts

The smooth topology on forms is defined by the preferred charts.  A smooth form read in any other
chart of the maximal atlas is, on the overlap, the pull-back of the form read in a preferred one, so
its derivatives on compact sets are bounded by those there.  Hence any family of charts covering the
manifold gives the same convergence of smooth forms.

## Main results

* `Manifold.SmoothForms.readIn_change`: a form in two charts.
* `Manifold.SmoothForms.tendsto_nhds_iff_of_cover`: convergence in any charts covering the manifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace Manifold.SmoothForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- A form read in a chart: its pull-back by the inverse of the chart. -/
abbrev readIn (e : OpenPartialHomeomorph X E)
    (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) : E → E [⋀^Fin k]→L[ℝ] V :=
  fun y => pullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm η y

/-- The domain of the change between two charts. -/
def overlap (e e' : OpenPartialHomeomorph X E) : Set E := e.target ∩ e.symm ⁻¹' e'.source

omit [NormedSpace ℝ E] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The domain is open. -/
theorem isOpen_overlap (e e' : OpenPartialHomeomorph X E) : IsOpen (overlap e e') :=
  e.symm.isOpen_inter_preimage e'.open_source

variable {e e' : OpenPartialHomeomorph X E}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The change between two charts of the atlas is smooth. -/
theorem contDiffOn_transition (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) :
    ContDiffOn ℝ ∞ (e' ∘ e.symm) (overlap e e') :=
  contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas he').comp
    ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left) fun _ hy => hy.2)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **Change of chart.**  A form read in one chart is, on the overlap, the pull-back by the change
of charts of the form read in the other. -/
theorem readIn_change (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) {y : E} (hy : y ∈ overlap e e') :
    readIn e η y = ContinuousAlternatingMap.compContinuousLinearMapCLM
      (fderiv ℝ (e' ∘ e.symm) y) (readIn e' η (e' (e.symm y))) := by
  have hev : e.symm =ᶠ[𝓝 y] e'.symm ∘ (e' ∘ e.symm) := by
    filter_upwards [(isOpen_overlap e e').mem_nhds hy] with z hz
    exact (e'.left_inv hz.2).symm
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (e' ∘ e.symm) y :=
    (((contDiffOn_transition he he').contDiffAt
      ((isOpen_overlap e e').mem_nhds hy)).differentiableAt (by simp)).mdifferentiableAt
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e'.symm ((e' ∘ e.symm) y) :=
    (contMDiffAt_symm_of_mem_maximalAtlas he' (e'.map_source hy.2)).mdifferentiableAt (by simp)
  have hm : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y : E →L[ℝ] E) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e'.symm ((e' ∘ e.symm) y) : E →L[ℝ] E).comp
        (fderiv ℝ (e' ∘ e.symm) y) := by
    have h3 := mfderiv_comp y h2 h1
    rw [mfderiv_eq_fderiv] at h3
    exact hev.mfderiv_eq.trans h3
  refine ContinuousAlternatingMap.ext fun v => ?_
  show η (e.symm y) (fun i => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y : E →L[ℝ] E) (v i)) =
    η (e'.symm (e' (e.symm y))) (fun i => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e'.symm ((e' ∘ e.symm) y) :
      E →L[ℝ] E) (fderiv ℝ (e' ∘ e.symm) y (v i)))
  rw [hm, e'.left_inv hy.2]
  rfl

/-- The preferred charts are the charts of the definition. -/
theorem formInChartB_eq_readIn (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) (x₀ : X)
    {z : E} (hz : z ∈ (chartAt E x₀).target) :
    formInChartB 𝓘(ℝ, E) x₀ η z = readIn (chartAt E x₀) η z := by
  have h := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓘(ℝ, E))
    ((chartAt E x₀).map_target hz)
  have hx : extChartAt 𝓘(ℝ, E) x₀ ((chartAt E x₀).symm z) = z := (chartAt E x₀).right_inv hz
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ, hx] at h
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [formInChart_apply]
  show _ = η ((chartAt E x₀).symm z) (fun i => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
    (chartAt E x₀).symm z : E →L[ℝ] E) (v i))
  exact congrArg (η ((chartAt E x₀).symm z)) (funext fun i => DFunLike.congr_fun h.symm (v i))

/-- A smooth form read in any chart of the atlas is smooth. -/
theorem contDiffOn_readIn (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V} (hη : IsSmoothForm 𝓘(ℝ, E) η) :
    ContDiffOn ℝ ∞ (readIn e η) e.target := by
  intro y hy
  set e' := chartAt E (e.symm y)
  have he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := IsManifold.chart_mem_maximalAtlas _
  have hyo : y ∈ overlap e e' := ⟨hy, mem_chart_source E (e.symm y)⟩
  have hO := (isOpen_overlap e e').mem_nhds hyo
  have h1 : ContDiffAt ℝ ∞ (e' ∘ e.symm) y := (contDiffOn_transition he he').contDiffAt hO
  have h2 : ContDiffAt ℝ ∞ (formInChartB 𝓘(ℝ, E) (e.symm y) η) ((e' ∘ e.symm) y) :=
    (hη (e.symm y)).contDiffAt ((isOpen_extChartAt_target _).mem_nhds
      (mem_extChartAt_target (e.symm y)))
  have h3 : ContDiffAt ℝ ∞ (fderiv ℝ (e' ∘ e.symm)) y := h1.fderiv_right (by simp)
  refine ((contDiff_alternating_compContinuousLinearMap.contDiffAt.comp y
    ((h2.comp y h1).prodMk h3)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hO] with z hz
  rw [readIn_change he he' η hz, ← formInChartB_eq_readIn η _ (e'.map_source hz.2)]
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
variable (V k) in
/-- The pull-back by a change of charts depends smoothly on the point. -/
theorem contDiffOn_transitionPullback [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) :
    ContDiffOn ℝ ∞ (fun y => (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (fderiv ℝ (e' ∘ e.symm) y) : (E [⋀^Fin k]→L[ℝ] V) →L[ℝ] (E [⋀^Fin k]→L[ℝ] V)))
      (overlap e e') := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ (e' ∘ e.symm)) (overlap e e') :=
    (contDiffOn_transition he he').fderiv_of_isOpen (isOpen_overlap e e') (by simp)
  have : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) V) :=
    FiniteDimensional.of_injective
      (ContinuousMultilinearMap.toMultilinearMapLinear :
        ContinuousMultilinearMap ℝ (fun _ : Fin k => E) V →ₗ[ℝ]
          MultilinearMap ℝ (fun _ : Fin k => E) V)
      ContinuousMultilinearMap.toMultilinearMap_injective
  have : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] V) := FiniteDimensional.of_injective
    (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E) (F := V)
      (ι := Fin k)).toLinearMap ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  exact contDiffOn_clm_apply.2 fun η =>
    contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((contDiffOn_const (c := η)).prodMk hd)

/-- The derivative of order `j` of a form read in a chart. -/
abbrev derivIn (e : OpenPartialHomeomorph X E)
    (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) (j : ℕ) :
    E → ContinuousMultilinearMap ℝ (fun _ : Fin j => E) (E [⋀^Fin k]→L[ℝ] V) :=
  iteratedFDerivWithin ℝ j (readIn e η) e.target

/-- **Bound after a change of chart.**  On a compact piece of the overlap the derivative of order
`j` of a form in one chart is bounded by those of order at most `j` in the other. -/
theorem exists_bound_readIn_change [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {L : Set E} (hL : IsCompact L)
    (hLs : L ⊆ overlap e e') (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η η' : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V,
      IsSmoothForm 𝓘(ℝ, E) η → IsSmoothForm 𝓘(ℝ, E) η' → ∀ p ∈ L, ∀ ε : ℝ,
        (∀ i ≤ j, dist (derivIn e' η i (e' (e.symm p))) (derivIn e' η' i (e' (e.symm p))) ≤ ε) →
        dist (derivIn e η j p) (derivIn e η' j p) ≤ C * ε := by
  have hO := isOpen_overlap e e'
  have hu : UniqueDiffOn ℝ e.target := e.open_target.uniqueDiffOn
  have hu' : UniqueDiffOn ℝ e'.target := e'.open_target.uniqueDiffOn
  obtain ⟨C, hC, hb⟩ := FloerAnalysis.PathSpace.exists_bound_iteratedFDerivWithin_clm_comp
    (G := E [⋀^Fin k]→L[ℝ] V) (G' := E [⋀^Fin k]→L[ℝ] V)
    (u := overlap e e') (t := e'.target) hO.uniqueDiffOn hu'
    (contDiffOn_transition he he') (contDiffOn_transitionPullback V k he he')
    (fun y hy => e'.map_source hy.2) hL hLs j
  refine ⟨C, hC, fun η η' hη hη' p hp ε hε => ?_⟩
  have hp1 : p ∈ e.target := (hLs hp).1
  have hp0 : e' (e.symm p) ∈ e'.target := e'.map_source (hLs hp).2
  have hj : ∀ i : ℕ, ((i : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := fun i => by exact_mod_cast le_top
  have hset : overlap e e' = e.target ∩ overlap e e' :=
    (inter_eq_right.2 fun y hy => hy.1).symm
  have hsub : iteratedFDerivWithin ℝ j (fun y => ContinuousAlternatingMap.compContinuousLinearMapCLM
      (fderiv ℝ (e' ∘ e.symm) y) ((readIn e' η - readIn e' η') ((e' ∘ e.symm) y)))
      (overlap e e') p = derivIn e η j p - derivIn e η' j p := by
    refine (iteratedFDerivWithin_congr (f := readIn e η - readIn e η') (fun q hq => ?_) (hLs hp)
      j).trans ?_
    · simp only [Pi.sub_apply, map_sub]
      exact congrArg₂ (· - ·) (readIn_change he he' η hq).symm (readIn_change he he' η' hq).symm
    · rw [hset, iteratedFDerivWithin_inter_open hO (hLs hp)]
      exact iteratedFDerivWithin_sub_apply ((contDiffOn_readIn he hη p hp1).of_le (hj j))
        ((contDiffOn_readIn he hη' p hp1).of_le (hj j)) hu hp1
  refine le_of_eq_of_le ((dist_eq_norm _ _).trans (congrArg norm hsub.symm)) ?_
  refine hb _ ((contDiffOn_readIn he' hη).sub (contDiffOn_readIn he' hη')) p hp ε fun i hi => ?_
  have hd := iteratedFDerivWithin_sub_apply ((contDiffOn_readIn he' hη _ hp0).of_le (hj i))
    ((contDiffOn_readIn he' hη' _ hp0).of_le (hj i)) hu' hp0
  refine le_of_eq_of_le ((congrArg norm hd).trans (dist_eq_norm _ _).symm) (hε i hi)

/-- Convergence of all derivatives on compact subsets of charts covering the manifold gives it in
every chart of the atlas. -/
theorem tendstoUniformlyOn_derivIn_of_cover [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {C : Set (OpenPartialHomeomorph X E)} (hC : C ⊆ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (hcov : ∀ x : X, ∃ e ∈ C, x ∈ e.source)
    {ι : Type*} {l : Filter ι} {F : ι → (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V}
    {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V}
    (hF : ∀ i, IsSmoothForm 𝓘(ℝ, E) (F i)) (hη : IsSmoothForm 𝓘(ℝ, E) η)
    (h : ∀ e ∈ C, ∀ (j : ℕ) (K : Set E), IsCompact K → K ⊆ e.target →
      TendstoUniformlyOn (fun i => derivIn e (F i) j) (derivIn e η j) l K)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) (j : ℕ) {K : Set E} (hK : IsCompact K)
    (hKs : K ⊆ e.target) :
    TendstoUniformlyOn (fun i => derivIn e (F i) j) (derivIn e η j) l K := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine tendstoUniformlyOn_deriv_iff.2 fun ε hε => ?_
  refine hK.induction_on (p := fun s => ∀ᶠ i in l, ∀ p ∈ s,
    dist (derivIn e η j p) (derivIn e (F i) j p) < ε)
    (by simp) (fun s s' hs h' => h'.mono fun i hi p hp => hi p (hs hp))
    (fun s s' hs hs' => (hs.and hs').mono fun i hi p hp => hp.elim (hi.1 p) (hi.2 p))
    fun p hp => ?_
  obtain ⟨e', he'C, hxs⟩ := hcov (e.symm p)
  have he' := hC he'C
  obtain ⟨ρ, hρ, hρW⟩ := nhds_basis_closedBall.mem_iff.1
    ((isOpen_overlap e e').mem_nhds ⟨hKs hp, hxs⟩)
  obtain ⟨B, hB, hb⟩ := exists_bound_readIn_change (V := V) (k := k) he he'
    (isCompact_closedBall p ρ) hρW j
  have hK' : IsCompact ((e' ∘ e.symm) '' closedBall p ρ) :=
    (isCompact_closedBall p ρ).image_of_continuousOn
      ((contDiffOn_transition he he').continuousOn.mono hρW)
  have hK's : (e' ∘ e.symm) '' closedBall p ρ ⊆ e'.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact e'.map_source (hρW hy).2
  refine ⟨closedBall p ρ, nhdsWithin_le_nhds (closedBall_mem_nhds p hρ), ?_⟩
  have hsmall : B * (ε / (B + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [(Finset.range (j + 1)).eventually_all.2 fun i _ =>
    tendstoUniformlyOn_deriv_iff.1 (h e' he'C i _ hK' hK's) (ε / (B + 1)) (by positivity)]
    with i hi q hq
  exact (hb _ _ hη (hF i) q hq _ fun m hm => (hi m (Finset.mem_range.2 (by omega))
    _ (mem_image_of_mem _ hq)).le).trans_lt hsmall

/-- **Any atlas gives the same convergence.**  Smooth forms converge in the smooth topology exactly
when all their derivatives converge uniformly on the compact subsets of the charts of a family of
charts covering the manifold. -/
theorem tendsto_nhds_iff_of_cover [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {C : Set (OpenPartialHomeomorph X E)} (hC : C ⊆ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (hcov : ∀ x : X, ∃ e ∈ C, x ∈ e.source)
    {ι : Type*} {l : Filter ι} {F : ι → (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V}
    {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V}
    (hF : ∀ i, IsSmoothForm 𝓘(ℝ, E) (F i)) (hη : IsSmoothForm 𝓘(ℝ, E) η) :
    Tendsto F l (@nhds _ (smoothFormTopology 𝓘(ℝ, E) X V k) η) ↔
      ∀ e ∈ C, ∀ (j : ℕ) (K : Set E), IsCompact K → K ⊆ e.target →
        TendstoUniformlyOn (fun i => derivIn e (F i) j) (derivIn e η j) l K := by
  have hchart : ∀ (ζ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) (x₀ : X) (j : ℕ),
      EqOn (chartDeriv ζ x₀ j) (derivIn (chartAt E x₀) ζ j) (chartAt E x₀).target :=
    fun ζ x₀ j z hz => by
      have ht : (extChartAt 𝓘(ℝ, E) x₀).target = (chartAt E x₀).target := by simp
      rw [chartDeriv, ht]
      exact iteratedFDerivWithin_congr (fun y hy => formInChartB_eq_readIn ζ x₀ hy) hz j
  have hiff : ∀ (x₀ : X) (j : ℕ) (K : Set E), K ⊆ (chartAt E x₀).target →
      (TendstoUniformlyOn (fun i => chartDeriv (F i) x₀ j) (chartDeriv η x₀ j) l K ↔
        TendstoUniformlyOn (fun i => derivIn (chartAt E x₀) (F i) j)
          (derivIn (chartAt E x₀) η j) l K) := fun x₀ j K hKs =>
    ⟨fun h => (h.congr (Eventually.of_forall fun i => (hchart (F i) x₀ j).mono hKs)).congr_right
      ((hchart η x₀ j).mono hKs), fun h => (h.congr (Eventually.of_forall fun i =>
        ((hchart (F i) x₀ j).mono hKs).symm)).congr_right ((hchart η x₀ j).mono hKs).symm⟩
  have ht : ∀ x₀ : X, (extChartAt 𝓘(ℝ, E) x₀).target = (chartAt E x₀).target := fun x₀ => by simp
  rw [tendsto_nhds_iff]
  refine ⟨fun h e he j K hK hKs => ?_, fun h x₀ j K hK hKs => ?_⟩
  · refine tendstoUniformlyOn_derivIn_of_cover (C := range (chartAt E)) ?_
      (fun x => ⟨_, mem_range_self x, mem_chart_source E x⟩) hF hη ?_ (hC he) j hK hKs
    · rintro _ ⟨x, rfl⟩
      exact IsManifold.chart_mem_maximalAtlas x
    · rintro _ ⟨x, rfl⟩ j K hK hKs
      exact (hiff x j K hKs).1 (h x j K hK (by rwa [ht]))
  · rw [ht] at hKs
    exact (hiff x₀ j K hKs).2 (tendstoUniformlyOn_derivIn_of_cover hC hcov hF hη h
      (IsManifold.chart_mem_maximalAtlas x₀) j hK hKs)

end Manifold.SmoothForms
