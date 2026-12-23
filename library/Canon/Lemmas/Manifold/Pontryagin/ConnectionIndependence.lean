/-
The Pontryagin integral relative to a framing does not depend on the connection.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold.Pontryagin.CollarField

/-!
# The relative Pontryagin integral does not depend on the connection

For a bounding manifold of a framed three-manifold, any two smooth connections for which the
trivialisation by the outward normal and the framing is parallel near the boundary have the same
integral of the Pontryagin form.  The difference of the two is cut into pieces supported in single
charts away from the boundary by a partition of unity; each piece changes the integral by the
integral of a divergence of compact support.

* `Manifold.integral_pontryaginForm_eq_of_boundary_subset`: two smooth connections which agree near
  the boundary have the same integral of the Pontryagin form.
* `Manifold.integral_pontryaginForm_eq_of_isParallelNearBoundary`.
* `Manifold.sub_eq_of_isSignature`: so the Pontryagin number of the framing computed through a
  bounding manifold depends only on the manifold and the signature used.
-/

open Set Module Filter MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable [MeasurableSpace BoundingModel] [BorelSpace BoundingModel]
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) W]
  [IsManifold boundingCorners ∞ W]
  {cov cov' : CovariantDerivative boundingCorners BoundingModel
    (fun x : W => TangentSpace boundingCorners x)}

omit [MeasurableSpace BoundingModel] [BorelSpace BoundingModel] [T2Space W] [CompactSpace W] in
/-- The connection forms of an affine combination of connections. -/
theorem connectionForm_affineCombination (f : W → ℝ) {c x : W}
    (hx : x ∈ (extChartAt boundingCorners c).source) :
    connectionForm (CovariantDerivative.affineCombination cov' cov f) c
        (extChartAt boundingCorners c x) =
      f x • connectionForm cov' c (extChartAt boundingCorners c x) +
        (1 - f x) • connectionForm cov c (extChartAt boundingCorners c x) := by
  refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun v => ?_
  simp only [add_apply, smul_apply, connectionForm_eq _ hx]
  show tangentCoordChange boundingCorners x c x
    (f x • cov' (coordField c v) x _ + (1 - f x) • cov (coordField c v) x _) = _
  erw [map_add, map_smul, map_smul]

omit [MeasurableSpace BoundingModel] [BorelSpace BoundingModel] [CompactSpace W] in
/-- Where the connection forms agree nearby the Pontryagin forms agree. -/
theorem pontryaginForm_sub_eq_zero
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivative cov' ∞) {K : Set W}
    (hK : IsClosed K)
    (heq : ∀ c' x : W, x ∈ (extChartAt boundingCorners c').source → x ∉ K →
      connectionForm cov' c' (extChartAt boundingCorners c' x) =
        connectionForm cov c' (extChartAt boundingCorners c' x)) {x : W} (hx : x ∉ K) :
    pontryaginForm cov' x - pontryaginForm cov x = 0 := by
  have hev : connectionForm cov' x =ᶠ[𝓝[range boundingCorners] (extChartAt boundingCorners x x)]
      connectionForm cov x := by
    have h1 : Tendsto (extChartAt boundingCorners x).symm
        (𝓝[range boundingCorners] (extChartAt boundingCorners x x)) (𝓝 x) := by
      have h := continuousAt_extChartAt_symm (I := boundingCorners) x
      rw [ContinuousAt, extChartAt_to_inv] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := boundingCorners) x,
      h1.eventually (hK.isOpen_compl.mem_nhds hx)] with z hz hz'
    have h := heq x _ ((extChartAt boundingCorners x).map_target hz) hz'
    rwa [(extChartAt boundingCorners x).right_inv hz] at h
  have hmem := extChartAt_target_subset_range x (mem_extChartAt_target (I := boundingCorners) x)
  have key : ∀ u : Fin 4 → BoundingModel,
      pontryaginDensity (clmTrace BoundingModel) (connectionForm cov' x) (range boundingCorners) u
          (extChartAt boundingCorners x x) =
        pontryaginDensity (clmTrace BoundingModel) (connectionForm cov x) (range boundingCorners) u
          (extChartAt boundingCorners x x) := fun u => by
    simp only [pontryaginDensity, localCurvature_congr hev hmem]
  refine ContinuousAlternatingMap.ext fun v => sub_eq_zero.2 ?_
  exact (pontryaginForm_apply hcov' x v).trans
    ((congrArg (fun r : ℝ => -(1 / (32 * Real.pi ^ 2)) * r) (key v)).trans
      (pontryaginForm_apply hcov x v).symm)

/-- A change of connection supported in a compact set of interior points of one chart does not
change the Pontryagin integral. -/
theorem integral_pontryaginForm_eq_of_eq_outside (o : Orientation boundingCorners W)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivative cov' ∞) {c : W} {K : Set W}
    (hK : IsCompact K) (hKc : K ⊆ (extChartAt boundingCorners c).source)
    (hKi : ∀ x ∈ K, boundingCorners.IsInteriorPoint x)
    (heq : ∀ c' x : W, x ∈ (extChartAt boundingCorners c').source → x ∉ K →
      connectionForm cov' c' (extChartAt boundingCorners c' x) =
        connectionForm cov c' (extChartAt boundingCorners c' x)) :
    integral boundingCorners o (pontryaginForm cov') =
      integral boundingCorners o (pontryaginForm cov) := by
  set α : (x : W) → TangentSpace boundingCorners x [⋀^Fin 4]→L[ℝ] ℝ :=
    fun x => pontryaginForm cov' x - pontryaginForm cov x
  have hP := continuousInCharts_pontryaginForm hcov
  have hP' := continuousInCharts_pontryaginForm hcov'
  have hα : ContinuousInCharts boundingCorners α := fun c' v => (hP' c' v).sub (hP c' v)
  have hk : 4 = finrank ℝ BoundingModel := by simp
  have hsum := integral_add_of_continuousInCharts boundingCorners o hP hα hk
  have he : (fun x => pontryaginForm cov x + α x) = pontryaginForm cov' :=
    funext fun x => add_sub_cancel _ _
  rw [he] at hsum
  suffices h : integral boundingCorners o α = 0 by rw [hsum, h, add_zero]
  have hzero : ∀ x ∉ K, α x = 0 := fun x hx =>
    pontryaginForm_sub_eq_zero hcov hcov' hK.isClosed heq hx
  set e := extChartAt boundingCorners c
  set U := interior e.target
  have hUt : U ⊆ e.target := interior_subset
  have hrange : ∀ z ∈ U, range boundingCorners ∈ 𝓝 z := fun z hz =>
    mem_of_superset (mem_interior_iff_mem_nhds.1 hz) (extChartAt_target_subset_range c)
  have hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, BoundingModel) boundingCorners e.symm z := fun z hz =>
    (mdifferentiableWithinAt_extChartAt_symm (hUt hz)).mdifferentiableAt (hrange z hz)
  have hKU : ∀ x ∈ K, e x ∈ U := fun x hx => by
    have hxs : x ∈ (chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) c).source
        :=
      by rw [← extChartAt_source boundingCorners c]; exact hKc hx
    exact (boundingCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ c) hxs).1 (hKi x hx)
  rw [integral_eq_setIntegral_of_null boundingCorners o hα hk (finBasis ℝ BoundingModel)
    isOpen_interior.measurableSet hg (e.symm.injOn.mono hUt) fun x => ?_]
  swap
  · refine measure_mono_null (fun y hy => ?_) measure_empty
    refine hy.2.2 ?_
    have hyK : (extChartAt boundingCorners x).symm y ∈ K := by
      by_contra h
      exact hy.2.1 (hzero _ h)
    exact ⟨_, hKU _ hyK, e.left_inv (hKc hyK)⟩
  set v : Fin 4 → BoundingModel := fun i => finBasis ℝ BoundingModel (Fin.cast hk i)
  set A := connectionForm cov c
  set A' := connectionForm cov' c
  set w : BoundingModel → ℝ := fun z =>
    frameSign (o.toFun (e.symm z)) (chartFrame boundingCorners c (e.symm z)) *
      -(1 / (32 * Real.pi ^ 2))
  rw [setIntegral_congr_fun isOpen_interior.measurableSet
    (g := fun z => w z * (pontryaginDensity (clmTrace BoundingModel) A' univ v z -
      pontryaginDensity (clmTrace BoundingModel) A univ v z)) fun z hz => ?_]
  · refine integral_pontryaginDensity_sub_eq_zero (clmTrace BoundingModel) clmTrace_mul_comm v _
      isOpen_interior (hK.image_of_continuousOn ((continuousOn_extChartAt c).mono hKc))
      (image_subset_iff.2 hKU) ((contDiffOn_connectionForm hcov c).mono hUt)
      ((contDiffOn_connectionForm hcov' c).mono hUt) (fun z hz hzK => ?_) (fun z hz => ?_)
    · have hx : e.symm z ∉ K := fun h => hzK ⟨_, h, e.right_inv (hUt hz)⟩
      have h := heq c _ (e.map_target (hUt hz)) hx
      rwa [e.right_inv (hUt hz)] at h
    · filter_upwards [(hg z hz).continuousAt.eventually
        (frameSign_chartFrame_eventuallyEq boundingCorners o (e.map_target (hUt hz)))] with y hy
      show frameSign _ _ * _ = frameSign _ _ * _
      rw [hy]
  have hsrc : e.symm z ∈
      (chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) c).source := by
    rw [← extChartAt_source boundingCorners c]
    exact e.map_target (hUt hz)
  have hDg : mfderiv 𝓘(ℝ, BoundingModel) boundingCorners e.symm z =
      tangentCoordChange boundingCorners c (e.symm z) (e.symm z) := by
    have h := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := boundingCorners) hsrc
    rw [e.right_inv (hUt hz)] at h
    rw [← h, mfderivWithin_of_mem_nhds (hrange z hz)]
  have hxs : e.symm z ∈ e.source := e.map_target (hUt hz)
  have hu : ∀ B : BoundingModel → BoundingModel →L[ℝ] BoundingModel →L[ℝ] BoundingModel,
      pontryaginDensity (clmTrace BoundingModel) B (range boundingCorners) v z =
        pontryaginDensity (clmTrace BoundingModel) B univ v z := fun B => by
    simp only [pontryaginDensity, localCurvature, fderivWithin_univ,
      fderivWithin_of_mem_nhds (hrange z hz)]
  rw [hDg]
  show frameSign (o.toFun (e.symm z)) (chartFrame boundingCorners c (e.symm z)) *
      (pontryaginForm cov' (e.symm z) (fun i => tangentCoordChange boundingCorners c (e.symm z)
        (e.symm z) (v i)) - pontryaginForm cov (e.symm z) (fun i => tangentCoordChange
          boundingCorners c (e.symm z) (e.symm z) (v i))) = _
  rw [pontryaginForm_apply_chart hcov' hxs, pontryaginForm_apply_chart hcov hxs,
    e.right_inv (hUt hz), hu, hu]
  show frameSign _ _ * _ = frameSign _ _ * _ * _
  ring

/-- **The Pontryagin integral depends on the connection near the boundary alone.** -/
theorem integral_pontryaginForm_eq_of_boundary_subset (o : Orientation boundingCorners W)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivative cov' ∞) {U : Set W} (hU : IsOpen U)
    (hb : boundingCorners.boundary W ⊆ U)
    (hnear : ∀ c x : W, x ∈ (extChartAt boundingCorners c).source → x ∈ U →
      connectionForm cov' c (extChartAt boundingCorners c x) =
        connectionForm cov c (extChartAt boundingCorners c x)) :
    integral boundingCorners o (pontryaginForm cov') =
      integral boundingCorners o (pontryaginForm cov) := by
  classical
  set ρ := (chartPartition boundingCorners W).1
  have hsub : ρ.toPartitionOfUnity.IsSubordinate
      fun c : W => (extChartAt boundingCorners c).source :=
    chartPartition_isSubordinate boundingCorners
  let f : Finset W → W → ℝ := fun T x => ∑ c ∈ T, ρ c x
  let C : Finset W → CovariantDerivative boundingCorners BoundingModel
      (fun x : W => TangentSpace boundingCorners x) := fun T =>
    CovariantDerivative.affineCombination cov' cov (f T)
  have hf : ∀ T, ContMDiff boundingCorners 𝓘(ℝ) ∞ (f T) := fun T =>
    contMDiff_finsetSum fun c _ => (ρ c).contMDiff
  have hC : ∀ T, CovariantDerivative.ContMDiffCovariantDerivative (C T) ∞ := fun T =>
    CovariantDerivative.ContMDiffCovariantDerivative.affineCombination cov' cov (hf T) hcov' hcov
  have hstep : ∀ T, integral boundingCorners o (pontryaginForm (C T)) =
      integral boundingCorners o (pontryaginForm cov) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      have h0 : C ∅ = cov := CovariantDerivative.ext (funext fun s => funext fun x => by
        simp [C, f])
      rw [h0]
    | insert a T ha ih =>
      rw [← ih]
      refine integral_pontryaginForm_eq_of_eq_outside o (hC T) (hC _) (c := a)
        (K := tsupport (ρ a) ∩ Uᶜ)
        ((isClosed_tsupport _).inter hU.isClosed_compl).isCompact
        (inter_subset_left.trans (hsub a)) (fun x hx => ?_) (fun c' x hx hxK => ?_)
      · exact (boundingCorners.isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hx' => hx.2 (hb hx')
      · rw [connectionForm_affineCombination _ hx, connectionForm_affineCombination _ hx]
        by_cases hN : x ∈ U
        · rw [hnear c' x hx hN]
          module
        · have h0 : ρ a x = 0 := image_eq_zero_of_notMem_tsupport fun ht => hxK ⟨ht, hN⟩
          simp only [f, Finset.sum_insert ha, h0, zero_add]
  set S := (ρ.locallyFinite.finite_nonempty_of_compact).toFinset
  have hone : ∀ x, f S x = 1 := fun x => by
    refine (finsum_eq_sum_of_support_subset _ fun c hc => ?_).symm.trans (ρ.sum_eq_one (mem_univ x))
    exact (Set.Finite.mem_toFinset _).2 ⟨x, hc⟩
  have h1 : C S = cov' := CovariantDerivative.ext (funext fun s => funext fun x => by
    simp [C, hone x])
  rw [← h1]
  exact hstep S

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **The Pontryagin integral relative to a framing does not depend on the connection.** -/
theorem integral_pontryaginForm_eq_of_isParallelNearBoundary (B : BordismB.Bounding (𝓡 3) M o)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ)
    {cov cov' : CovariantDerivative boundingCorners BoundingModel
      (fun x : B.carrier => TangentSpace boundingCorners x)}
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivative cov' ∞)
    (h : IsParallelNearBoundary B τ cov) (h' : IsParallelNearBoundary B τ cov') :
    integral boundingCorners B.orientation (pontryaginForm cov') =
      integral boundingCorners B.orientation (pontryaginForm cov) := by
  obtain ⟨ε, hε, hnear⟩ := connectionForm_eq_of_isParallelNearBoundary B hτ h h'
  exact integral_pontryaginForm_eq_of_boundary_subset B.orientation hcov hcov'
    (isOpen_collarNhd B ε) (boundary_subset_collarNhd B hε) hnear

/-- The Pontryagin numbers of a framing computed through one bounding manifold differ by three
times the difference of the signatures used. -/
theorem sub_eq_of_isSignature (B : BordismB.Bounding (𝓡 3) M o)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ)
    {cov cov' : CovariantDerivative boundingCorners BoundingModel
      (fun x : B.carrier => TangentSpace boundingCorners x)}
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivative cov' ∞)
    (h : IsParallelNearBoundary B τ cov) (h' : IsParallelNearBoundary B τ cov') (s s' : ℤ) :
    (integral boundingCorners B.orientation (pontryaginForm cov') - 3 * (s' : ℝ)) -
        (integral boundingCorners B.orientation (pontryaginForm cov) - 3 * (s : ℝ)) =
      3 * ((s : ℝ) - s') := by
  rw [integral_pontryaginForm_eq_of_isParallelNearBoundary B hτ hcov hcov' h h']
  ring

end Manifold

end
