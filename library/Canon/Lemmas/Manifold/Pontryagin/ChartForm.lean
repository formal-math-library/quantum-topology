/-
The connection form and the Pontryagin form of a connection in a chart.
-/
import Canon.Lemmas.Manifold.Pontryagin.Transform
import Canon.Manifold.FramingNumber
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The Pontryagin form in any chart

The Pontryagin form of a connection on the tangent bundle of a four-manifold with boundary is
defined at each point in the chart at that point.  For a smooth connection:

* `Manifold.cov_apply_coordinates`: a covariant derivative in a chart is `d + A`;
* `Manifold.contDiffOn_connectionForm`: the connection form of every chart is smooth;
* `Manifold.pontryaginForm_apply_chart`: the Pontryagin form in any chart is the integrand of
  the connection form of that chart;
* `Manifold.continuousInCharts_pontryaginForm`: the Pontryagin form is continuous in charts.
-/

open Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The model with corners of a bounding manifold of a three-manifold. -/
abbrev boundingCorners : ModelWithCorners ℝ BoundingModel
    (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) :=
  (𝓡∂ 1).prod (𝓡 3)

/-- The standard determinant form of the model space is the determinant of its standard basis. -/
theorem boundingVolume_apply (v : Fin 4 → BoundingModel) :
    boundingVolume v = boundingBasis.det v := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : boundingVolume ⇑boundingBasis = 1 := by
    show (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.volumeForm
      (fun i => boundingBasis.equiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (Equiv.refl _)
        (boundingBasis i)) = 1
    simp only [Basis.equiv_apply, Equiv.refl_apply]
    rw [_root_.Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 4) ℝ) rfl,
      Basis.det_self]
  have h := DFunLike.congr_fun
    (boundingVolume.toAlternatingMap.eq_smul_basis_det boundingBasis) v
  refine h.trans ?_
  show boundingVolume ⇑boundingBasis * boundingBasis.det v = _
  rw [h1, one_mul]

variable {W : Type} [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W]

/-- The changes of coordinates of tangent vectors are smooth. -/
theorem contMDiffOn_tangentCoordChange (c d : W) :
    ContMDiffOn boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] BoundingModel) ∞ (tangentCoordChange
        boundingCorners c d)
      ((extChartAt boundingCorners c).source ∩ (extChartAt boundingCorners d).source) := by
  have : IsManifold boundingCorners (∞ + 1) W := inferInstanceAs (IsManifold boundingCorners ∞ W)
  have h := (tangentBundleCore boundingCorners W).contMDiffOn_coordChange (n := ∞) boundingCorners
    (h := tangentBundleCore.isContMDiff) (achart _ c) (achart _ d)
  simpa only [tangentBundleCore_baseSet, coe_achart, ← extChartAt_source boundingCorners] using! h

/-- The vector field with constant coordinates `v` in the chart at `c`. -/
def coordField (c : W) (v : BoundingModel) (q : W) : TangentSpace boundingCorners q :=
  tangentCoordChange boundingCorners c q q v

/-- A vector field is smooth near a point of a chart when its coordinates in the chart are. -/
theorem contMDiffAt_coordinates {c p : W} (hp : p ∈ (extChartAt boundingCorners c).source)
    {f : W → BoundingModel} (hf : ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel) ∞ f p) :
    ContMDiffAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel)) ∞
      (fun q => Bundle.TotalSpace.mk' BoundingModel q (coordField c (f q) q)) p := by
  rw [Bundle.contMDiffAt_section]
  have hmem : (extChartAt boundingCorners c).source ∩ (extChartAt boundingCorners p).source ∈ 𝓝 p :=
    Filter.inter_mem (extChartAt_source_mem_nhds' hp) (extChartAt_source_mem_nhds p)
  refine (((contMDiffOn_tangentCoordChange c p).contMDiffAt hmem).clm_apply
      hf).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with q hq
  show tangentCoordChange boundingCorners q p q (tangentCoordChange boundingCorners c q q (f q)) = _
  exact tangentCoordChange_comp ⟨⟨hq.1, mem_extChartAt_source q⟩, hq.2⟩

/-- The vector fields with constant coordinates are differentiable on the chart. -/
theorem mdifferentiableAt_coordField {c p : W} (hp : p ∈ (extChartAt boundingCorners c).source)
    (v : BoundingModel) :
    MDifferentiableAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel))
      (fun q => Bundle.TotalSpace.mk' BoundingModel q (coordField c v q)) p :=
  (contMDiffAt_coordinates hp (f := fun _ => v) contMDiffAt_const).mdifferentiableAt (by simp)

/-- The differential of a function in a chart. -/
theorem mvfderiv_tangentCoordChange {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c p : W} (hp : p ∈ (extChartAt boundingCorners c).source) {f : W → F}
    (hf : MDifferentiableAt boundingCorners 𝓘(ℝ, F) f p) (w : BoundingModel) :
    mvfderiv boundingCorners f p (tangentCoordChange boundingCorners c p p w) =
      fderivWithin ℝ (f ∘ (extChartAt boundingCorners c).symm) (range boundingCorners) (extChartAt
          boundingCorners c p) w := by
  set e := extChartAt boundingCorners c
  set e' := extChartAt boundingCorners p
  have hp' : p ∈ e'.source := mem_extChartAt_source p
  have hF := hf.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp] at hF
  have hΦ := hasFDerivWithinAt_tangentCoordChange (I := boundingCorners) (x := c) (y := p) (z := p)
      ⟨hp, hp'⟩
  have hz : e'  ((e).symm (e p)) = e' p := by rw [e.left_inv hp]
  have hmem : ∀ᶠ y in 𝓝[range boundingCorners] (e p), e.symm y ∈ e'.source ∧ e' (e.symm y) ∈ range
      boundingCorners := by
    have h1 : Tendsto e.symm (𝓝[range boundingCorners] (e p)) (𝓝 p) := by
      have h := continuousAt_extChartAt_symm' (I := boundingCorners) hp
      rw [ContinuousAt, e.left_inv hp] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually (extChartAt_source_mem_nhds (I := boundingCorners) p)] with y hy
    exact ⟨hy, extChartAt_target_subset_range p (e'.map_source hy)⟩
  have hc : (e' ∘ e.symm) (e p) = e' p := hz
  have ht : Tendsto (e' ∘ e.symm) (𝓝[range boundingCorners] (e p))
      (𝓝[range boundingCorners] ((e' ∘ e.symm) (e p))) :=
    tendsto_nhdsWithin_iff.2 ⟨hΦ.continuousWithinAt.tendsto, hmem.mono fun y hy => hy.2⟩
  have hF' : HasFDerivWithinAt (f ∘ e'.symm) (show BoundingModel →L[ℝ] F from
      mfderiv boundingCorners 𝓘(ℝ, F) f p) (range boundingCorners) ((e' ∘ e.symm) (e p)) := by
    rw [hc]; exact hF
  have hcomp := HasFDerivWithinAt.comp_of_tendsto (G := F) (e p) hF' hΦ ht
  have heq : f ∘ e.symm =ᶠ[𝓝[range boundingCorners] (e p)] (f ∘ e'.symm) ∘ (e' ∘ e.symm) :=
    hmem.mono fun y hy => (congrArg f (e'.left_inv hy.1)).symm
  have h := hcomp.congr_of_eventuallyEq heq (by
    show f (e.symm (e p)) = f (e'.symm (e' (e.symm (e p))))
    rw [e.left_inv hp, e'.left_inv hp'])
  rw [h.fderivWithin (boundingCorners.uniqueDiffOn _ (extChartAt_target_subset_range c
      (e.map_source hp)))]
  rfl

variable (cov : CovariantDerivative boundingCorners BoundingModel (fun x : W => TangentSpace
    boundingCorners x))

/-- The connection one-form in the chart at `c`, with values in the continuous endomorphisms. -/
def connectionForm (c : W) (z : BoundingModel) :
    BoundingModel →L[ℝ] BoundingModel →L[ℝ] BoundingModel :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => LinearMap.toContinuousLinearMap (christoffelOneForm cov c z w)
      map_add' := fun w w' => by
        rw [← map_add]
        refine congrArg _ (boundingBasis.ext fun j => ?_)
        simp only [christoffelOneForm, LinearMap.add_apply, Basis.constr_basis]
        erw [map_add, map_add, map_add]
      map_smul' := fun r w => by
        rw [RingHom.id_apply, ← map_smul]
        refine congrArg _ (boundingBasis.ext fun j => ?_)
        simp only [christoffelOneForm, LinearMap.smul_apply, Basis.constr_basis]
        erw [map_smul, map_smul, map_smul] }

/-- The connection form as continuous map applies as the one-form of the chart. -/
theorem connectionForm_apply (c : W) (z w v : BoundingModel) :
    connectionForm cov c z w v = christoffelOneForm cov c z w v := rfl

/-- The connection form at a point of the chart on basis vectors. -/
theorem connectionForm_basis {c p : W} (hp : p ∈ (extChartAt boundingCorners c).source) (w :
    BoundingModel)
    (j : Fin 4) :
    connectionForm cov c (extChartAt boundingCorners c p) w (boundingBasis j) =
      tangentCoordChange boundingCorners p c p (cov (coordField c (boundingBasis j)) p
        (tangentCoordChange boundingCorners c p p w)) := by
  rw [connectionForm_apply, christoffelOneForm, Basis.constr_basis, (extChartAt boundingCorners
      c).left_inv hp]
  rfl

/-- **A covariant derivative in a chart is `d + A`.** -/
theorem cov_apply_coordinates {c p : W} (hp : p ∈ (extChartAt boundingCorners c).source)
    {f : W → BoundingModel} (hf : MDifferentiableAt boundingCorners 𝓘(ℝ, BoundingModel) f p)
    {s : (x : W) → TangentSpace boundingCorners x}
    (hs : ∀ᶠ q in 𝓝 p, s q = tangentCoordChange boundingCorners c q q (f q))
    (hsd : MDifferentiableAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel))
      (fun q => Bundle.TotalSpace.mk' BoundingModel q (s q)) p)
    (w : BoundingModel) :
    tangentCoordChange boundingCorners p c p (cov s p (tangentCoordChange boundingCorners c p p w))
        =
      fderivWithin ℝ (f ∘ (extChartAt boundingCorners c).symm) (range boundingCorners) (extChartAt
          boundingCorners c p) w +
        connectionForm cov c (extChartAt boundingCorners c p) w (f p) := by
  classical
  let π : Fin 4 → BoundingModel →L[ℝ] ℝ := fun k =>
    (boundingBasis.coord k).toContinuousLinearMap
  let g : Fin 4 → W → ℝ := fun k q => π k (f q)
  have hg : ∀ k, MDifferentiableAt boundingCorners 𝓘(ℝ) (g k) p := fun k =>
    ((π k).differentiableAt.comp_mdifferentiableAt hf :)
  let σ : Fin 4 → (x : W) → TangentSpace boundingCorners x := fun k => g k • coordField c
      (boundingBasis k)
  have hσ : ∀ k, MDifferentiableAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel))
      (fun q => Bundle.TotalSpace.mk' BoundingModel q (σ k q)) p := fun k =>
    (hg k).smul_section (mdifferentiableAt_coordField hp _)
  have hcoord : ∀ q, s q = tangentCoordChange boundingCorners c q q (f q) → s q = (∑ k, σ k) q := by
    intro q hq
    rw [hq, Finset.sum_apply]
    conv_lhs => rw [← boundingBasis.sum_repr (f q), map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  have hsumd : ∀ T : Finset (Fin 4), MDifferentiableAt boundingCorners (boundingCorners.prod 𝓘(ℝ,
      BoundingModel))
        (fun q => Bundle.TotalSpace.mk' BoundingModel q ((∑ k ∈ T, σ k) q)) p ∧
      cov (∑ k ∈ T, σ k) p = ∑ k ∈ T, cov (σ k) p := by
    intro T
    induction T using Finset.induction with
    | empty =>
      simpa using! (Bundle.contMDiff_zeroSection ℝ
        (TangentSpace boundingCorners (M := W)) (n := ∞)).mdifferentiableAt (x := p) (by simp)
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨mdifferentiableAt_add_section (hσ a) ih.1,
        by rw [cov.isCovariantDerivativeOnUniv.add (hσ a) ih.1, ih.2]⟩
  have hcov : cov s p = ∑ k, cov (σ k) p := by
    rw [← (hsumd Finset.univ).2]
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hsd (hsumd Finset.univ).1
      Filter.univ_mem (hs.mono hcoord)
  set X := tangentCoordChange boundingCorners c p p w
  have hval : ∀ k, tangentCoordChange boundingCorners p c p (cov (σ k) p X) =
      mvfderiv boundingCorners (g k) p X • boundingBasis k +
        g k p • connectionForm cov c (extChartAt boundingCorners c p) w (boundingBasis k) := by
    intro k
    rw [cov.isCovariantDerivativeOnUniv.leibniz (mdifferentiableAt_coordField hp _) (hg k),
      connectionForm_basis cov hp]
    have hback : tangentCoordChange boundingCorners p c p (coordField c (boundingBasis k) p) =
        boundingBasis k :=
      (tangentCoordChange_comp ⟨⟨hp, mem_extChartAt_source p⟩, hp⟩).trans
        (tangentCoordChange_self hp)
    show tangentCoordChange boundingCorners p c p (g k p • cov (coordField c (boundingBasis k)) p X
        +
      mvfderiv boundingCorners (g k) p X • coordField c (boundingBasis k) p) = _
    erw [map_add, map_smul, map_smul, hback]
    exact add_comm _ _
  rw [hcov, ← mvfderiv_tangentCoordChange hp hf w]
  erw [sum_apply, map_sum]
  rw [Finset.sum_congr rfl fun k _ => hval k, Finset.sum_add_distrib]
  congr 1
  · have hfz : DifferentiableWithinAt ℝ (f ∘ (extChartAt boundingCorners c).symm)
        (range boundingCorners) (extChartAt boundingCorners c p) := by
      refine (MDifferentiableAt.comp_mdifferentiableWithinAt (extChartAt boundingCorners c p) ?_
        (mdifferentiableWithinAt_extChartAt_symm
          ((extChartAt boundingCorners c).map_source hp))).differentiableWithinAt
      rwa [(extChartAt boundingCorners c).left_inv hp]
    have hd : ∀ k, mvfderiv boundingCorners (g k) p X = π k (mvfderiv boundingCorners f p X) :=
      fun k => by
        rw [mvfderiv_tangentCoordChange hp (hg k) w, mvfderiv_tangentCoordChange hp hf w]
        exact congrArg (fun L : BoundingModel →L[ℝ] ℝ => L w)
          (((π k).hasFDerivAt.comp_hasFDerivWithinAt _ hfz.hasFDerivWithinAt).fderivWithin
            (boundingCorners.uniqueDiffOn _ (extChartAt_target_subset_range c
              ((extChartAt boundingCorners c).map_source hp))))
    rw [Finset.sum_congr rfl fun k _ => congrArg (· • boundingBasis k) (hd k)]
    exact boundingBasis.sum_repr _
  · conv_rhs => rw [← boundingBasis.sum_repr (f p), map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).symm

/-- The connection form at any vector of coordinates. -/
theorem connectionForm_eq {c p : W} (hp : p ∈ (extChartAt boundingCorners c).source) (w v :
    BoundingModel) :
    connectionForm cov c (extChartAt boundingCorners c p) w v =
      tangentCoordChange boundingCorners p c p (cov (coordField c v) p (tangentCoordChange
          boundingCorners c p p w)) := by
  have h := cov_apply_coordinates cov hp (f := fun _ => v) mdifferentiableAt_const
    (.of_forall fun _ => rfl) (mdifferentiableAt_coordField hp v) w
  simpa [Function.comp_def] using! h.symm

variable [T2Space W] {cov}

/-- **The connection forms of a smooth connection are smooth.** -/
theorem contDiffOn_connectionForm
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (c : W) :
    ContDiffOn ℝ ∞ (connectionForm cov c) (extChartAt boundingCorners c).target := by
  refine contDiffOn_clm_apply.2 fun w => contDiffOn_clm_apply.2 fun v => ?_
  rw [← contMDiffOn_iff_contDiffOn]
  suffices h : ∀ p ∈ (extChartAt boundingCorners c).source, ContMDiffAt boundingCorners 𝓘(ℝ,
      BoundingModel) ∞
      (fun q => connectionForm cov c (extChartAt boundingCorners c q) w v) p by
    intro z hz
    refine (((h _ ((extChartAt boundingCorners c).map_target hz)).comp_contMDiffWithinAt z
      (contMDiffOn_extChartAt_symm c z hz))).congr (fun y hy => ?_) ?_
    · simp only [Function.comp_apply, (extChartAt boundingCorners c).right_inv hy]
    · simp only [Function.comp_apply, (extChartAt boundingCorners c).right_inv hz]
  intro x hx
  obtain ⟨ψ, -, hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := boundingCorners) x).mem_iff.1
    (extChartAt_source_mem_nhds' hx)
  set s : (q : W) → TangentSpace boundingCorners q := fun q => ψ q • coordField c v q
  have hs : ContMDiff boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel)) ∞
      (fun q => Bundle.TotalSpace.mk' BoundingModel q (s q)) := by
    intro q
    by_cases hq : q ∈ tsupport (ψ : W → ℝ)
    · exact (ψ.contMDiff q).smul_section (contMDiffAt_coordinates (hψ hq) contMDiffAt_const)
    · refine (Bundle.contMDiff_zeroSection ℝ (TangentSpace boundingCorners (M := W))
        q).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hq] with y hy
      show Bundle.TotalSpace.mk' BoundingModel y (s y) = Bundle.zeroSection _ _ y
      simp only [s, hy, Pi.zero_apply, zero_smul]
      rfl
  have hL := contMDiffOn_univ.1 (hcov.contMDiff.contMDiff (σ := s)
    (contMDiffOn_univ.2 (hs.of_le (by simp)))) x
  rw [contMDiffAt_hom_bundle] at hL
  have hsx : ∀ᶠ q in 𝓝 x, ψ q = 1 := ψ.eventuallyEq_one
  have hmem : (extChartAt boundingCorners c).source ∩ (extChartAt boundingCorners x).source ∈ 𝓝 x :=
    Filter.inter_mem (extChartAt_source_mem_nhds' hx) (extChartAt_source_mem_nhds x)
  have hmem' : (extChartAt boundingCorners x).source ∩ (extChartAt boundingCorners c).source ∈ 𝓝 x
      := by
    rwa [inter_comm]
  refine (((contMDiffOn_tangentCoordChange x c).contMDiffAt hmem').clm_apply
    (hL.2.clm_apply (ContMDiffAt.clm_apply (g := tangentCoordChange boundingCorners c x) (f := fun
        _ => w)
      ((contMDiffOn_tangentCoordChange c x).contMDiffAt hmem)
          contMDiffAt_const))).congr_of_eventuallyEq ?_
  filter_upwards [hmem, hsx.eventually_nhds] with q hq hq1
  have hcovq : cov s q = cov (coordField c v) q :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq ((hs q).mdifferentiableAt (by simp))
      (mdifferentiableAt_coordField hq.1 v) Filter.univ_mem
      (hq1.mono fun y hy => by simp only [s, hy, one_smul])
  rw [connectionForm_eq cov hq.1, ← hcovq]
  show _ = tangentCoordChange boundingCorners x c q ((ContinuousLinearMap.inCoordinates
      BoundingModel
    (TangentSpace boundingCorners) BoundingModel (TangentSpace boundingCorners) x q x q (cov s q))
      (tangentCoordChange boundingCorners c x q w))
  have hqx : q ∈ (chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) x).source :=
    by simpa [extChartAt_source] using hq.2
  rw [show ContinuousLinearMap.inCoordinates BoundingModel (TangentSpace boundingCorners)
      BoundingModel
      (TangentSpace boundingCorners) x q x q (cov s q) = _ from
    ((tangentBundleCore boundingCorners W).inCoordinates_eq (tangentBundleCore boundingCorners W)
      (show BoundingModel →L[ℝ] BoundingModel from cov s q) hqx hqx)]
  show _ = tangentCoordChange boundingCorners x c q (tangentCoordChange boundingCorners q x q
    (cov s q (tangentCoordChange boundingCorners x q q (tangentCoordChange boundingCorners c x q
        w))))
  erw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source q, hq.2⟩, hq.1⟩,
    tangentCoordChange_comp ⟨⟨hq.1, hq.2⟩, mem_extChartAt_source q⟩]

variable (cov)

omit [T2Space W] in
/-- The curvature in the chart at a point, as a continuous endomorphism. -/
theorem chartCurvature_eq (x : W)
    (hA : DifferentiableWithinAt ℝ (connectionForm cov x) (range boundingCorners) (extChartAt
        boundingCorners x x))
    (a b : BoundingModel) :
    chartCurvature cov x a b =
      (localCurvature (connectionForm cov x) (range boundingCorners)
        (extChartAt boundingCorners x x) a b).toLinearMap := by
  have hu : UniqueDiffWithinAt ℝ (range boundingCorners) (extChartAt boundingCorners x x) :=
    boundingCorners.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))
  refine boundingBasis.ext fun j => ?_
  rw [chartCurvature, Basis.constr_basis]
  have hd : ∀ p q : BoundingModel, fderivWithin ℝ
      (fun z => christoffelOneForm cov x z q (boundingBasis j)) (range boundingCorners) (extChartAt
          boundingCorners x x) p =
      fderivWithin ℝ (connectionForm cov x) (range boundingCorners) (extChartAt boundingCorners x
          x) p q (boundingBasis j) := by
    intro p q
    have h := ((hA.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const q _ _)).clm_apply
      (hasFDerivWithinAt_const (boundingBasis j) _ _)).fderivWithin hu
    refine (congrArg (fun L => L p) h).trans ?_
    simp
  rw [hd, hd]
  rfl

variable {cov}

/-- The connection form of a smooth connection is differentiable within the coordinates. -/
theorem differentiableWithinAt_connectionForm
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) {c p : W}
    (hp : p ∈ (extChartAt boundingCorners c).source) :
    DifferentiableWithinAt ℝ (connectionForm cov c) (range boundingCorners) (extChartAt
        boundingCorners c p) :=
  ((contDiffOn_connectionForm hcov c _ ((extChartAt boundingCorners c).map_source
      hp)).differentiableWithinAt
    (by simp)).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin' hp)

/-- The Pontryagin form at a point on any four vectors, in the chart at the point. -/
theorem pontryaginForm_apply
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (x : W)
    (v : Fin 4 → BoundingModel) :
    pontryaginForm cov x v = -(1 / (32 * Real.pi ^ 2)) * pontryaginDensity
      (clmTrace BoundingModel) (connectionForm cov x) (range boundingCorners) v (extChartAt
          boundingCorners x x) := by
  rw [pontryaginDensity_eq_det _ _ _ boundingBasis]
  show (_ • boundingVolume) v = _
  rw [ContinuousAlternatingMap.smul_apply, boundingVolume_apply, smul_eq_mul]
  have hA := differentiableWithinAt_connectionForm hcov (mem_extChartAt_source (I :=
      boundingCorners) x)
  simp only [chartCurvature_eq cov x hA]
  rw [mul_assoc]
  rfl

/-- **The Pontryagin form in any chart.** -/
theorem pontryaginForm_apply_chart
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) {c x : W}
    (hx : x ∈ (extChartAt boundingCorners c).source) (v : Fin 4 → BoundingModel) :
    pontryaginForm cov x (fun i => tangentCoordChange boundingCorners c x x (v i)) =
      -(1 / (32 * Real.pi ^ 2)) * pontryaginDensity (clmTrace BoundingModel)
        (connectionForm cov c) (range boundingCorners) v (extChartAt boundingCorners c x) := by
  refine (pontryaginForm_apply hcov x _).trans (congrArg _ ?_)
  set e := extChartAt boundingCorners c
  set e' := extChartAt boundingCorners x
  have hxx : x ∈ e'.source := mem_extChartAt_source x
  set Φ := e' ∘ e.symm
  have hz : e x ∈ range boundingCorners := extChartAt_target_subset_range c (e.map_source hx)
  have hΦz : Φ (e x) = e' x := congrArg e' (e.left_inv hx)
  have hsmooth : ContDiffWithinAt ℝ 3 Φ (range boundingCorners) (e x) :=
    (contDiffWithinAt_ext_coord_change (n := ∞) x c (by
      refine ⟨e.map_source hx, ?_⟩
      show e.symm (e x) ∈ e'.source
      rw [e.left_inv hx]; exact hxx)).of_le (WithTop.coe_le_coe.2 le_top)
  have hev : ∀ᶠ y in 𝓝[range boundingCorners] (e x), y ∈ e.target ∧ e.symm y ∈ e'.source := by
    have h1 : Tendsto e.symm (𝓝[range boundingCorners] (e x)) (𝓝 x) := by
      have h := continuousAt_extChartAt_symm' (I := boundingCorners) hx
      rw [ContinuousAt, e.left_inv hx] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact (eventually_mem_set.2 (extChartAt_target_mem_nhdsWithin' hx)).and
      (h1.eventually (extChartAt_source_mem_nhds x))
  have hJ : ∀ y, y ∈ e.target → fderivWithin ℝ Φ (range boundingCorners) y =
      tangentCoordChange boundingCorners c x (e.symm y) := fun y hy => by
    rw [tangentCoordChange_def, e.right_inv hy]
  have hJz : fderivWithin ℝ Φ (range boundingCorners) (e x) = tangentCoordChange boundingCorners c
      x x := by
    rw [hJ _ (e.map_source hx), e.left_inv hx]
  let J : BoundingModel ≃L[ℝ] BoundingModel := ContinuousLinearEquiv.equivOfInverse
    (tangentCoordChange boundingCorners c x x) (tangentCoordChange boundingCorners x c x)
    (fun v => (tangentCoordChange_comp ⟨⟨hx, hxx⟩, hx⟩).trans (tangentCoordChange_self hx))
    (fun v => (tangentCoordChange_comp ⟨⟨hxx, hx⟩, hxx⟩).trans (tangentCoordChange_self hxx))
  have hA' : DifferentiableWithinAt ℝ (connectionForm cov x) (range boundingCorners) (Φ (e x)) := by
    rw [hΦz]; exact differentiableWithinAt_connectionForm hcov hxx
  have key := pontryaginDensity_transform boundingCorners.uniqueDiffOn hz
    (boundingCorners.range_subset_closure_interior hz) hsmooth
    (hev.mono fun y hy => extChartAt_target_subset_range x (e'.map_source hy.2))
    (differentiableWithinAt_connectionForm hcov hx) hA' ?_ J (fun u => by rw [hJz]; rfl) v
  · rw [hΦz] at key
    exact key
  filter_upwards [hev, eventually_eventually_nhdsWithin.2 hev, self_mem_nhdsWithin]
    with y hy hy' hyR w u
  set p := e.symm y
  have hp : p ∈ e.source := e.map_target hy.1
  have hep : e p = y := e.right_inv hy.1
  have hpp : p ∈ (extChartAt boundingCorners p).source := mem_extChartAt_source p
  have hf : MDifferentiableAt boundingCorners 𝓘(ℝ, BoundingModel)
      (fun q => tangentCoordChange boundingCorners c x q u) p :=
    (((contMDiffOn_tangentCoordChange c x).contMDiffAt (Filter.inter_mem
      (extChartAt_source_mem_nhds' hp) (extChartAt_source_mem_nhds' hy.2))).clm_apply
        contMDiffAt_const).mdifferentiableAt (by simp)
  have hs : ∀ᶠ q in 𝓝 p, coordField c u q =
      tangentCoordChange boundingCorners x q q (tangentCoordChange boundingCorners c x q u) := by
    filter_upwards [extChartAt_source_mem_nhds' hp, extChartAt_source_mem_nhds' hy.2] with q h1 h2
    exact (tangentCoordChange_comp ⟨⟨h1, h2⟩, mem_extChartAt_source q⟩).symm
  have key2 := cov_apply_coordinates cov hy.2 hf hs (mdifferentiableAt_coordField hp u)
    (tangentCoordChange boundingCorners c x p w)
  rw [← mvfderiv_tangentCoordChange hy.2 hf, tangentCoordChange_comp ⟨⟨hp, hy.2⟩, hpp⟩,
    mvfderiv_tangentCoordChange hp hf, hep] at key2
  rw [hJ y hy.1]
  have hD : fderivWithin ℝ (fderivWithin ℝ Φ (range boundingCorners)) (range boundingCorners) y w u
      =
      fderivWithin ℝ ((fun q => tangentCoordChange boundingCorners c x q u) ∘ e.symm) (range
          boundingCorners) y w := by
    have hu := boundingCorners.uniqueDiffOn y hyR
    have hcJ : ContDiffWithinAt ℝ 2 (fderivWithin ℝ Φ (range boundingCorners)) (range
        boundingCorners) y :=
      ((contDiffWithinAt_ext_coord_change (n := ∞) x c ⟨hy.1, hy.2⟩).of_le
        (WithTop.coe_le_coe.2 le_top : ((3 : ℕ∞) : WithTop ℕ∞) ≤ ∞)).fderivWithin_right
          boundingCorners.uniqueDiffOn (by norm_num) hyR
    have h := ((hcJ.differentiableWithinAt (by norm_num)).hasFDerivWithinAt.clm_apply
      (hasFDerivWithinAt_const u y (range boundingCorners))).fderivWithin hu
    have heq : ((fun q => tangentCoordChange boundingCorners c x q u) ∘ e.symm) =ᶠ[𝓝[range
        boundingCorners] y]
        fun y' => fderivWithin ℝ Φ (range boundingCorners) y' u :=
      hy'.mono fun y' h => by simp only [Function.comp_apply, hJ y' h.1]
    rw [heq.fderivWithin_eq_of_mem hyR, h]
    simp
  rw [hD]
  refine Eq.trans ?_ key2
  rw [← hep, connectionForm_eq cov hp, e.left_inv hp]
  exact tangentCoordChange_comp ⟨⟨hpp, hp⟩, hy.2⟩

/-- **The Pontryagin form of a smooth connection is continuous in charts.** -/
theorem continuousInCharts_pontryaginForm
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) :
    ContinuousInCharts boundingCorners (pontryaginForm cov) := by
  intro c v
  have hP := continuousOn_pontryaginDensity (clmTrace BoundingModel) boundingCorners.uniqueDiffOn
    (extChartAt_target_subset_range c) (fun z hz => extChartAt_target_mem_nhdsWithin_of_mem hz)
    (contDiffOn_connectionForm hcov c) v
  refine (((continuousOn_const (c := -(1 / (32 * Real.pi ^ 2)))).mul hP).comp
      (continuousOn_extChartAt c)
    (extChartAt boundingCorners c).mapsTo).congr fun x hx => ?_
  exact pontryaginForm_apply_chart hcov hx v

end Manifold

end
