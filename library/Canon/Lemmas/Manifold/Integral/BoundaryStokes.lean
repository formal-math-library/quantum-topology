/-
Stokes' theorem with the boundary term.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Transition
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Integral.TangentialStokes
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Manifold.OrientedBoundary
import Canon.Manifold.Orientation.Euclidean

/-!
# Stokes' theorem

`Manifold.Orientation.IsBoundary.integral_extDeriv_eq`: on a compact manifold `M` with boundary,
oriented by `oM`, with boundary `(N, oN)` by the map `j` (outward normal first), the integral of
`dη` over `M` is the integral of `j^* η` over `N`.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function Filter

noncomputable section

namespace Manifold

variable {k : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M]

/-- The projection of `ℝ^(d+1)` onto the wall, dropping the coordinate `0`. -/
def wallProjection (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun i => z i.succ
      map_add' := fun _ _ => PiLp.ext fun _ => rfl
      map_smul' := fun _ _ => PiLp.ext fun _ => rfl }

/-- The projection onto the wall is left inverse to the inclusion of the wall. -/
@[simp]
theorem wallProjection_wallInclusion {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    wallProjection d (wallInclusion d y) = y :=
  PiLp.ext fun _ => rfl

/-- A point of `ℝ^(d+1)` with vanishing coordinate `0` lies on the wall. -/
theorem wallInclusion_wallProjection {d : ℕ} {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : z 0 = 0) :
    wallInclusion d (wallProjection d z) = z :=
  PiLp.ext fun i => by cases i using Fin.cases with
    | zero => exact hz.symm
    | succ i => rfl

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
/-- The points of the wall in the image of an extended chart form an open set of the wall. -/
theorem isOpen_preimage_wallInclusion_target (c : M) :
    IsOpen (wallInclusion k ⁻¹' (extChartAt (𝓡∂ (k + 1)) c).target) := by
  have h : wallInclusion k ⁻¹' range (𝓡∂ (k + 1)) = univ := by
    refine eq_univ_of_forall fun y => ?_
    rw [range_modelWithCornersEuclideanHalfSpace]
    show (0 : ℝ) ≤ wallInclusion k y 0
    rw [wallInclusion_apply_zero]
  rw [extChartAt_target, preimage_inter, h, inter_univ]
  exact ((chartAt (EuclideanHalfSpace (k + 1)) c).open_target.preimage
    (𝓡∂ (k + 1)).continuous_symm).preimage (wallInclusion k).continuous

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] {j : N → M} {oM : Orientation (𝓡∂ (k + 1)) M} {oN : Orientation (𝓡 k) N}

/-- A boundary is parametrised through a chart of the manifold: on the wall of the chart at `c`
there is a map `g` into `N` which is differentiable, with differential that of the inverse chart
along the wall, and meets every point of `N` over the domain of the chart. -/
theorem Orientation.IsBoundary.exists_wall_parametrization [Nonempty N]
    (h : oN.IsBoundary j oM) (hj : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ j) (c : M) :
    ∃ g : EuclideanSpace ℝ (Fin k) → N,
      (∀ y ∈ wallInclusion k ⁻¹' (extChartAt (𝓡∂ (k + 1)) c).target,
        j (g y) = (extChartAt (𝓡∂ (k + 1)) c).symm (wallInclusion k y) ∧
        MDifferentiableAt (𝓡 k) (𝓡 k) g y ∧
        ∀ v : EuclideanSpace ℝ (Fin k),
          mfderiv (𝓡 k) (𝓡∂ (k + 1)) j (g y) (mfderiv (𝓡 k) (𝓡 k) g y v) =
            tangentCoordChange (𝓡∂ (k + 1)) c (j (g y)) (j (g y)) (wallInclusion k v)) ∧
      InjOn g (wallInclusion k ⁻¹' (extChartAt (𝓡∂ (k + 1)) c).target) ∧
      ∀ q, j q ∈ (extChartAt (𝓡∂ (k + 1)) c).source →
        q ∈ g '' (wallInclusion k ⁻¹' (extChartAt (𝓡∂ (k + 1)) c).target) := by
  obtain ⟨-, hemb, hrange, hinj, -, -⟩ := h
  set e := extChartAt (𝓡∂ (k + 1)) c
  set T := wallInclusion k ⁻¹' e.target
  have hT : IsOpen T := isOpen_preimage_wallInclusion_target c
  have hbdj : ∀ q, (𝓡∂ (k + 1)).IsBoundaryPoint (j q) := fun q => by
    have hq : j q ∈ (𝓡∂ (k + 1)).boundary M := hrange ▸ mem_range_self q
    exact hq
  have hex : ∀ y ∈ T, ∃ q, j q = e.symm (wallInclusion k y) := fun y hy => by
    have hb : e.symm (wallInclusion k y) ∈ (𝓡∂ (k + 1)).boundary M := by
      show (𝓡∂ (k + 1)).IsBoundaryPoint _
      rw [isBoundaryPoint_iff_extChartAt_apply_zero (e.map_target hy), e.right_inv hy]
      exact wallInclusion_apply_zero y
    rwa [← hrange] at hb
  set g : EuclideanSpace ℝ (Fin k) → N := fun y => Function.invFun j (e.symm (wallInclusion k y))
  have hjg : ∀ y ∈ T, j (g y) = e.symm (wallInclusion k y) := fun y hy =>
    Function.invFun_eq (hex y hy)
  set S : Set N := j ⁻¹' e.source
  have hS : IsOpen S := (isOpen_extChartAt_source c).preimage hj.continuous
  have hgS : ∀ y ∈ T, g y ∈ S := fun y hy => by
    show j (g y) ∈ e.source
    rw [hjg y hy]
    exact e.map_target hy
  -- the coordinates along the wall of the points of `N` over the chart
  set Φ : N → EuclideanSpace ℝ (Fin k) := fun q => wallProjection k (e (j q))
  have hwall : ∀ q ∈ S, wallInclusion k (Φ q) = e (j q) := fun q hq =>
    wallInclusion_wallProjection ((isBoundaryPoint_iff_extChartAt_apply_zero hq).1 (hbdj q))
  have hΦT : ∀ q ∈ S, Φ q ∈ T := fun q hq => by
    show wallInclusion k (Φ q) ∈ e.target
    rw [hwall q hq]
    exact e.map_source hq
  have hgΦ : ∀ q ∈ S, g (Φ q) = q := fun q hq => hemb.injective (by
    rw [hjg _ (hΦT q hq), hwall q hq, e.left_inv hq])
  have hΦg : ∀ y ∈ T, Φ (g y) = y := fun y hy => by
    show wallProjection k (e (j (g y))) = y
    rw [hjg y hy, e.right_inv hy, wallProjection_wallInclusion]
  have hΦs : ∀ q ∈ S, ContMDiffAt (𝓡 k) (𝓡 k) ∞ Φ q := fun q hq =>
    (wallProjection k).contMDiff.contMDiffAt.comp q
      ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source (𝓡∂ (k + 1))])).comp q (hj q))
  have hΦd : ∀ q ∈ S, Bijective (mfderiv (𝓡 k) (𝓡 k) Φ q) := fun q hq => by
    have hc : j q ∈ (chartAt (EuclideanHalfSpace (k + 1)) c).source := by
      rwa [← extChartAt_source (𝓡∂ (k + 1))]
    have hde : MDifferentiableAt (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) e (j q) :=
      mdifferentiableAt_extChartAt hc
    have hdj : MDifferentiableAt (𝓡 k) (𝓡∂ (k + 1)) j q := (hj q).mdifferentiableAt (by simp)
    have hval : ∀ v : EuclideanSpace ℝ (Fin k), mfderiv (𝓡 k) (𝓡 k) Φ q v =
        wallProjection k (tangentCoordChange (𝓡∂ (k + 1)) (j q) c (j q)
          (mfderiv (𝓡 k) (𝓡∂ (k + 1)) j q v)) := fun v => by
      have h1 : mfderiv (𝓡 k) (𝓡 k) Φ q = (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡 k)
          (wallProjection k) (e (j q))).comp ((mfderiv (𝓡∂ (k + 1))
            𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) e (j q)).comp
              (mfderiv (𝓡 k) (𝓡∂ (k + 1)) j q)) := by
        rw [← mfderiv_comp q hde hdj]
        exact mfderiv_comp q (wallProjection k).differentiableAt.mdifferentiableAt (hde.comp q hdj)
      rw [h1, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv,
        mfderiv_extChartAt_eq_tangentCoordChange hc]
      rfl
    have hi : Injective (mfderiv (𝓡 k) (𝓡 k) Φ q) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      set w : EuclideanSpace ℝ (Fin (k + 1)) := mfderiv (𝓡 k) (𝓡∂ (k + 1)) j q v
      have hw : w 0 = 0 :=
        mfderiv_apply_zero_eq_zero hdj BoundarylessManifold.isInteriorPoint (hbdj q) v
      have h0 : (tangentCoordChange (𝓡∂ (k + 1)) (j q) c (j q) w) 0 = 0 :=
        tangentCoordChange_apply_zero hq (hbdj q) hw
      have h1 : tangentCoordChange (𝓡∂ (k + 1)) (j q) c (j q) w = 0 := by
        rw [← wallInclusion_wallProjection h0, show wallProjection k _ = (0 : EuclideanSpace ℝ (Fin k))
          from (hval v).symm.trans hv, map_zero]
      have h2 : w = 0 := by
        have h3 := congrArg (tangentCoordChange (𝓡∂ (k + 1)) c (j q) (j q)) h1
        rwa [map_zero, tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hq⟩,
          mem_extChartAt_source _⟩, tangentCoordChange_self (mem_extChartAt_source _)] at h3
      exact hinj q (h2.trans (map_zero _).symm)
    exact ⟨hi, LinearMap.injective_iff_surjective (f := (show
      EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) from
        mfderiv (𝓡 k) (𝓡 k) Φ q).toLinearMap) |>.1 hi⟩
  refine ⟨g, fun y hy => ?_, fun y hy y' hy' hyy => ?_, fun q hq => ⟨Φ q, hΦT q hq, hgΦ q hq⟩⟩
  · have hloc : IsLocalDiffeomorphAt (𝓡 k) (𝓡 k) ∞ Φ (g y) :=
      isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
        (eventually_of_mem (hS.mem_nhds (hgS y hy)) fun q hq => hΦs q hq) (hΦd _ (hgS y hy))
    have hdg : MDifferentiableAt (𝓡 k) (𝓡 k) g y := by
      have hI := hloc.localInverse_mdifferentiableAt (by simp)
      rw [hΦg y hy] at hI
      refine hI.congr_of_eventuallyEq ?_
      have hmem := hloc.localInverse_mem_source
      rw [hΦg y hy] at hmem
      have hgy : hloc.localInverse y = g y := by
        have h1 := hloc.localInverse_left_inv hloc.localInverse_mem_target
        rwa [show Φ (g y) = y from hΦg y hy] at h1
      filter_upwards [hloc.localInverse.open_source.mem_nhds hmem,
        hI.continuousAt.preimage_mem_nhds (hS.mem_nhds (by rw [hgy]; exact hgS y hy))] with z hz hzS
      conv_lhs => rw [← hloc.localInverse_right_inv hz, hgΦ _ hzS]
    refine ⟨hjg y hy, hdg, fun v => ?_⟩
    set x := e.symm (wallInclusion k y) with hxdef
    have hxc : x ∈ (chartAt (EuclideanHalfSpace (k + 1)) c).source := by
      rw [← extChartAt_source (𝓡∂ (k + 1))]
      exact e.map_target hy
    have hsymm : HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡∂ (k + 1)) e.symm
        (range (𝓡∂ (k + 1))) (wallInclusion k y)
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡∂ (k + 1)) e.symm
          (range (𝓡∂ (k + 1))) (wallInclusion k y)) :=
      (mdifferentiableWithinAt_extChartAt_symm hy).hasMFDerivWithinAt
    have hι : HasMFDerivWithinAt (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (wallInclusion k) univ y
        (wallInclusion k) :=
      (wallInclusion k).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    have hcomp := hsymm.comp y hι fun z _ => show z ∈ ⇑(wallInclusion k) ⁻¹' range (𝓡∂ (k + 1)) by
      rw [mem_preimage]
      rw [range_modelWithCornersEuclideanHalfSpace]
      show (0 : ℝ) ≤ wallInclusion k z 0
      rw [wallInclusion_apply_zero]
    rw [hasMFDerivWithinAt_univ] at hcomp
    have heq : j ∘ g =ᶠ[𝓝 y] e.symm ∘ wallInclusion k :=
      eventually_of_mem (hT.mem_nhds hy) fun z hz => hjg z hz
    have key : mfderiv (𝓡 k) (𝓡∂ (k + 1)) (j ∘ g) y v =
        mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡∂ (k + 1)) e.symm
          (range (𝓡∂ (k + 1))) (wallInclusion k y) (wallInclusion k v) := by
      rw [heq.mfderiv_eq, hcomp.mfderiv]
      rfl
    rw [mfderiv_comp y ((hj _).mdifferentiableAt (by simp)) hdg] at key
    have hD := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡∂ (k + 1)) hxc
    rw [show extChartAt (𝓡∂ (k + 1)) c x = wallInclusion k y from e.right_inv hy] at hD
    rw [hD] at key
    rw [show (j (g y)) = x from hjg y hy] at key ⊢
    exact key
  · rw [← hΦg y hy, hyy, hΦg y' hy']

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Stokes' theorem for a form with support in one chart of a manifold with boundary. -/
theorem Orientation.IsBoundary.integral_extDeriv_eq_of_subset_source
    (h : oN.IsBoundary j oM) (hj : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ j)
    {η : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin k]→L[ℝ] F}
    (hη : IsSmoothForm (𝓡∂ (k + 1)) η)
    {c : M} {K : Set M} (hK : IsCompact K) (hKc : K ⊆ (extChartAt (𝓡∂ (k + 1)) c).source)
    (h0 : ∀ x ∉ K, η x = 0) :
    integral (𝓡∂ (k + 1)) oM (extDeriv (𝓡∂ (k + 1)) η) =
      integral (𝓡 k) oN (pullback (𝓡 k) (𝓡∂ (k + 1)) j η) := by
  rw [integral_extDeriv_eq_wall_integral_of_subset_source oM hη hK hKc h0]
  set e := extChartAt (𝓡∂ (k + 1)) c
  set T := wallInclusion k ⁻¹' e.target
  have hpull : IsSmoothForm (𝓡 k) (pullback (𝓡 k) (𝓡∂ (k + 1)) j η) := hη.pullback hj
  rcases isEmpty_or_nonempty N with hN | hN
  · obtain ⟨-, -, hrange, -⟩ := h
    have hTe : T = ∅ := eq_empty_of_forall_notMem fun y hy => by
      have hb : e.symm (wallInclusion k y) ∈ (𝓡∂ (k + 1)).boundary M := by
        show (𝓡∂ (k + 1)).IsBoundaryPoint _
        rw [isBoundaryPoint_iff_extChartAt_apply_zero (e.map_target hy), e.right_inv hy]
        exact wallInclusion_apply_zero y
      rw [← hrange] at hb
      exact isEmptyElim hb.choose
    rw [hTe, setIntegral_empty, neg_zero, Manifold.integral, dif_pos finrank_euclideanSpace_fin.symm,
      finsum_of_isEmpty]
  obtain ⟨g, hg, hgi, hcov⟩ := h.exists_wall_parametrization hj c
  obtain ⟨-, -, hrange, -, hd, hor⟩ := h
  have hk : k = finrank ℝ (EuclideanSpace ℝ (Fin k)) := finrank_euclideanSpace_fin.symm
  set b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin k)))) ℝ (EuclideanSpace ℝ (Fin k)) :=
    (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.reindex (finCongr hk) with hb
  have hvol : b.addHaar = volume :=
    (Basis.addHaar_reindex _ _).trans (EuclideanSpace.basisFun (Fin k) ℝ).addHaar_eq_volume
  rw [integral_eq_setIntegral_of_null (𝓡 k) oN hpull.continuousInCharts hk b
    (isOpen_preimage_wallInclusion_target c).measurableSet (fun y hy => (hg y hy).2.1) hgi
    fun x => ?_, hvol, ← integral_neg]
  swap
  · refine le_antisymm ((measure_mono fun y hy => ?_).trans_eq measure_empty) zero_le
    refine hy.2.2 (hcov _ (hKc (by_contra fun hK' => hy.2.1 ?_)))
    show ContinuousAlternatingMap.compContinuousLinearMap (η (j _)) _ = 0
    rw [h0 _ hK']
    rfl
  refine setIntegral_congr_fun (isOpen_preimage_wallInclusion_target c).measurableSet fun y hy => ?_
  obtain ⟨hjy, hgd, hgv⟩ := hg y hy
  rw [← hjy]
  set q := g y
  set D := tangentCoordChange (𝓡∂ (k + 1)) c (j q) (j q) with hDdef
  have hxs : j q ∈ e.source := hjy ▸ e.map_target hy
  have hDdet : LinearMap.det D.toLinearMap ≠ 0 :=
    det_tangentCoordChange_ne_zero' (𝓡∂ (k + 1)) hxs (mem_extChartAt_source _)
  have hk1 : k + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) := finrank_euclideanSpace_fin.symm
  -- the coordinate frame of the chart as a basis
  let cM : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))))) ℝ
      (TangentSpace (𝓡∂ (k + 1)) (j q)) :=
    ((EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis.reindex (finCongr hk1)).map
      (LinearMap.equivOfDetNeZero D.toLinearMap hDdet :
        EuclideanSpace ℝ (Fin (k + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
  have hcM : ∀ i, cM i = D (EuclideanSpace.single (Fin.cast hk1.symm i) 1) := fun i => by
    refine (Basis.map_apply _ _ i).trans (congrArg D ?_)
    simp [Basis.reindex_apply, EuclideanSpace.basisFun_apply]
  have hiD : Injective (mfderiv (𝓡 k) (𝓡 k) g y) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 := hgv v
    rw [hv, map_zero] at h1
    have h2 : wallInclusion k v = 0 :=
      (LinearMap.equivOfDetNeZero D.toLinearMap hDdet).map_eq_zero_iff.1 h1.symm
    rw [← wallProjection_wallInclusion (d := k) v, h2, map_zero]
    rfl
  let G : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (show EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) from
      mfderiv (𝓡 k) (𝓡 k) g y).toLinearMap
  let bN : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin k)))) ℝ (TangentSpace (𝓡 k) q) :=
    b.map (LinearEquiv.ofBijective G ⟨hiD, LinearMap.injective_iff_surjective.1 hiD⟩ :
      EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k))
  have hbN : ⇑bN = fun i => mfderiv (𝓡 k) (𝓡 k) g y (b i) := funext fun i => rfl
  set i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1)))) := Fin.cast hd 0
  set cc := cM.unitsSMul (Function.update 1 i₀ (-1))
  have hbd : (𝓡∂ (k + 1)).IsBoundaryPoint (j q) := by
    have hq : j q ∈ (𝓡∂ (k + 1)).boundary M := hrange ▸ mem_range_self q
    exact hq
  have hout : IsOutwardPointing (𝓡∂ (k + 1)) (j q) (cc i₀) := by
    refine (isOutwardPointing_iff_apply_zero_neg (j q) _).2 ⟨hbd, ?_⟩
    have h1 : cc i₀ = -cM i₀ := by
      simp only [cc, Basis.unitsSMul_apply, Function.update_self, Units.neg_smul, one_smul]
    rw [h1]
    have h2 : (-D (EuclideanSpace.single (0 : Fin (k + 1)) 1)) 0 < 0 :=
      neg_lt_zero.2 (BoundaryChartChange.tangentCoordChange_single_zero_pos
        (by rwa [← extChartAt_source (𝓡∂ (k + 1))]) (mem_chart_source _ _) hbd)
    have h3 : cM i₀ = D (EuclideanSpace.single (0 : Fin (k + 1)) 1) :=
      (hcM i₀).trans (by congr 2)
    rw [h3]
    exact h2
  have htan : ∀ i, cc (Fin.cast hd i.succ) =
      mfderiv (𝓡 k) (𝓡∂ (k + 1)) j q (bN i) := fun i => by
    have hne : Fin.cast hd i.succ ≠ i₀ := fun h =>
      Fin.succ_ne_zero i (Fin.cast_injective _ h)
    rw [hbN]
    simp only [cc, Basis.unitsSMul_apply, Function.update_of_ne hne, Pi.one_apply, one_smul]
    refine (hcM _).trans ((hgv (b i)).trans ?_).symm
    rw [show b i = EuclideanSpace.single (Fin.cast hk.symm i) 1 by
      simp [hb, Basis.reindex_apply, EuclideanSpace.basisFun_apply], wallInclusion_single]
    rfl
  have hsign : frameSign (oM.toFun (j q))
      (fun i => D (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)) =
      -frameSign (oN.toFun q) (fun i => mfderiv (𝓡 k) (𝓡 k) g y (b i)) := by
    have hiff := hor q bN cc hout htan
    rw [show (fun i => D (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)) = ⇑cM
      from (funext hcM).symm, ← hbN]
    have hneg : cc.orientation = -cM.orientation := Basis.orientation_neg_single _ _
    by_cases hn : bN.orientation = oN.toFun q
    · have hM := hiff.1 hn
      rw [frameSign_basis_of_eq hn, frameSign_basis_of_ne fun hc =>
        Ray.ne_neg_self cM.orientation (hc.trans (hM.symm.trans hneg))]
    · have hM : cM.orientation = oM.toFun (j q) := by
        rcases cM.orientation_eq_or_eq_neg (oM.toFun (j q)) with h | h
        · exact h.symm
        · exact absurd (hiff.2 (hneg.trans h.symm)) hn
      rw [frameSign_basis_of_eq hM, frameSign_basis_of_ne hn, neg_neg]
  show -(_ • η (j q) _) = _ • pullback (𝓡 k) (𝓡∂ (k + 1)) j η q _
  rw [hsign, neg_smul, neg_neg, pullback_apply]
  congr 1
  refine congrArg (η (j q)) (funext fun i => ?_)
  rw [hgv, hb]
  simp [Basis.reindex_apply, EuclideanSpace.basisFun_apply, wallInclusion_single, D]

/-- **Stokes' theorem.**  On a compact oriented manifold `(M, oM)` with boundary `(N, oN)` by `j`,
outward normal first, the integral of `dη` is the integral of `j^* η` over the boundary. -/
theorem Orientation.IsBoundary.integral_extDeriv_eq
    (h : oN.IsBoundary j oM) (hj : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ j)
    {η : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin k]→L[ℝ] F}
    (hη : IsSmoothForm (𝓡∂ (k + 1)) η) :
    integral (𝓡∂ (k + 1)) oM (extDeriv (𝓡∂ (k + 1)) η) =
      integral (𝓡 k) oN (pullback (𝓡 k) (𝓡∂ (k + 1)) j η) := by
  classical
  set ρ := (chartPartition (𝓡∂ (k + 1)) M).1
  set ζ : M → (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin k]→L[ℝ] F := fun c x => ρ c x • η x
  have hζ : ∀ c, IsSmoothForm (𝓡∂ (k + 1)) (ζ c) := fun c =>
    IsSmoothForm.bilinear_comp (ContinuousLinearMap.lsmul ℝ ℝ) (ρ c).contMDiff hη
  have hone : ∀ c, integral (𝓡∂ (k + 1)) oM (extDeriv (𝓡∂ (k + 1)) (ζ c)) =
      integral (𝓡 k) oN (pullback (𝓡 k) (𝓡∂ (k + 1)) j (ζ c)) := fun c =>
    h.integral_extDeriv_eq_of_subset_source hj (hζ c) (c := c) (isClosed_tsupport (ρ c)).isCompact
      (chartPartition_isSubordinate (𝓡∂ (k + 1)) c) fun x hx => by
        show ρ c x • η x = 0
        rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hsum : ∀ S : Finset M, IsSmoothForm (𝓡∂ (k + 1)) (∑ c ∈ S, ζ c) ∧
      integral (𝓡∂ (k + 1)) oM (extDeriv (𝓡∂ (k + 1)) (∑ c ∈ S, ζ c)) =
        integral (𝓡 k) oN (pullback (𝓡 k) (𝓡∂ (k + 1)) j (∑ c ∈ S, ζ c)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by simpa using isSmoothForm_zero, ?_⟩
      have hd0 := Manifold.extDeriv_smul (I := (𝓡∂ (k + 1))) (0 : ℝ)
        (0 : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin k]→L[ℝ] F)
      rw [zero_smul, zero_smul] at hd0
      rw [Finset.sum_empty, pullback_zero, hd0, Manifold.integral, Manifold.integral,
        dif_pos finrank_euclideanSpace_fin.symm, dif_pos finrank_euclideanSpace_fin.symm,
        finsum_eq_zero_of_forall_eq_zero fun c => ?_, finsum_eq_zero_of_forall_eq_zero fun c => ?_]
      · exact setIntegral_eq_zero_of_forall_eq_zero fun y _ => smul_zero _
      · exact setIntegral_eq_zero_of_forall_eq_zero fun y _ => smul_zero _
    | insert c S hc ih =>
      rw [Finset.sum_insert hc]
      refine ⟨(hζ c).add ih.1, ?_⟩
      have hadd : extDeriv (𝓡∂ (k + 1)) (ζ c + ∑ d ∈ S, ζ d) =
          fun x => extDeriv (𝓡∂ (k + 1)) (ζ c) x + extDeriv (𝓡∂ (k + 1)) (∑ d ∈ S, ζ d) x :=
        funext fun x => extDeriv_add_apply ((hζ c).differentiableWithinAt x)
          (ih.1.differentiableWithinAt x)
      rw [hadd, pullback_add, integral_add_of_continuousInCharts (𝓡∂ (k + 1)) oM
        (hζ c).extDeriv.continuousInCharts ih.1.extDeriv.continuousInCharts
        finrank_euclideanSpace_fin.symm, hone c, ih.2]
      exact (integral_add_of_continuousInCharts (𝓡 k) oN ((hζ c).pullback hj).continuousInCharts
        (ih.1.pullback hj).continuousInCharts finrank_euclideanSpace_fin.symm).symm
  obtain ⟨S, htot⟩ : ∃ S : Finset M, η = ∑ c ∈ S, ζ c := by
    refine ⟨ρ.locallyFinite.finite_nonempty_of_compact.toFinset, funext fun x => ?_⟩
    rw [Finset.sum_apply]
    show η x = ∑ c ∈ _, ρ c x • η x
    rw [← Finset.sum_smul, ← finsum_eq_sum_of_support_subset (fun c => ρ c x) fun c hc => ?_,
      ρ.sum_eq_one (mem_univ x), one_smul]
    simp only [Finite.coe_toFinset, mem_ofPred_eq]
    exact ⟨x, hc⟩
  rw [htot]
  exact (hsum S).2

end Manifold
