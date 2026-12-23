/-
The Pontryagin number of the quaternion framing of the three-sphere.
-/
import Canon.Lemmas.Manifold.Pontryagin.ConnectionIndependence
import Canon.Lemmas.Manifold.Pontryagin.Immersion
import Canon.Manifold.Models.QuaternionFrameDensity
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Pontryagin number of the quaternion framing

On the four-ball the integral of the Pontryagin form of a connection read in four-space is the
integral of the Pontryagin integrand over the open unit ball.  For the connection of the
quaternion framing the integrand is radial, and the Pontryagin number is two.

* `Manifold.integral_pontryaginForm_fourBall`.
* `Manifold.integral_pontryaginForm_fourBall_quatFrame`.
* `Manifold.isFramingNumber_quatFrame_two`.
-/

open Set Module Filter MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

open BordismB.Bounding

/-- The coordinates of four-space on the model space. -/
def boundingCoord : BoundingModel ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (boundingBasis.equiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (Equiv.refl _)).toContinuousLinearEquiv

/-- The coordinates take the standard basis to the standard basis. -/
theorem boundingCoord_basis (i : Fin 4) :
    boundingCoord (boundingBasis i) = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i := by
  simp [boundingCoord]

/-- The point of the four-ball with the given coordinates, retracting on the ball outside. -/
def fourBallPoint (z : BoundingModel) : FourBall :=
  fourDiffeomorph (ClosedBall.mk ((max 1 ‖boundingCoord z‖)⁻¹ • boundingCoord z) (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (le_max_of_le_left zero_le_one),
      inv_mul_le_iff₀ (lt_max_of_lt_left one_pos), mul_one]
    exact le_max_right _ _))

/-- In the ball the point has the given coordinates. -/
theorem fourBallVal_fourBallPoint {z : BoundingModel} (hz : ‖boundingCoord z‖ ≤ 1) :
    fourBallVal (fourBallPoint z) = boundingCoord z := by
  show fourBallVal (fourDiffeomorph _) = _
  simp [fourBallVal, max_eq_left hz]

/-- The inclusion of the four-ball is injective. -/
theorem injective_fourBallVal : Function.Injective fourBallVal := fun _ _ h =>
  fourDiffeomorph.symm.injective (ClosedBall.ext h)

/-- Inside the ball the parametrisation is differentiable. -/
theorem mdifferentiableAt_fourBallPoint {z : BoundingModel} (hz : ‖boundingCoord z‖ < 1) :
    MDifferentiableAt 𝓘(ℝ, BoundingModel) boundingCorners fourBallPoint z := by
  obtain ⟨ρ, hρ, hρ1⟩ : ∃ ρ, ‖boundingCoord z‖ < ρ ∧ ρ < 1 := exists_between hz
  let f : ContDiffBump (boundingCoord z) :=
    ⟨(ρ - ‖boundingCoord z‖) / 2, ρ - ‖boundingCoord z‖, by linarith, by linarith⟩
  have hle : ∀ w, ‖f (boundingCoord w) • boundingCoord w‖ ≤ 1 := by
    intro w
    by_cases hw : boundingCoord w ∈ Metric.ball (boundingCoord z) (ρ - ‖boundingCoord z‖)
    · have h1 : ‖boundingCoord w‖ ≤ 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have := norm_le_norm_add_norm_sub' (boundingCoord w) (boundingCoord z)
        linarith
      rw [norm_smul, Real.norm_of_nonneg (f.nonneg' _)]
      exact mul_le_one₀ f.le_one (norm_nonneg _) h1
    · rw [f.zero_of_le_dist (le_of_not_gt hw), zero_smul, norm_zero]
      exact zero_le_one
  have hs : ContMDiff 𝓘(ℝ, BoundingModel) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun w => f (boundingCoord w) • boundingCoord w :=
    ((f.contDiff.comp boundingCoord.contDiff).smul boundingCoord.contDiff).contMDiff
  have hg : ContMDiff 𝓘(ℝ, BoundingModel) boundingCorners ∞
      fun w => fourDiffeomorph (ClosedBall.mk _ (hle w)) :=
    fourDiffeomorph.contMDiff.comp (ClosedBall.contMDiff_mk hs hle)
  refine ((hg z).mdifferentiableAt (by simp)).congr_of_eventuallyEq ?_
  have hone : ∀ᶠ w in 𝓝 z, f (boundingCoord w) = 1 ∧ ‖boundingCoord w‖ < 1 :=
    (boundingCoord.continuous.continuousAt.eventually f.eventuallyEq_one).and
      ((boundingCoord.continuous.norm.continuousAt).eventually (gt_mem_nhds hz))
  filter_upwards [hone] with w hw
  refine congrArg fourDiffeomorph (ClosedBall.ext ?_)
  show (max 1 ‖boundingCoord w‖)⁻¹ • boundingCoord w = f (boundingCoord w) • boundingCoord w
  rw [hw.1, max_eq_left hw.2.le, inv_one]

/-- The differential of the parametrisation inverts that of the inclusion. -/
theorem mvfderiv_fourBallVal_fourBallPoint {z : BoundingModel} (hz : ‖boundingCoord z‖ < 1)
    (w : BoundingModel) :
    mvfderiv boundingCorners fourBallVal (fourBallPoint z)
      (mfderiv 𝓘(ℝ, BoundingModel) boundingCorners fourBallPoint z w) = boundingCoord w := by
  have h := mfderiv_comp z ((contMDiff_fourBallVal _).mdifferentiableAt (n := ∞) (by simp))
    (mdifferentiableAt_fourBallPoint hz)
  have he : fourBallVal ∘ fourBallPoint =ᶠ[𝓝 z] boundingCoord :=
    ((boundingCoord.continuous.norm.continuousAt).eventually (gt_mem_nhds hz)).mono
      fun w hw => fourBallVal_fourBallPoint hw.le
  rw [he.mfderiv_eq, mfderiv_eq_fderiv, boundingCoord.fderiv] at h
  exact (congrArg (fun T => T w) h).symm

/-- A frame which an equivalence takes to a basis giving the image of the orientation is
positive. -/
theorem frameSign_eq_one_of_map {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (A : V ≃ₗ[ℝ] W) {n : ℕ} (e : Basis (Fin n) ℝ W) (hV : finrank ℝ V = n)
    (hW : finrank ℝ W = n) {o : _root_.Orientation ℝ V (Fin (finrank ℝ V))}
    (ho : _root_.Orientation.reindex ℝ W (finCongr A.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ V)) A o) =
      _root_.Orientation.reindex ℝ W (finCongr hW.symm) e.orientation)
    {v : Fin (finrank ℝ V) → V} (hv : ∀ i, A (v i) = e (Fin.cast hV i)) :
    frameSign o v = 1 := by
  refine if_pos ⟨(e.reindex (finCongr hV.symm)).map A.symm, funext fun i => A.injective ?_, ?_⟩
  · rw [Basis.map_apply, A.apply_symm_apply, Basis.reindex_apply, hv]
    rfl
  · have h : _root_.Orientation.map (Fin (finrank ℝ V)) A o =
        (e.reindex (finCongr hV.symm)).orientation := by
      refine (_root_.Orientation.reindex ℝ W (finCongr A.finrank_eq)).injective (ho.trans ?_)
      rw [← Basis.orientation_reindex, ← Basis.orientation_reindex]
      congr 1
      ext i
      simp
    rw [Basis.orientation_map, ← h, ← _root_.Orientation.map_symm, Equiv.symm_apply_apply]

/-- The orientation of the four-ball at the image of a frame which the inclusion takes to a
positive frame. -/
theorem frameSign_fourBall {x : FourBall}
    {v : Fin (finrank ℝ BoundingModel) → TangentSpace boundingCorners x}
    (hv : ∀ i, mvfderiv boundingCorners fourBallVal x (v i) =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (Fin.cast (by simp) i)) :
    frameSign (fourOrientation.toFun x) v = 1 := by
  have hval : fourOrientation.PreservesAt (Orientation.euclidean (3 + 1)) fourBallVal x := by
    exact (ModelChange.preservesAt_comp_equiv_symm_iff _ _
      ((ClosedBall.contMDiff_val _).mdifferentiableAt (by simp))).2
      (ClosedBall.preserves_val _)
  obtain ⟨A, hA, hAo⟩ := hval
  exact frameSign_eq_one_of_map (V := BoundingModel) (W := EuclideanSpace ℝ (Fin 4)) A
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (show finrank ℝ BoundingModel = 4 by simp)
    finrank_euclideanSpace_fin
    hAo fun i => (hA _).trans (hv i)

/-- **The integral over the four-ball of the Pontryagin form of a connection read in
four-space.** -/
theorem integral_pontryaginForm_fourBall [MeasurableSpace BoundingModel]
    [BorelSpace BoundingModel]
    {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hA : ContDiff ℝ ∞ A)
    {cov : CovariantDerivative boundingCorners BoundingModel
      (fun x : FourBall => TangentSpace boundingCorners x)}
    (hsm : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcov : ∀ (s : (x : FourBall) → TangentSpace boundingCorners x) (x : FourBall)
      (v : TangentSpace boundingCorners x),
        mvfderiv boundingCorners fourBallVal x (cov s x v) =
          mvfderiv boundingCorners (fun y => mvfderiv boundingCorners fourBallVal y (s y)) x v +
            A (fourBallVal x) (mvfderiv boundingCorners fourBallVal x v)
              (mvfderiv boundingCorners fourBallVal x (s x))) :
    integral boundingCorners fourBall.orientation (pontryaginForm cov) =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1, -(1 / (32 * Real.pi ^ 2)) *
        pontryaginDensity (clmTrace (EuclideanSpace ℝ (Fin 4))) A univ
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis y := by
  have hn : finrank ℝ BoundingModel = 4 := by simp
  let b : Basis (Fin (finrank ℝ BoundingModel)) ℝ BoundingModel :=
    boundingBasis.reindex (finCongr hn.symm)
  set U : Set BoundingModel := boundingCoord ⁻¹' Metric.ball 0 1
  have hU : MeasurableSet U := (Metric.isOpen_ball.preimage boundingCoord.continuous).measurableSet
  have hUn : ∀ {z}, z ∈ U → ‖boundingCoord z‖ < 1 := fun h => mem_ball_zero_iff.1 h
  have hinj : InjOn fourBallPoint U := fun z hz w hw h => boundingCoord.injective <| by
    rw [← fourBallVal_fourBallPoint (hUn hz).le, ← fourBallVal_fourBallPoint (hUn hw).le, h]
  have hnull : ∀ x : FourBall, b.addHaar {y | y ∈ (extChartAt boundingCorners x).target ∧
      pontryaginForm cov ((extChartAt boundingCorners x).symm y) ≠ 0 ∧
      (extChartAt boundingCorners x).symm y ∉ fourBallPoint '' U} = 0 := by
    intro x
    refine measure_mono_null (fun y hy => ?_)
      ((boundingCorners.convex_range).addHaar_frontier b.addHaar)
    obtain ⟨hy, -, hyU⟩ := hy
    have hb : boundingCorners.IsBoundaryPoint ((extChartAt boundingCorners x).symm y) := by
      by_contra hint
      apply hyU
      set p := (extChartAt boundingCorners x).symm y
      have hp : ‖fourBallVal p‖ < 1 := by
        have hle : ‖fourBallVal p‖ ≤ 1 := (fourDiffeomorph.symm p).norm_val_le
        refine lt_of_le_of_ne hle fun he => hint ?_
        show p ∈ boundingCorners.boundary FourBall
        rw [show boundingCorners.boundary FourBall = _ from boundary_fourBall]
        refine ⟨(halfLineMk 0, ⟨fourBallVal p, mem_sphere_zero_iff_norm.2 he⟩),
          halfLineCoord_mk_of_nonneg le_rfl, injective_fourBallVal ?_⟩
        rw [fourBallVal_fourCollar, fourCollarVec_eq]
        show (1 + halfLineCoord (halfLineMk 0))⁻¹ • fourBallVal p = fourBallVal p
        rw [halfLineCoord_mk_of_nonneg le_rfl, add_zero, inv_one, one_smul]
      refine ⟨boundingCoord.symm (fourBallVal p), by simpa [U] using hp, injective_fourBallVal ?_⟩
      rw [fourBallVal_fourBallPoint (by simpa using hp.le)]
      simp
    have h := (boundingCorners.isBoundaryPoint_iff_of_mem_atlas (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      (chart_mem_atlas _ x) ((extChartAt_source boundingCorners x) ▸
        (extChartAt boundingCorners x).map_target hy)).1 hb
    rw [← extChartAt, (extChartAt boundingCorners x).right_inv hy] at h
    refine ⟨subset_closure (extChartAt_target_subset_range x hy), fun hint => h.2 ?_⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    have h1 := extChartAt_target_mem_nhdsWithin_of_mem (I := boundingCorners) hy
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)] at h1
  refine (integral_eq_setIntegral_of_null (M := FourBall) boundingCorners fourOrientation
    (continuousInCharts_pontryaginForm hsm) hn.symm b hU
    (fun z hz => mdifferentiableAt_fourBallPoint (hUn hz)) hinj hnull).trans ?_
  have hmap : MeasurePreserving boundingCoord b.addHaar volume := by
    refine ⟨boundingCoord.continuous.measurable, ?_⟩
    rw [Basis.map_addHaar, show b.map boundingCoord.toLinearEquiv =
      ((EuclideanSpace.basisFun (Fin 4) ℝ).reindex (finCongr hn.symm)).toBasis from
        Basis.eq_of_apply_eq fun i => by simp [b, boundingCoord_basis]]
    exact OrthonormalBasis.addHaar_eq_volume _
  rw [← hmap.setIntegral_preimage_emb boundingCoord.toHomeomorph.measurableEmbedding]
  refine setIntegral_congr_fun hU fun z hz => ?_
  have hv : ∀ i, mvfderiv boundingCorners fourBallVal (fourBallPoint z)
      (mfderiv 𝓘(ℝ, BoundingModel) boundingCorners fourBallPoint z (b i)) =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (Fin.cast hn i) := fun i => by
    rw [mvfderiv_fourBallVal_fourBallPoint (hUn hz)]
    simp [b, boundingCoord_basis]
  rw [show frameSign (fourOrientation.toFun (fourBallPoint z)) _ = 1 from
    frameSign_fourBall hv, one_smul]
  refine (pontryaginForm_immersion contMDiff_fourBallVal fourBallDeriv fourBallDeriv_apply hA hsm
    hcov _ _).trans ?_
  rw [fourBallVal_fourBallPoint (hUn hz).le]
  refine congrArg (fun v => -(1 / (32 * Real.pi ^ 2)) *
    pontryaginDensity (clmTrace (EuclideanSpace ℝ (Fin 4))) A univ v (boundingCoord z))
      (funext fun i => ?_)
  exact (hv _).trans (by simp)

/-- The radial integrand of the quaternion framing. -/
def quatRadial (r : ℝ) : ℝ :=
  deriv Real.smoothTransition (16 * r ^ 2 - 4) *
    (Real.smoothTransition (16 * r ^ 2 - 4) ^ 2 - Real.smoothTransition (16 * r ^ 2 - 4)) / r ^ 2

/-- The Pontryagin integrand of the cut-off connection is radial. -/
theorem pontryaginDensity_eq_quatRadial (y : EuclideanSpace ℝ (Fin 4)) :
    pontryaginDensity (clmTrace (EuclideanSpace ℝ (Fin 4))) (frameForm quatFrame) univ
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis y = 6144 * quatRadial ‖y‖ := by
  by_cases hy : y = 0
  · have hz : frameForm quatFrame =ᶠ[𝓝[univ] y] fun _ => 0 := by
      rw [nhdsWithin_univ, hy]
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 4))
        (show (0 : ℝ) < 1 / 2 by norm_num)] with z hz
      rw [mem_ball_zero_iff] at hz
      rw [frameForm, ringCutoff, Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg z])]
      refine ContinuousLinearMap.ext fun w => ?_
      rw [ContinuousLinearMap.comp_apply, smul_apply]
      exact (congrArg _ (zero_smul ℝ w)).trans (map_zero _)
    simp only [pontryaginDensity, localCurvature_congr hz (mem_univ y)]
    simp [altSum, localCurvature, quatRadial, hy]
  · have hd : fderiv ℝ ringCutoff y y =
        deriv Real.smoothTransition (16 * ‖y‖ ^ 2 - 4) * (32 * ‖y‖ ^ 2) := by
      have h0 : HasFDerivAt ringCutoff _ y :=
        ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
          _).hasDerivAt.comp_hasFDerivAt y (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul
            16).sub_const 4)
      rw [h0.fderiv]
      simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, nsmul_eq_mul,
        smul_eq_mul]
      push_cast
      ring
    rw [pontryaginDensity_frameForm_quatFrame hy, hd, quatRadial, ringCutoff]
    field_simp
    ring

/-- The radial integral of the quaternion framing. -/
theorem integral_quatRadial :
    ∫ r in Ioi (0 : ℝ), r ^ 3 * quatRadial r = -1 / 192 := by
  let σ : ℝ → ℝ := fun r => Real.smoothTransition (16 * r ^ 2 - 4)
  let P : ℝ → ℝ := fun r => (σ r ^ 3 / 3 - σ r ^ 2 / 2) / 32
  have hs : ∀ r, HasDerivAt σ (deriv Real.smoothTransition (16 * r ^ 2 - 4) * (32 * r)) r :=
    fun r => by
    refine ((((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
      _).hasDerivAt.comp r (((hasDerivAt_pow 2 r).const_mul 16).sub_const 4))).congr_deriv ?_
    push_cast
    ring
  have hd : ∀ r, HasDerivAt P (r ^ 3 * quatRadial r) r := fun r => by
    refine ((((hs r).pow 3).div_const 3).sub (((hs r).pow 2).div_const 2) |>.div_const
      32).congr_deriv ?_
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · simp only [σ, quatRadial]
      field_simp
      ring
  have hP1 : ∀ r, 1 ≤ r → P r = -1 / 192 := fun r hr => by
    simp only [P, σ, Real.smoothTransition.one_of_one_le (by nlinarith : 1 ≤ 16 * r ^ 2 - 4)]
    norm_num
  have hsplit : ∫ r in Ioi (0 : ℝ), r ^ 3 * quatRadial r = ∫ r in (0 : ℝ)..1, r ^ 3 * quatRadial r
      := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self ?_
    intro r hr
    have hr1 : 1 < r := not_le.1 fun h => hr.2 ⟨hr.1, h⟩
    exact (hd r).unique ((hasDerivAt_const r (-1 / 192 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds hr1) fun s hs => hP1 s (le_of_lt hs)))
  have hcont : Continuous fun r : ℝ => r ^ 3 * quatRadial r := by
    have : (fun r : ℝ => r ^ 3 * quatRadial r) = fun r =>
        r * (deriv Real.smoothTransition (16 * r ^ 2 - 4) * (σ r ^ 2 - σ r)) := by
      funext r
      rcases eq_or_ne r 0 with rfl | hr
      · simp
      · simp only [σ, quatRadial]
        field_simp
    rw [this]
    have h1 : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
    have h2 : Continuous σ := Real.smoothTransition.continuous.comp (by fun_prop)
    exact continuous_id.mul ((h1.comp (by fun_prop)).mul ((h2.pow 2).sub h2))
  rw [hsplit, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (hcont.intervalIntegrable _ _), hP1 1 le_rfl]
  simp [P, σ, Real.smoothTransition.zero_of_nonpos]

/-- Every smooth connection on the four-ball adapted to the quaternion framing has Pontryagin
integral two. -/
theorem integral_pontryaginForm_fourBall_quatFrame [MeasurableSpace BoundingModel]
    [BorelSpace BoundingModel]
    {cov : CovariantDerivative boundingCorners BoundingModel
      (fun x : fourBall.carrier => TangentSpace boundingCorners x)}
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (h : IsParallelNearBoundary fourBall quatFrame cov) :
    integral boundingCorners fourBall.orientation (pontryaginForm cov) = 2 := by
  obtain ⟨cov₀, hsm, hcov₀⟩ := exists_covariantDerivative_of_immersion contMDiff_fourBallVal
    fourBallDeriv fourBallDeriv_apply (contDiff_frameForm isLocalFrameOn_quatFrame)
  rw [integral_pontryaginForm_eq_of_isParallelNearBoundary fourBall isLocalFrameOn_quatFrame hsm
    hcov (isParallelNearBoundary_fourBall isLocalFrameOn_quatFrame hcov₀) h]
  refine (integral_pontryaginForm_fourBall (contDiff_frameForm isLocalFrameOn_quatFrame) hsm
    hcov₀).trans ?_
  simp only [pontryaginDensity_eq_quatRadial]
  have hball : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal =
      Real.pi ^ 2 / 2 := by
    rw [EuclideanSpace.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal zero_le_one, one_pow, one_mul, Fintype.card_fin,
      show ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      show Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 by ring,
      Real.sq_sqrt Real.pi_pos.le, ENNReal.toReal_ofReal (by positivity)]
    norm_num
  have hall : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      -(1 / (32 * Real.pi ^ 2)) * (6144 * quatRadial ‖y‖) =
      ∫ y : EuclideanSpace ℝ (Fin 4), -(1 / (32 * Real.pi ^ 2)) * (6144 * quatRadial ‖y‖) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have h1 : 1 ≤ ‖y‖ := not_lt.1 fun h => hy (mem_ball_zero_iff.2 h)
    have hr : Real.smoothTransition (16 * ‖y‖ ^ 2 - 4) = 1 :=
      Real.smoothTransition.one_of_one_le (by nlinarith)
    simp [quatRadial, hr]
  rw [hall, integral_const_mul, integral_const_mul, integral_fun_norm_addHaar volume quatRadial,
    finrank_euclideanSpace_fin]
  simp only [Measure.real, hball, nsmul_eq_mul, smul_eq_mul,
    show (4 : ℕ) - 1 = 3 from rfl, integral_quatRadial]
  field_simp
  norm_num

/-- **The Pontryagin number of the quaternion framing of the three-sphere is two.** -/
theorem isFramingNumber_quatFrame_two :
    IsFramingNumber (sphereOrientation 3) quatFrame 2 := by
  let : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  obtain ⟨cov, hsm, hcov⟩ := exists_covariantDerivative_of_immersion contMDiff_fourBallVal
    fourBallDeriv fourBallDeriv_apply (contDiff_frameForm isLocalFrameOn_quatFrame)
  have hp := isParallelNearBoundary_fourBall isLocalFrameOn_quatFrame hcov
  refine ⟨isFraming_quatFrame, isLocalFrameOn_quatFrame, fourBall, 0, cov, isSignature_fourBall,
    hsm, hp, ?_⟩
  simp [integral_pontryaginForm_fourBall_quatFrame hsm hp]

end Manifold

end
