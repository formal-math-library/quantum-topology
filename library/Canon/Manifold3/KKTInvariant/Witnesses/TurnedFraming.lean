/-
Framings turned in a ball.
-/
import Canon.Lemmas.FurtherTheory.KKT.RotationNumber
import Canon.Lemmas.Gauge.KirkKlassen.FrameSign
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Pontryagin.RotationDegree
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Manifold3.KKT.Anomaly.AnomalySeries

/-!
# Framings turned in a ball

A framing that is standard within the radius `r` of the point at infinity is turned, in a ball
between the radii `r/2` and `r`, by a map of degree one into the rotations.  Its Pontryagin number
grows by four, and the series of some propagator of the new framing has the logarithm of the old one
plus the series of the faces of total collision.
-/

noncomputable section

namespace Manifold3.KKTInvariantWitnesses

open Jacobi Set Filter Topology MeasureTheory Module Manifold3.KKT
open scoped Manifold ContDiff RealInnerProductSpace
open Jacobi.Convergence (tripleDet)

/-- The rotation keeps inner products. -/
theorem inner_twistRotation (x u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪Manifold.twistRotation x u, Manifold.twistRotation x v⟫ = ⟪u, v⟫ := by
  have h := Manifold.twistScalar_sq_add x
  simp only [Manifold.twistRotation_apply, inner_neg_neg, Manifold.TranslationFilling.turn_apply,
    Manifold.TranslationFilling.norm_sq_three, Manifold.TranslationFilling.inner_three,
    Manifold.TranslationFilling.cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h ⊢
  generalize Manifold.twistScalar x = a at h ⊢
  generalize Manifold.twistFactor x = k at h ⊢
  linear_combination (((k * x 0) ^ 2 + (k * x 1) ^ 2 + (k * x 2) ^ 2 + a ^ 2 + 1) *
    (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)) * h

/-- A frame is the Gram–Schmidt frame of itself. -/
theorem rowFrame_eq_self {h : Fin 3 → R3} (hh : IsFrame h) : rowFrame h = h := by
  have hi := orthonormal_iff_ite.1 hh.1
  have hn : ∀ i, ‖h i‖ = 1 := hh.1.1
  have hs : secondRest h = h 1 := by simp [secondRest, hn, hi]
  have hc : cross (h 0) (h 1) = h 2 := by
    conv_lhs => rw [← sum_inner_frame hh (cross (h 0) (h 1))]
    have e : ∀ i, ⟪cross (h 0) (h 1), h i⟫ = tripleDet (h 0) (h 1) (h i) := fun i => by
      simp [inner_eq_sum, cross_apply, tripleDet]
      ring
    simp [Fin.sum_univ_three, real_inner_comm (cross (h 0) (h 1)), e, hh.2]
    simp [tripleDet]
    ring_nf
    simp
  funext i
  fin_cases i <;> simp [rowFrame, hn, hs, hc]

/-- The identity is its own rotation factor. -/
theorem rowEnd_rowFrame_one : rowEnd (rowFrame (endRows (1 : EndThree))) = 1 := by
  rw [endRows_one, rowFrame_standard, ← endRows_one, rowEnd_endRows]

/-- The rows of the rotation are a frame, so it is its own rotation factor. -/
theorem rowEnd_rowFrame_twistRotation (x : EuclideanSpace ℝ (Fin 3)) :
    rowEnd (rowFrame (endRows (Manifold.twistRotation x))) = Manifold.twistRotation x := by
  set A := Manifold.twistRotation x with hA
  have hrow : ∀ i v, ⟪endRows A i, v⟫ = A v i := fun i v => by
    rw [← rowEnd_apply, rowEnd_endRows]
  have hon : Orthonormal ℝ (endRows A) := by
    choose u hu using fun i : Fin 3 =>
      (Manifold.bijective_twistRotation x).2 (EuclideanSpace.single i 1)
    have hrows : ∀ i, endRows A i = u i := fun i => ext_inner_right ℝ fun v => by
      rw [hrow, ← inner_twistRotation x (u i) v, hu, EuclideanSpace.inner_single_left]
      simp [hA]
    refine orthonormal_iff_ite.2 fun i j => ?_
    rw [hrows, hrows, ← inner_twistRotation x, hu, hu, EuclideanSpace.inner_single_left]
    simp [PiLp.single_apply]
  rw [rowFrame_eq_self ⟨hon, by rw [tripleDet_endRows]; exact Manifold.det_twistRotation x⟩,
    rowEnd_endRows]

/-- The change from a framing to the framing turned by `g` is `g`. -/
theorem changeRows_frameMul {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {e : EuclideanSpace ℝ (Fin 3) → M}
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) {g : M → EndThree}
    (hg : ∀ p, (g p).det = 1) (h0 : g (e 0) = 1) :
    changeRows e τ (frameMul τ g) = fun p => endRows (g p) := by
  funext p
  refine congrArg endRows ?_
  by_cases hp : p = e 0
  · subst hp
    rw [endRatio, if_pos rfl, h0]
  · refine (endRatio_of_ne hp).trans (ContinuousLinearMap.ext fun v => ?_)
    rw [frameRatio_apply, frameMul_apply _ _ (bijective_of_det_pos (by rw [hg]; exact one_pos)),
      LinearEquiv.symm_apply_apply]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {e : EuclideanSpace ℝ (Fin 3) → M} {r : ℝ}

/-- The ball of radius two moved between the spheres of radii `r/2` and `r`, with a reflection. -/
def shellBall (r : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 (3 * r / 4) - (r / 8) • w

theorem norm_shellBall (hr : 0 < r) {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ < 2) :
    r / 2 < ‖shellBall r w‖ ∧ ‖shellBall r w‖ < r := by
  have h1 : ‖(EuclideanSpace.single 0 (3 * r / 4) : EuclideanSpace ℝ (Fin 3))‖ = 3 * r / 4 := by
    simp [abs_of_pos hr]
  have h2 : ‖(r / 8) • w‖ < r / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  constructor
  · have := norm_sub_norm_le (EuclideanSpace.single 0 (3 * r / 4)) ((r / 8) • w)
    rw [shellBall]
    linarith
  · exact (norm_sub_le _ _).trans_lt (by linarith)

theorem injective_shellBall (hr : 0 < r) : Function.Injective (shellBall r) := fun _ _ h =>
  smul_right_injective _ (by positivity : r / 8 ≠ 0) (sub_right_injective h)

/-- The derivative of the move. -/
theorem hasFDerivAt_shellBall (w : EuclideanSpace ℝ (Fin 3)) : HasFDerivAt (shellBall r)
    (-((r / 8) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) w :=
  ((hasFDerivAt_id w).const_smul (r / 8)).const_sub _

/-- The move reverses the orientation. -/
theorem preservesAt_neg_shellBall (hr : 0 < r) (w : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (-Manifold.Orientation.euclidean 3)
      (shellBall r) w := by
  let A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.smulOfNeZero ℝ _ (-(r / 8)) (by linarith : -(r / 8) < 0).ne
  have hA : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A
      ((Manifold.Orientation.euclidean 3).toFun 0) =
        -(Manifold.Orientation.euclidean 3).toFun 0 := by
    refine (_root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp)).2 ?_
    rw [show A.toLinearMap = (-(r / 8)) • LinearMap.id from rfl, LinearMap.det_smul,
      LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    exact Odd.pow_neg (by decide) (by linarith)
  refine ⟨A, fun v => ?_, (Manifold.Orientation.reindex_finCongr_self _ _).trans hA⟩
  rw [mfderiv_eq_fderiv, (hasFDerivAt_shellBall w).fderiv]
  exact neg_smul (r / 8) (show EuclideanSpace ℝ (Fin 3) from v)

open Classical in
/-- The rotation on the moved ball, one elsewhere. -/
def localTwist (e : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ) (x : M) : EndThree :=
  if h : ∃ w, ‖w‖ < 2 ∧ e (shellBall r w) = x then Manifold.twistRotation h.choose else 1

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The rotation has determinant one. -/
theorem det_localTwist (x : M) : (localTwist e r x).det = 1 := by
  unfold localTwist
  split_ifs with h
  · exact Manifold.det_twistRotation _
  · exact LinearMap.det_id

section Ball

variable (he : Manifold.IsEndParametrisation o e) (hr : 0 < r) (hr1 : r ≤ 1)
include he hr hr1

/-- The moved ball is parametrised injectively. -/
theorem injOn_comp_shellBall : InjOn (e ∘ shellBall r) (Metric.ball 0 2) := fun _ ha _ hb h =>
  injective_shellBall hr (he.2.1
    (mem_ball_zero_iff.2 ((norm_shellBall hr (mem_ball_zero_iff.1 ha)).2.trans_le hr1))
    (mem_ball_zero_iff.2 ((norm_shellBall hr (mem_ball_zero_iff.1 hb)).2.trans_le hr1)) h)

/-- On the moved ball the rotation is the one of three-space. -/
theorem localTwist_shellBall {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ < 2) :
    localTwist e r (e (shellBall r w)) = Manifold.twistRotation w := by
  have h : ∃ u, ‖u‖ < 2 ∧ e (shellBall r u) = e (shellBall r w) := ⟨w, hw, rfl⟩
  rw [localTwist, dif_pos h]
  exact congrArg _ (injOn_comp_shellBall he hr hr1 (mem_ball_zero_iff.2 h.choose_spec.1)
    (mem_ball_zero_iff.2 hw) h.choose_spec.2)

/-- Within the radius `r/2` the rotation is one. -/
theorem localTwist_end {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ < r / 2) :
    localTwist e r (e w) = 1 := by
  refine dif_neg ?_
  rintro ⟨u, hu, h⟩
  have h1 := norm_shellBall hr hu
  have := he.2.1 (mem_ball_zero_iff.2 (h1.2.trans_le hr1))
    (mem_ball_zero_iff.2 (hw.trans_le (by linarith))) h
  rw [this] at h1
  linarith

/-- The moved ball is parametrised by local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_comp_shellBall {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ < 2) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e ∘ shellBall r) w := by
  have h1 := he.1 ⟨shellBall r w, mem_ball_zero_iff.2 ((norm_shellBall hr hw).2.trans_le hr1)⟩
  let Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    { toFun := shellBall r
      invFun := fun v => (r / 8)⁻¹ • (EuclideanSpace.single 0 (3 * r / 4) - v)
      left_inv := fun v => by
        show (r / 8)⁻¹ • (EuclideanSpace.single 0 (3 * r / 4) - shellBall r v) = v
        rw [shellBall, sub_sub_cancel, inv_smul_smul₀ (by positivity)]
      right_inv := fun v => by
        rw [shellBall, smul_inv_smul₀ (by positivity), sub_sub_cancel]
      contMDiff_toFun := (contDiff_const.sub (contDiff_id.const_smul (r / 8))).contMDiff
      contMDiff_invFun := ((contDiff_const.sub contDiff_id).const_smul (r / 8)⁻¹).contMDiff }
  exact IsLocalDiffeomorphAt.comp (𝓡 3) M (Φ.isLocalDiffeomorph w) h1

/-- Off the moved ball the rotation is one nearby. -/
theorem localTwist_eventuallyEq_one [T2Space M] {x : M}
    (hx : x ∉ (e ∘ shellBall r) '' Metric.ball 0 2) : localTwist e r =ᶠ[𝓝 x] fun _ => 1 := by
  have hc : IsCompact ((e ∘ shellBall r) '' Metric.closedBall 0 1) := by
    refine (isCompact_closedBall _ _).image_of_continuousOn fun w hw => ?_
    exact (isLocalDiffeomorphAt_comp_shellBall he hr hr1 ((mem_closedBall_zero_iff.1 hw).trans_lt
      one_lt_two)).contMDiffAt.continuousAt.continuousWithinAt
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds fun h =>
    hx (image_mono (Metric.closedBall_subset_ball one_lt_two) h)] with q hq
  unfold localTwist
  split_ifs with h
  · refine Manifold.twistRotation_eq_one (not_lt.1 fun hlt => hq ⟨_, ?_, h.choose_spec.2⟩)
    exact mem_closedBall_zero_iff.2 hlt.le
  · rfl

/-- The rotation is smooth. -/
theorem contMDiff_localTwist [T2Space M] : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ (localTwist e r) := by
  intro x
  by_cases hx : x ∈ (e ∘ shellBall r) '' Metric.ball 0 2
  · obtain ⟨w, hw, rfl⟩ := hx
    rw [mem_ball_zero_iff] at hw
    have hd := isLocalDiffeomorphAt_comp_shellBall he hr hr1 hw
    refine ((Manifold.contDiff_twistRotation.contMDiff _).comp _
      hd.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ q in 𝓝 ((e ∘ shellBall r) w), ‖hd.localInverse q‖ < 2 := by
      refine hd.localInverse_contMDiffAt.continuousAt.norm.eventually_lt continuousAt_const ?_
      exact (congrArg norm hd.localInverse_eventuallyEq_left.self_of_nhds).trans_lt hw
    filter_upwards [hd.localInverse_eventuallyEq_right, h2] with q hq hq2
    have hq' : e (shellBall r (hd.localInverse q)) = q := hq
    conv_lhs => rw [← hq']
    exact localTwist_shellBall he hr hr1 hq2
  · exact contMDiffAt_const.congr_of_eventuallyEq (localTwist_eventuallyEq_one he hr hr1 hx)

/-- The parametrisation of the moved ball keeps the orientation, as `e` and the reflection reverse
it. -/
theorem preservesAt_comp_shellBall {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ < 2) :
    (Manifold.Orientation.euclidean 3).PreservesAt o (e ∘ shellBall r) w := by
  have hw' : shellBall r w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    mem_ball_zero_iff.2 ((norm_shellBall hr hw).2.trans_le hr1)
  exact (he.2.2 _ hw').of_neg_right.comp (preservesAt_neg_shellBall hr w)
    ((he.1 ⟨_, hw'⟩).mdifferentiableAt (by simp))
    (hasFDerivAt_shellBall w).differentiableAt.mdifferentiableAt

/-- The integral of the three-form of the rotation. -/
theorem integral_cubeTraceForm_localTwist [T2Space M] [CompactSpace M] :
    Manifold.integral (𝓡 3) o (cubeTraceForm (localTwist e r)) = -96 * Real.pi ^ 2 := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ((EuclideanSpace.basisFun (Fin 3) ℝ).reindex (finCongr hn.symm)).toBasis
  have hb : b.addHaar = volume := OrthonormalBasis.addHaar_eq_volume _
  have hbo : b.orientation = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (finCongr hn.symm) (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
    rw [← Basis.orientation_reindex]
    congr 1
    exact Basis.eq_of_apply_eq fun i => by simp [b]
  have hd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2,
      MDifferentiableAt (𝓡 3) (𝓡 3) (e ∘ shellBall r) z := fun z hz =>
    (isLocalDiffeomorphAt_comp_shellBall he hr hr1
      (mem_ball_zero_iff.1 hz)).contMDiffAt.mdifferentiableAt (by simp)
  rw [Manifold.integral_eq_setIntegral_of_null (𝓡 3) _
    (continuousInCharts_cubeTraceForm (contMDiff_localTwist he hr hr1) fun p =>
      bijective_of_det_pos (by rw [det_localTwist]; exact one_pos))
    hn.symm b Metric.isOpen_ball.measurableSet hd (injOn_comp_shellBall he hr hr1) fun c => by
      convert measure_empty (μ := b.addHaar)
      exact eq_empty_of_forall_notMem fun y hy =>
        hy.2.1 (cubeTraceForm_eventually_one (localTwist_eventuallyEq_one he hr hr1 hy.2.2)), hb]
  have hout : ∀ z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2,
      cubeTraceForm Manifold.twistRotation z (fun i => EuclideanSpace.single i 1) = 0 :=
    fun z hz => by
      have h : Manifold.twistRotation =ᶠ[𝓝 z] fun _ => 1 := by
        have hz' : 1 < ‖z‖ := one_lt_two.trans_le (not_lt.1 fun h => hz (mem_ball_zero_iff.2 h))
        filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz')] with y hy
        exact Manifold.twistRotation_eq_one hy.le
      rw [cubeTraceForm_eventually_one h]
      rfl
  rw [← Manifold.integral_cubeTraceForm_twistRotation,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
  have hsign : Manifold.frameSign (o.toFun ((e ∘ shellBall r) z))
      (fun i => mfderiv (𝓡 3) (𝓡 3) (e ∘ shellBall r) z (b i)) = 1 :=
    (Manifold.frameSign_mfderiv_of_preservesAt (preservesAt_comp_shellBall he hr hr1
      (mem_ball_zero_iff.1 hz)) rfl (fun i => b i)).trans (Manifold.frameSign_basis_of_eq hbo)
  show Manifold.frameSign _ _ • _ = _
  rw [hsign, one_smul]
  have heq : Manifold.twistRotation =ᶠ[𝓝 z] localTwist e r ∘ (e ∘ shellBall r) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact (localTwist_shellBall he hr hr1 (mem_ball_zero_iff.1 hy)).symm
  refine (cubeTraceForm_apply _ _ _).trans ((cubeTraceForm_apply _ _ _).trans ?_).symm
  have hmc : ∀ v : EuclideanSpace ℝ (Fin 3),
      maurerCartan (localTwist e r) ((e ∘ shellBall r) z)
        (mfderiv (𝓡 3) (𝓡 3) (e ∘ shellBall r) z v) =
        maurerCartan Manifold.twistRotation z v := fun v => by
    refine (maurerCartan_apply _ _ _).trans ((maurerCartan_apply _ _ _).trans ?_).symm
    rw [heq.self_of_nhds]
    refine congrArg _ ?_
    show mfderiv (𝓡 3) 𝓘(ℝ, EndThree) Manifold.twistRotation z v = _
    rw [heq.mfderiv_eq]
    exact congrArg (fun L => L v) (mfderiv_comp z
      ((contMDiff_localTwist he hr hr1 _).mdifferentiableAt (by simp)) (hd z hz))
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [hmc]
  simp [b]

end Ball

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The rotation is its own rotation factor. -/
theorem turningFactor_localTwist :
    turningFactor (fun p : M => endRows (localTwist e r p)) = localTwist e r := by
  funext x
  show rowEnd (rowFrame (endRows (localTwist e r x))) = localTwist e r x
  unfold localTwist
  split_ifs
  · exact rowEnd_rowFrame_twistRotation _
  · exact rowEnd_rowFrame_one

/-- **Every framing can be turned in a ball**: its number grows by four, and the series of some
propagator of the turned framing has `framingAnomaly` more in its logarithm. -/
theorem exists_turned {M : BordismB.ClosedOrientedManifold 3}
    {e : EuclideanSpace ℝ (Fin 3) → M.carrier} {r : ℝ}
    {τ : (x : M.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    {η : (q : M.carrier × M.carrier) → TangentSpace ((𝓡 3).prod (𝓡 3)) q [⋀^Fin 2]→L[ℝ] ℝ}
    {Z : Space.Completed ℝ} (hη : Manifold.IsPropagator M.orientation e r τ η)
    (hZ : Space.IsConfigurationSeries M.orientation η Z) :
    ∃ τ' η' Z', Manifold.IsPropagator M.orientation e (r / 2) τ' η' ∧
      Space.IsConfigurationSeries M.orientation η' Z' ∧
      GradedCompletion.log Z' = GradedCompletion.log Z + framingAnomaly ∧
      ∀ p, Manifold.IsAsymptoticFramingNumber M.orientation e (r / 2) τ p →
        Manifold.IsAsymptoticFramingNumber M.orientation e (r / 2) τ' (p + 4) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  obtain ⟨he, hr, hr1, -⟩ := id hη.1
  have hη₂ := hη.of_eqOn he (half_pos hr) (half_le_self hr.le) fun _ _ => rfl
  have hs' := isStandardAtInfinity_frameMul hη₂.1 (contMDiff_localTwist he hr hr1)
    (fun p => by rw [det_localTwist]; exact one_pos) fun _ hw => localTwist_end he hr hr1 hw
  have hT : Manifold.integral (𝓡 3) M.orientation
      (cubeTraceForm (turningFactor (changeRows e τ (frameMul τ (localTwist e r))))) =
        -96 * Real.pi ^ 2 := by
    rw [changeRows_frameMul _ det_localTwist (localTwist_end he hr hr1 (by simpa using hr)),
      turningFactor_localTwist, integral_cubeTraceForm_localTwist he hr hr1]
  obtain ⟨η', Z', hη', hZ', h⟩ := FurtherTheory.RotationNumber.exists_propagator_log_eq hη₂ hs' hZ
  refine ⟨_, η', Z', hη', hZ', ?_, fun p hp => ?_⟩
  · rw [h, hT, show -(1 / (24 * Real.pi ^ 2)) * (-96 * Real.pi ^ 2) / 4 = (1 : ℝ) by
      field_simp; ring, one_smul, add_comm, framingAnomaly]
  · have hp' := FurtherTheory.RotationNumber.isAsymptoticFramingNumber_turning hs' hp
    rwa [hT, show 1 / (24 * Real.pi ^ 2) * (-96 * Real.pi ^ 2) = (-4 : ℝ) by field_simp; ring,
      sub_neg_eq_add] at hp'

end Manifold3.KKTInvariantWitnesses

end
