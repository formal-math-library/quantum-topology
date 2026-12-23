/-
The torus whose seam is turned by a quarter: its parameter is not real.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Band
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Stretch

/-!
# The turned torus

The imaginary part of the coordinate `ℓ t + 2 π i s` of the torus is raised by `π β t / 2`, with
`β` the twist.  This changes nothing where `β` vanishes and makes the period `P + π i / 2`.  On the
band over the discs the coordinate keeps its modulus and turns by at most a right angle, so that it
is `u` on the collar at the north pole and has its argument pinned, while at the south pole it is
a parameter which is not real divided by `1 / u`.

## Main results

* `FarTopology.PlumbedTorus.turnedCurve`: the turned torus with its further point and coordinate.
* `FarTopology.PlumbedTorus.not_plumbed_turned`: no real parameter fits both collars.
-/

open Set Module Metric BordismB BordismB.MarkedSurface BordismB.SphereTorus
  FarTopology.ConformalBlocks
open scoped Manifold ContDiff Topology ComplexConjugate Real

noncomputable section

namespace FarTopology.PlumbedTorus

open Manifold (FlatTorus)
open RoundSphere (pos neg planeCoordinate)

attribute [local instance] PoleSphere.chartedSpace

/-! ### The structure -/

/-- The angle by which the coordinate is turned over the real part `x`. -/
def turnAngle (x : ℝ) : ℝ :=
  π / 2 * twist (potentialInverse x)

/-- The angle at the potential of `t` is a quarter turn times the twist at `t`. -/
theorem turnAngle_potential (t : ℝ) : turnAngle (potential t) = π / 2 * twist t := by
  rw [turnAngle, potentialInverse_potential]

/-- The angle is continuous. -/
theorem continuous_turnAngle : Continuous turnAngle :=
  continuous_const.mul (contDiff_twist.continuous.comp potentialInverse.continuous)

/-- Where `3/8 ≤ ρ ≤ 8/3` nothing is turned. -/
theorem turnAngle_log {ρ : ℝ} (h : 3 / 8 ≤ ρ) (h' : ρ ≤ 8 / 3) :
    turnAngle (Real.log ρ) = 0 := by
  have hρ : 0 < ρ := by linarith
  have hr := radius_level hρ
  conv_lhs => rw [← hr, ← potential_eq_log (level_pos hρ) (level_lt_one ρ) (by rwa [hr])
    (by rwa [hr]), turnAngle_potential]
  rw [twist_eq_zero (level_pos hρ) (level_lt_one ρ) (by rwa [hr]) (by rwa [hr]), mul_zero]

/-- The turn of the plane along the imaginary axis. -/
def turnPlane : ℂ ≃ₜ ℂ where
  toFun ζ := ζ + (turnAngle ζ.re : ℂ) * Complex.I
  invFun ζ := ζ - (turnAngle ζ.re : ℂ) * Complex.I
  left_inv ζ := by simp
  right_inv ζ := by simp
  continuous_toFun := continuous_id.add ((Complex.continuous_ofReal.comp
    (continuous_turnAngle.comp Complex.continuous_re)).mul continuous_const)
  continuous_invFun := continuous_id.sub ((Complex.continuous_ofReal.comp
    (continuous_turnAngle.comp Complex.continuous_re)).mul continuous_const)

/-- The turn keeps the real part and raises the imaginary part by the angle. -/
theorem turnPlane_apply (ζ : ℂ) : turnPlane ζ = ζ + (turnAngle ζ.re : ℂ) * Complex.I :=
  rfl

/-- The inverse turn. -/
theorem turnPlane_symm_apply (ζ : ℂ) :
    turnPlane.symm ζ = ζ - (turnAngle ζ.re : ℂ) * Complex.I :=
  rfl

/-- The turned coordinate of a point of the cylinder. -/
theorem turnPlane_cylinder (z : EuclideanSpace ℝ (Fin 2)) :
    turnPlane (cylinder 0 z) = (potential (z 0) : ℂ) +
      ((2 * π * z 1 + π / 2 * twist (z 0) : ℝ) : ℂ) * Complex.I := by
  simp [turnPlane_apply, cylinder_apply, turnAngle_potential]
  ring

/-- The turned coordinate on the torus near the class of `z`. -/
def turnedChart (z : EuclideanSpace ℝ (Fin 2)) : OpenPartialHomeomorph (FlatTorus 2) ℂ :=
  torusChart 0 z ≫ₕ turnPlane.toOpenPartialHomeomorph

/-- A turned chart is defined where the chart of the torus is. -/
theorem mem_turnedChart_source {z : EuclideanSpace ℝ (Fin 2)} {q : FlatTorus 2} :
    q ∈ (turnedChart z).source ↔ q ∈ (torusChart 0 z).source := by
  simp [turnedChart]

/-- The point of the torus with a given turned coordinate. -/
theorem turnedChart_symm (z : EuclideanSpace ℝ (Fin 2)) (η : ℂ) :
    (turnedChart z).symm η = FlatTorus.proj ((cylinder 0).symm (turnPlane.symm η)) :=
  congrFun (Manifold.FlatTorus.isLocalHomeomorph_proj.localInverseAt_symm z) _

/-- The atlas of the turned coordinates. -/
@[instance_reducible] def turnedSpace : ChartedSpace ℂ (FlatTorus 2) where
  atlas := range turnedChart
  chartAt q := turnedChart (FlatTorus.lift q)
  mem_chart_source q := mem_turnedChart_source.2 <| by
    simpa only [FlatTorus.proj_lift] using proj_mem_torusChart_source (k := 0) (FlatTorus.lift q)
  chart_mem_atlas q := mem_range_self _

/-- The turned charts differ by translations, so they form a complex atlas. -/
theorem isManifold_turned : letI := turnedSpace; IsManifold 𝓘(ℂ) ω (FlatTorus 2) := by
  let := turnedSpace
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω _ ?_
  rintro _ _ ⟨z, rfl⟩ ⟨z', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id_eq, id_eq, range_id, inter_univ]
  intro w hw
  refine ContDiffAt.contDiffWithinAt ?_
  set v := (cylinder 0).symm (turnPlane.symm w)
  have hv : FlatTorus.proj v ∈ (turnedChart z').source := turnedChart_symm z w ▸ hw.2
  obtain ⟨m, n, h⟩ :=
    eventually_localInverseAt_eq (mem_torusChart_source.1 (mem_turnedChart_source.1 hv))
  refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_id.add (contDiffAt_const
    (c := ((m * period : ℝ) : ℂ) + ((2 * π * n + π / 2 * m : ℝ) : ℂ) * Complex.I))) ?_
  filter_upwards [((cylinder 0).symm.continuous.comp turnPlane.symm.continuous
    ).continuousAt.eventually h] with u hu
  change turnedChart z' ((turnedChart z).symm u) = _
  rw [turnedChart_symm]
  change turnPlane (cylinder 0 (Manifold.FlatTorus.isLocalHomeomorph_proj.localInverseAt z'
    (FlatTorus.proj (((cylinder 0).symm ∘ turnPlane.symm) u)))) = _
  rw [hu]
  simp only [turnPlane_cylinder, Function.comp_apply, PiLp.add_apply]
  conv_rhs => rw [id, ← turnPlane.apply_symm_apply u,
    ← (cylinder 0).apply_symm_apply (turnPlane.symm u), turnPlane_cylinder]
  simp [potential_add_intCast, twist_add_intCast]
  ring

/-- The turned coordinate of the plane is smooth over the reals. -/
theorem contDiff_turned : ContDiff ℝ ∞ fun z => turnPlane (cylinder 0 z) := by
  simp only [turnPlane_cylinder]
  have h : ∀ i, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => z i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_potential.comp (h 0))).add
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (h 1)).add
      (contDiff_const.mul (contDiff_twist.comp (h 0))))).mul contDiff_const)

/-- A turned chart lies in the atlas of the turned torus. -/
theorem mem_maximalAtlas_turned (z : EuclideanSpace ℝ (Fin 2)) :
    letI := turnedSpace
    turnedChart z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (FlatTorus 2) :=
  letI := turnedSpace
  haveI := isManifold_turned
  IsManifold.subset_maximalAtlas ⟨z, rfl⟩

/-- The turned coordinate of the plane preserves the orientation. -/
theorem preservesAt_turned (z : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.Orientation.euclidean 2).PreservesAt planeOrientation
      (fun v => turnPlane (cylinder 0 v)) z := by
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v => !₂[potential (v 0), 2 * π * v 1 + π / 2 * twist (v 0)] with hf
  have he : (fun v => turnPlane (cylinder 0 v)) = planeCoordinate ∘ f := funext fun v => by
    simp [hf, turnPlane_cylinder, planeCoordinate_apply]
  have hfd : ContDiff ℝ ∞ f := contDiff_euclidean.2 fun i => by
    fin_cases i
    · exact contDiff_potential.comp (contDiff_euclidean.1 contDiff_id 0)
    · exact (contDiff_const.mul (contDiff_euclidean.1 contDiff_id 1)).add
        (contDiff_const.mul (contDiff_twist.comp (contDiff_euclidean.1 contDiff_id 0)))
  rw [he]
  refine (RoundSphere.preservesAt_planeCoordinate (f z)).comp
    (Manifold.Orientation.preservesAt_of_det_mfderiv_pos (f := f)
      (o := Manifold.Orientation.euclidean 2) (o₂ := Manifold.Orientation.euclidean 2) (x := z)
      rfl rfl mfderiv_eq_fderiv ?_)
    (planeCoordinate.toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiableAt
      (n := ∞) (by simp))
    (hfd.contMDiff.mdifferentiableAt (by simp))
  have hi := hasFDerivWithinAt_euclidean.1
    ((hfd.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt (s := univ))
  have p : ∀ i : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have e0 := (hasFDerivWithinAt_univ.1 (hi 0)).unique
    ((hasDerivAt_potential _).comp_hasFDerivAt z (p 0))
  have e1 := (hasFDerivWithinAt_univ.1 (hi 1)).unique (((p 1).const_mul (2 * π)).add
    (((hasDerivAt_twist _).comp_hasFDerivAt z (p 0)).const_mul (π / 2)))
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  have c0 := fun v => congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) e0
  have c1 := fun v => congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) e1
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    PiLp.proj_apply, smul_eq_mul] at c0 c1
  simp [LinearMap.toMatrix_apply, c0, c1]
  nlinarith [Real.pi_pos, one_le_density (z 0)]

/-- A turned chart is smooth on the flat torus. -/
theorem contMDiffOn_turnedChart (z : EuclideanSpace ℝ (Fin 2)) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (turnedChart z) (turnedChart z).source :=
  contDiff_turned.contMDiff.comp_contMDiffOn
    ((Manifold.FlatTorus.isLocalHomeomorph_proj.contMDiffOn_localInverseAt FlatTorus.proj_lift rfl
      (FlatTorus.exists_deck ∞) z).mono fun _ hq =>
        mem_torusChart_source.1 (mem_turnedChart_source.1 hq))

/-- A turned chart preserves the orientation of the flat torus. -/
theorem preservesAt_turnedChart (z : EuclideanSpace ℝ (Fin 2)) {q : FlatTorus 2}
    (hq : q ∈ (turnedChart z).source) :
    (FlatTorus.orientation 2).PreservesAt planeOrientation (turnedChart z) q := by
  set h := Manifold.FlatTorus.isLocalHomeomorph_proj (d := 2)
  have hs := mem_torusChart_source.1 (mem_turnedChart_source.1 hq)
  obtain ⟨v, hv, rfl⟩ : ∃ v, v ∈ (h.localInverseAt z).target ∧ FlatTorus.proj v = q :=
    ⟨_, (h.localInverseAt z).map_source hs, h.apply_localInverseAt_of_mem hs⟩
  have key := h.localInverseAt_comp_eventuallyEq (x := v) (y := v) (φ := id) continuousAt_id rfl
    (Filter.Eventually.of_forall fun _ => rfl) hv
  refine Manifold.Orientation.PreservesAt.of_comp_right (FlatTorus.preserves_proj 2 v)
    ((preservesAt_turned v).congr_of_eventuallyEq ?_)
    (((contMDiffOn_turnedChart z).contMDiffAt ((turnedChart z).open_source.mem_nhds hq))
      |>.mdifferentiableAt (by simp))
    ((FlatTorus.contMDiff_proj 1 v).mdifferentiableAt one_ne_zero)
  filter_upwards [key] with u hu
  exact congrArg (fun v => turnPlane (cylinder 0 v)) hu.symm

/-- The turned complex structure on the torus. -/
def turnedStructure : ComplexStructure flatTorus where
  chartedSpace := turnedSpace
  isRiemannSurface := @RiemannSurface.mk _ _ turnedSpace isManifold_turned inferInstance
  contMDiffOn_chart := by
    rintro _ ⟨z, rfl⟩
    exact contMDiffOn_turnedChart z
  preservesAt_chart := by
    rintro _ ⟨z, rfl⟩ q hq
    exact preservesAt_turnedChart z hq

/-- Where `3/8 < tan (π t / 2) < 8/3` the turned coordinate is the coordinate. -/
theorem eventually_turnedChart_eq {z : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < z 0) (h1 : z 0 < 1)
    (h : 3 / 8 < radius (z 0)) (h' : radius (z 0) < 8 / 3) :
    ∀ᶠ q in 𝓝 (FlatTorus.proj z), turnedChart z q = torusChart 0 z q := by
  have hU : IsOpen {ζ : ℂ | Real.exp ζ.re ∈ Ioo (3 / 8 : ℝ) (8 / 3)} :=
    isOpen_Ioo.preimage (Real.continuous_exp.comp Complex.continuous_re)
  have hz : torusChart 0 z (FlatTorus.proj z) ∈
      {ζ : ℂ | Real.exp ζ.re ∈ Ioo (3 / 8 : ℝ) (8 / 3)} := by
    rw [mem_ofPred_eq, torusChart_proj, ← Complex.norm_exp, norm_exp_cylinder,
      potential_eq_log h0 h1 h.le h'.le, Real.exp_log (radius_pos h0 h1)]
    exact ⟨h, h'⟩
  filter_upwards [((torusChart 0 z).continuousAt (proj_mem_torusChart_source z)).eventually
    (hU.mem_nhds hz)] with q hq
  change turnPlane (torusChart 0 z q) = torusChart 0 z q
  have he := turnAngle_log hq.1.le hq.2.le
  rw [Real.log_exp] at he
  simp [turnPlane_apply, he]

/-! ### The curve -/

/-- The coordinate at the middle of the turned torus. -/
def turnedMidChart : OpenPartialHomeomorph (FlatTorus 2) ℂ :=
  turnedChart !₂[1 / 2, 0] ≫ₕ Complex.expOpenPartialHomeomorph ≫ₕ
    (Homeomorph.addRight (-1 : ℂ)).toOpenPartialHomeomorph

/-- Near the middle the turned coordinate is the coordinate. -/
theorem eventually_turnedMidChart_eq :
    ∀ᶠ q in 𝓝 midPoint, turnedMidChart q = midChart 0 q := by
  have h : radius (1 / 2) = 1 := by
    rw [radius, show π * (1 / 2) = π / 2 by ring]
    simp
  filter_upwards [eventually_turnedChart_eq (z := !₂[1 / 2, 0]) (by norm_num) (by norm_num)
    (show 3 / 8 < radius (1 / 2) by rw [h]; norm_num)
    (show radius (1 / 2) < 8 / 3 by rw [h]; norm_num)] with q hq
  exact congrArg (fun w => Complex.exp w + -1) hq

/-- The coordinate at the middle is a chart of the turned torus centred there. -/
theorem turnedMidChart_spec :
    letI := turnedSpace
    turnedMidChart ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (FlatTorus 2) ∧
      midPoint ∈ turnedMidChart.source ∧ turnedMidChart midPoint = 0 := by
  let := turnedSpace
  have := isManifold_turned
  have h : turnedChart !₂[1 / 2, 0] midPoint = 0 := by
    change turnPlane (torusChart 0 _ (FlatTorus.proj _)) = 0
    rw [torusChart_proj, cylinder_mid, turnPlane_apply, Complex.zero_re]
    have := turnAngle_log (ρ := 1) (by norm_num) (by norm_num)
    rw [Real.log_one] at this
    simp [this]
  refine ⟨PoleSphere.trans_mem_maximalAtlas (mem_maximalAtlas_turned _) ?_ ?_,
    ⟨mem_turnedChart_source.2 (proj_mem_torusChart_source _), ?_⟩, ?_⟩
  · exact ((differentiable_addRight _).1.comp Complex.differentiable_exp.differentiableOn
      (mapsTo_univ _ _)).mono inter_subset_left
  · exact DifferentiableOn.comp (g := Complex.log) (t := Complex.slitPlane)
      (f := (Homeomorph.addRight (-1 : ℂ)).toOpenPartialHomeomorph.symm)
      (fun z hz => (Complex.differentiableAt_log hz).differentiableWithinAt)
      ((differentiable_addRight _).2.mono (subset_univ _)) fun z hz => hz.2
  · simp only [mem_preimage, OpenPartialHomeomorph.symm_symm]
    rw [h]
    exact ⟨by simp [Complex.expOpenPartialHomeomorph, Real.pi_pos], mem_univ _⟩
  · change Complex.exp (turnedChart _ midPoint) + -1 = 0
    rw [h, Complex.exp_zero, add_neg_cancel]

variable (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
  (r' : FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))

/-- The turned torus with its further point and coordinate. -/
def turnedCurve : PointedCurve (markedTorusWith ∅ r') 1 where
  complexStructure := turnedStructure
  insertion := ⟨((torusCurve r' 0).insertion.1.1, fun _ => turnedMidChart),
    fun i => by
      rcases i with p | i
      exacts [(Finset.notMem_empty _ p.2).elim, turnedMidChart_spec]⟩
  point_inl _ := rfl
  exists_point_mem x := ⟨Sum.inr 0, (connectedComponent_torus x).ge (mem_univ midPoint)⟩
  coord_ray p := (Finset.notMem_empty _ p.2).elim

/-- Where `3/8 < tan (π t / 2) < 8/3` the identity is holomorphic from the turned torus to the
torus. -/
theorem mdifferentiableAt_id_turned {y : FlatTorus 2}
    (h0 : 0 < FlatTorus.lift y 0) (h : 3 / 8 < radius (FlatTorus.lift y 0))
    (h' : radius (FlatTorus.lift y 0) < 8 / 3) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := turnedStructure.Curve)
      (M' := (torusStructure 0).Curve) id y := by
  set z := FlatTorus.lift y
  have hy : FlatTorus.proj z = y := FlatTorus.proj_lift y
  have key := eventually_turnedChart_eq h0 (lift_mem_Ico y 0).2 h h'
  rw [hy] at key
  have hs : y ∈ (torusChart 0 z).source := hy ▸ proj_mem_torusChart_source z
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := turnedStructure.Curve) (turnedChart z) y := by
    let := turnedSpace
    have := isManifold_turned
    exact ((contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_turned z)).contMDiffAt
      ((turnedChart z).open_source.mem_nhds (mem_turnedChart_source.2 hs))).mdifferentiableAt
        (by simp)
  have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M' := (torusStructure 0).Curve)
      (torusChart 0 z).symm (torusChart 0 z y) := by
    let := chartedSpace 0
    have := isManifold (k := 0)
    exact ((contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas z)).contMDiffAt
      ((torusChart 0 z).open_target.mem_nhds ((torusChart 0 z).map_source hs))).mdifferentiableAt
        (by simp)
  rw [← key.self_of_nhds] at h2
  refine (MDifferentiableAt.comp (M := turnedStructure.Curve)
    (M'' := (torusStructure 0).Curve) y h2 h1).congr_of_eventuallyEq ?_
  filter_upwards [key, (torusChart 0 z).open_source.mem_nhds hs] with q hq hq'
  change q = (torusChart 0 z).symm (turnedChart z q)
  rw [hq, (torusChart 0 z).left_inv hq']

/-- Off the discs the collapse is holomorphic on the turned torus. -/
theorem mdifferentiableAt_collapse_turned {y : FlatTorus 2}
    (hy : collapse y ∉
      preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 (3 / 4 / 2)) ∪
        preimageAt r (Sum.inl (southPoint 0 ∅ r)) (closedBall 0 (3 / 4 / 2))) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := turnedStructure.Curve)
      (M' := PoleSphere.complexStructure.Curve) collapse y := by
  obtain ⟨h0, h1⟩ := lift_mem_Ico y 0
  have hn : ¬PoleSphere.chart pos (collapse y) ∈ closedBall 0 (3 / 4 / 2) :=
    fun h => hy (Or.inl ((mem_preimage_north r).2 h))
  rw [mem_closedBall_zero_iff, norm_chart_collapse, not_le] at hn
  have hne : FlatTorus.lift y 0 ≠ 0 := fun h => by norm_num [h, radius] at hn
  have hpos : 0 < FlatTorus.lift y 0 := h0.lt_of_ne' hne
  have hs : ¬PoleSphere.chart neg (collapse y) ∈ closedBall 0 (3 / 4 / 2) :=
    fun h => hy (Or.inr ((mem_preimage_south r).2 ⟨hne, h⟩))
  rw [mem_closedBall_zero_iff, norm_chart_neg_collapse hne, not_le,
    lt_inv_comm₀ (by norm_num) (radius_pos hpos h1)] at hs
  norm_num at hn hs
  exact MDifferentiableAt.comp (M := turnedStructure.Curve)
    (M' := (torusStructure 0).Curve) (M'' := PoleSphere.complexStructure.Curve) (f := id)
    (g := collapse) y (mdifferentiableAt_collapse (k := 0) r hy)
    (mdifferentiableAt_id_turned hpos hn hs)

/-! ### The band -/

/-- The turn of the coordinate of the band, by the angle over the logarithm of the modulus. -/
def turnBand (u : ℂ) : ℂ :=
  Complex.exp ((turnAngle (Real.log ‖u‖) : ℂ) * Complex.I) * u

/-- The turn keeps the modulus. -/
theorem norm_turnBand (u : ℂ) : ‖turnBand u‖ = ‖u‖ := by
  rw [turnBand, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The turn maps each annulus onto itself. -/
theorem bijOn_turnBand (a b : ℝ) :
    BijOn turnBand {z | a < ‖z‖ ∧ ‖z‖ < b} {z | a < ‖z‖ ∧ ‖z‖ < b} := by
  refine ⟨fun u hu => by rwa [mem_ofPred_eq, norm_turnBand], fun u _ u' _ he => ?_, fun u hu => ?_⟩
  · have hn := congrArg norm he
    rw [norm_turnBand, norm_turnBand] at hn
    rw [turnBand, turnBand, hn] at he
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) he
  · refine ⟨Complex.exp ((-turnAngle (Real.log ‖u‖) : ℝ) * Complex.I) * u, ?_, ?_⟩
    · rwa [mem_ofPred_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    · rw [turnBand, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← mul_assoc,
        ← Complex.exp_add]
      simp

/-- The coordinate on the band of the turned torus. -/
def turnedBandCoordinate (y : FlatTorus 2) : ℂ :=
  turnBand (bandCoordinate 0 y)

/-- The coordinate maps the band bijectively onto the annulus. -/
theorem bijOn_turnedBandCoordinate :
    BijOn turnedBandCoordinate
      (collapse ⁻¹' (preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 (3 / 4)) ∪
        preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 (3 / 4))))
      {z | parameter / (3 / 4) < ‖z‖ ∧ ‖z‖ < 3 / 4} :=
  (bijOn_turnBand _ _).comp (bijOn_bandCoordinate r)

/-- The coordinate on the band is holomorphic on the turned torus. -/
theorem mdifferentiableAt_turnedBandCoordinate {z : EuclideanSpace ℝ (Fin 2)}
    (h : |z 0| < 1 / 2) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := turnedStructure.Curve) turnedBandCoordinate
      (FlatTorus.proj z) := by
  let := turnedSpace
  have := isManifold_turned
  set f := Manifold.FlatTorus.isLocalHomeomorph_proj (d := 2)
  have hs : FlatTorus.proj z ∈ (f.localInverseAt z).source :=
    f.apply_self_mem_localInverseAt_source
  refine ((Complex.differentiable_exp _).mdifferentiableAt.comp _
    (((contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_turned z)).contMDiffAt
      ((turnedChart z).open_source.mem_nhds (mem_turnedChart_source.2
        (proj_mem_torusChart_source z)))).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
  have hV : ∀ᶠ v in 𝓝 z, |v 0| < 1 / 2 :=
    ((continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).continuousAt.eventually_lt
      continuousAt_const h)
  filter_upwards [(f.localInverseAt z).open_source.mem_nhds hs,
    ((f.localInverseAt z).continuousAt hs).eventually
      (by rw [f.localInverseAt_apply_self]; exact hV)] with q hq hv
  conv_lhs => rw [← f.apply_localInverseAt_of_mem hq, turnedBandCoordinate,
    bandCoordinate_proj hv]
  change turnBand (Complex.exp _) = Complex.exp (turnPlane (cylinder 0 _))
  rw [turnBand, Complex.norm_exp, Real.log_exp, ← Complex.exp_add, turnPlane_apply, add_comm]
  rfl

/-- On the annulus at the north pole the coordinate on the band is `u`. -/
theorem turnedBandCoordinate_north {y : FlatTorus 2}
    (hy : collapse y ∈ preimageAt r (Sum.inl (northPoint 0 ∅ r))
      (ball 0 (3 / 4) \ closedBall 0 (3 / 4 / 2))) :
    turnedBandCoordinate y = (sphereCurve r).coord (Sum.inl (northPoint 0 ∅ r)) (collapse y) := by
  have hm := (mem_preimage_north r).1 hy
  rw [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hm
  rw [turnedBandCoordinate, bandCoordinate_north r hy]
  change turnBand (sphereCoord r _ (collapse y)) = sphereCoord r _ (collapse y)
  rw [sphereCoord_north, turnBand, turnAngle_log (by linarith [hm.2]) (by linarith [hm.1])]
  simp

/-- A positive number turned by less than a half turn lies in the slit plane. -/
theorem turned_mem_slitPlane {x θ : ℝ} (hx : 0 < x) (h : -(π / 2) ≤ θ) (h' : θ ≤ 0) :
    Complex.exp ((θ : ℂ) * Complex.I) * x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, Complex.re_mul_ofReal, Complex.im_mul_ofReal,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rcases h.lt_or_eq with h | h
  · exact Or.inl (mul_pos (Real.cos_pos_of_mem_Ioo ⟨h, by linarith [Real.pi_pos]⟩) hx)
  · refine Or.inr (mul_ne_zero ?_ hx.ne')
    rw [← h, Real.sin_neg, Real.sin_pi_div_two]
    norm_num

/-- For `|t| < 1/2` the twist lies between `-1` and zero. -/
theorem twist_mem_Icc {t : ℝ} (h : |t| < 1 / 2) : twist t ∈ Icc (-1 : ℝ) 0 := by
  obtain ⟨h0, h1⟩ := abs_lt.1 h
  have he : twist (1 / 2) = 0 := by simp [twist]
  have hl : twist (-(1 / 2)) = -1 := by
    have e := twist_add_one (-(1 / 2))
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, he] at e
    linarith
  exact ⟨hl ▸ monotone_twist h0.le, he ▸ monotone_twist h1.le⟩

/-- If the coordinate on the band times `c` is positive, the turned one avoids the cut. -/
theorem turnedBandCoordinate_mul_mem {z : EuclideanSpace ℝ (Fin 2)} (h : |z 0| < 1 / 2) {c : ℂ}
    {x : ℝ} (hx : 0 < x) (hc : bandCoordinate 0 (FlatTorus.proj z) * c = x) :
    turnedBandCoordinate (FlatTorus.proj z) * c ∈ Complex.slitPlane := by
  rw [turnedBandCoordinate, turnBand, mul_assoc, hc, bandCoordinate_proj h, norm_exp_cylinder,
    Real.log_exp, turnAngle_potential]
  obtain ⟨h0, h1⟩ := twist_mem_Icc h
  exact turned_mem_slitPlane hx (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

/-- At the north pole the coordinate on the band times the conjugate of `u` avoids the cut. -/
theorem pinned_turned_north {y : FlatTorus 2} (hy : y ∉ range (glueing r r').seam)
    (h : collapse y ∈ preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 (3 / 4))) :
    turnedBandCoordinate y *
        conj ((sphereCurve r).coord (Sum.inl (northPoint 0 ∅ r)) (collapse y)) ∈
      Complex.slitPlane := by
  obtain ⟨z, hz, e⟩ := (band_iff r (δ := 3 / 4) (by norm_num) (by norm_num) y).1 (Or.inl h)
  replace h := (mem_preimage_north r).1 h
  rw [mem_ball_zero_iff, norm_chart_collapse] at h
  obtain ⟨h0, h1⟩ := lift_mem_Ico y 0
  have hlt := ((radius_lt_iff h0 h1).1 h).trans (level_lt_half (c := 3 / 4) (by norm_num))
  have hy' : FlatTorus.lift y 0 ≠ 0 := fun e => hy (range_seam ▸ e)
  change turnedBandCoordinate y * conj (sphereCoord r _ (collapse y)) ∈ Complex.slitPlane
  rw [← e]
  refine turnedBandCoordinate_mul_mem (hz.trans (level_lt_half (by norm_num)))
    (x := Real.exp (potential (FlatTorus.lift y 0)) * radius (FlatTorus.lift y 0))
    (mul_pos (Real.exp_pos _) (radius_pos (lift_fst_mem_Ioo hy').1 h1)) ?_
  rw [e, sphereCoord_north, bandCoordinate, if_pos hlt, mul_one, collapse, chart_sphPt,
    cylinder_apply, Int.cast_zero, zero_mul, add_zero, Complex.exp_add, map_mul,
    Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, Complex.exp_neg]
  push_cast
  field_simp [Complex.exp_ne_zero]

/-- At the south pole the coordinate on the band times `1 / u` avoids the cut. -/
theorem pinned_turned_south {y : FlatTorus 2}
    (h : collapse y ∈ preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 (3 / 4))) :
    turnedBandCoordinate y * (sphereCurve r).coord (Sum.inl (southPoint 0 ∅ r)) (collapse y) ∈
      Complex.slitPlane := by
  obtain ⟨z, hz, e⟩ := (band_iff r (δ := 3 / 4) (by norm_num) (by norm_num) y).1 (Or.inr h)
  replace h := (mem_preimage_south r).1 h
  rw [mem_ball_zero_iff] at h
  obtain ⟨hne, h⟩ := h
  obtain ⟨h0, h1⟩ := lift_mem_Ico y 0
  have hpos := radius_pos (lift_fst_mem_Ioo hne).1 h1
  rw [norm_chart_neg_collapse hne, inv_lt_comm₀ hpos (by norm_num), lt_radius_iff h0 h1,
    level_inv (by norm_num)] at h
  change turnedBandCoordinate y * sphereCoord r _ (collapse y) ∈ Complex.slitPlane
  rw [← e]
  refine turnedBandCoordinate_mul_mem (hz.trans (level_lt_half (by norm_num)))
    (x := Real.exp (potential (FlatTorus.lift y 0)) * parameter * (radius (FlatTorus.lift y 0))⁻¹)
    (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (inv_pos.2 hpos)) ?_
  rw [e, sphereCoord_south,
    chart_neg_eq_inv (collapse_mem_source y) (collapse_mem_neg_source.2 hne),
    bandCoordinate, if_neg (by linarith [(level_lt_half (c := 3 / 4) (by norm_num))]), collapse,
    chart_sphPt, cylinder_apply, Int.cast_zero, zero_mul, add_zero, Complex.exp_add]
  push_cast
  field_simp [Complex.exp_ne_zero]

/-- On the seam the coordinate on the band times the conjugate of a direction in `u` avoids the
cut. -/
theorem pinned_turned_seam (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0) :
    turnedBandCoordinate ((glueing r r').seam (rayOfNeZero ℝ v hv)) *
      conj (coordinateDifferential ((sphereCurve r).coord (Sum.inl (northPoint 0 ∅ r))) north v) ∈
        Complex.slitPlane := by
  obtain ⟨θ, hθ⟩ := exists_planeRay_eq
    (Module.Ray.map northFrame.symm (rayOfNeZero ℝ v hv))
  have hray : rayOfNeZero ℝ v hv = Module.Ray.map northFrame (planeRay θ) := by
    rw [hθ]
    exact ((Module.Ray.map northFrame).apply_symm_apply _).symm
  have hray' := hray
  obtain ⟨a, ha, hva⟩ := exists_pos_of_map_ray northFrame _ v _ hv hray'.symm
  change turnedBandCoordinate (seam (rayOfNeZero ℝ v hv)) *
    conj (coordinateDifferential (sphereCoord r _) north v) ∈ Complex.slitPlane
  rw [hray, seam_rayMap_planeRay, polarTorus_eq, Function.comp_apply]
  refine turnedBandCoordinate_mul_mem (by simp [polarPlane])
    (x := Real.exp (potential 0) * (a / 2)) (by positivity) ?_
  rw [bandCoordinate_proj (by simp [polarPlane]), sphereCoord_north, hva, ← map_smul,
    differential_north]
  have h1 : planeCoordinate (a • polar 1 θ) = (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [planeCoordinate_apply, polar]
    ring
  have h2 : cylinder 0 (polarPlane (0, θ)) = (potential 0 : ℂ) + (θ : ℂ) * Complex.I := by
    simp [cylinder_apply, polarPlane]
    field_simp
  rw [h1, h2, Complex.exp_add, map_div₀, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg, Complex.conj_ofNat]
  push_cast
  field_simp [Complex.exp_ne_zero]

/-! ### No real parameter -/

/-- A function holomorphic for the turned structure, read in the coordinate. -/
theorem differentiableAt_comp_turned {f : FlatTorus 2 → ℂ} {ζ : ℂ}
    (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := turnedStructure.Curve) f
      (FlatTorus.proj ((cylinder 0).symm (turnPlane.symm ζ)))) :
    DifferentiableAt ℂ
      (fun η => f (FlatTorus.proj ((cylinder 0).symm (turnPlane.symm η)))) ζ := by
  let := turnedSpace
  have := isManifold_turned
  set z := (cylinder 0).symm (turnPlane.symm ζ)
  have hmem : ζ ∈ (turnedChart z).target := by
    have := (turnedChart z).map_source
      (mem_turnedChart_source.2 (proj_mem_torusChart_source (k := 0) z))
    rwa [show turnedChart z (FlatTorus.proj z) = ζ by
      change turnPlane (torusChart 0 z (FlatTorus.proj z)) = ζ
      rw [torusChart_proj, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]] at this
  have hs := ((contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_turned z)).contMDiffAt
    ((turnedChart z).open_target.mem_nhds hmem)).mdifferentiableAt (by simp)
  rw [funext (turnedChart_symm z)] at hs
  exact mdifferentiableAt_iff_differentiableAt.1 (h.comp ζ hs)

/-- A turned coordinate over `(a, b)` comes from a point with `t` in `(a, b)`. -/
theorem turned_symm_mem_Ioo {a b : ℝ} {η : ℂ} (h : η ∈ strip a b) :
    ((cylinder 0).symm (turnPlane.symm η)) 0 ∈ Ioo a b :=
  symm_mem_Ioo (k := 0) (show turnPlane.symm η ∈ strip a b by
    simpa [strip, turnPlane_symm_apply] using h)

/-- The turned coordinate of a point with `t` in `(a, b)` lies in the strip over `(a, b)`. -/
theorem turned_mem_strip {a b : ℝ} {z : EuclideanSpace ℝ (Fin 2)} (h : z 0 ∈ Ioo a b) :
    turnPlane (cylinder 0 z) ∈ strip a b := by
  simpa [strip, turnPlane_apply] using cylinder_mem_strip (k := 0) h

variable {δ ρ : ℝ}

/-- Where the collapse is holomorphic for the turned structure, `u` is the exponential of the
turned coordinate. -/
theorem chart_collapse_turned {a : ℝ} (ha₀ : 0 < a) (ha : a < 1)
    (hhol : ∀ y, collapse y ∉
        preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 a) ∪
          preimageAt r (Sum.inl (southPoint 0 ∅ r)) (closedBall 0 a) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := turnedStructure.Curve)
        (M' := (sphereCurve r).complexStructure.Curve) collapse y)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z 0 ∈ Ioo (level a) (1 - level a)) :
    PoleSphere.chart pos (collapse (FlatTorus.proj z)) =
      Complex.exp (turnPlane (cylinder 0 z)) := by
  have hl := level_lt_half ha
  have hl0 := level_pos ha₀
  set F := fun η => PoleSphere.chart pos
    (collapse (FlatTorus.proj ((cylinder 0).symm (turnPlane.symm η)))) with hF
  have hdiff : DifferentiableOn ℂ F (strip (level a) (1 - level a)) := by
    intro η hη
    obtain ⟨h₁, h₂⟩ := turned_symm_mem_Ioo hη
    set v := (cylinder 0).symm (turnPlane.symm η)
    have hf : FlatTorus.lift (FlatTorus.proj v) 0 = v 0 := by
      rw [lift_proj_apply, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
    have hout : collapse (FlatTorus.proj v) ∉
        preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 a) ∪
          preimageAt r (Sum.inl (southPoint 0 ∅ r)) (closedBall 0 a) := by
      rintro (h | h)
      · replace h := (mem_preimage_north r).1 h
        rw [mem_closedBall_zero_iff, norm_chart_collapse, hf] at h
        exact not_lt.2 h ((lt_radius_iff (by linarith) (by linarith)).2 h₁)
      · obtain ⟨hne, h⟩ := (mem_preimage_south r).1 h
        rw [mem_closedBall_zero_iff, norm_chart_neg_collapse hne, hf, inv_le_comm₀
          (radius_pos (by linarith) (by linarith)) ha₀] at h
        rw [← level_inv ha₀, ← radius_lt_iff (t := v 0) (by linarith)
          (by linarith [level_inv ha₀])] at h₂
        exact not_lt.2 h h₂
    have := PoleSphere.isManifold
    have hc : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (PoleSphere.chart pos) (collapse (FlatTorus.proj v)) :=
      ((contMDiffOn_of_mem_maximalAtlas (PoleSphere.mem_maximalAtlas pos)).contMDiffAt
        ((PoleSphere.chart pos).open_source.mem_nhds (collapse_mem_source _))).mdifferentiableAt
          (by simp)
    exact (differentiableAt_comp_turned
      (MDifferentiableAt.comp (M := turnedStructure.Curve) _ hc (hhol _ hout))
      ).differentiableWithinAt
  have hlow := level_pos (show (0 : ℝ) < 3 / 8 by norm_num)
  have hhigh := level_lt_one (8 / 3)
  have hhalf : level (3 / 8) < 1 / 2 ∧ 1 / 2 < level (8 / 3) := by
    refine ⟨level_lt_half (by norm_num), ?_⟩
    have := level_lt_half (show (3 / 8 : ℝ) < 1 by norm_num)
    rw [show (8 / 3 : ℝ) = (3 / 8)⁻¹ by norm_num, level_inv (by norm_num)]
    linarith
  have h0 : (0 : ℂ) ∈ strip (level a) (1 - level a) := by
    simpa only [cylinder_mid] using cylinder_mem_strip (k := 0) (z := !₂[1 / 2, 0])
      (show (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0 ∈ Ioo (level a) (1 - level a) from
        ⟨by simpa using hl, by simp; linarith⟩)
  have hnear : F =ᶠ[𝓝 0] Complex.exp := by
    have h0' : (0 : ℂ) ∈ strip (level (3 / 8)) (level (8 / 3)) := by
      simpa only [cylinder_mid] using cylinder_mem_strip (k := 0) (z := !₂[1 / 2, 0])
        (show (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0 ∈
          Ioo (level (3 / 8)) (level (8 / 3)) by simpa using hhalf)
    filter_upwards [(isOpen_strip _ _).mem_nhds h0'] with η hη
    obtain ⟨h₁, h₂⟩ := turned_symm_mem_Ioo hη
    set v := (cylinder 0).symm (turnPlane.symm η)
    have hv0 : 0 < v 0 := by linarith
    have hv1 : v 0 < 1 := by linarith
    have hr₁ := ((lt_radius_iff hv0.le hv1).2 h₁).le
    have hr₂ := ((radius_lt_iff hv0.le hv1).2 h₂).le
    have hsph : collapse (FlatTorus.proj v) = sphPt v := by
      rw [collapse_proj, Int.fract_eq_self.2 ⟨hv0.le, hv1⟩]
      congr 1
    have he : η = turnPlane (cylinder 0 v) := by
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    change PoleSphere.chart pos (collapse (FlatTorus.proj v)) = Complex.exp η
    rw [hsph, ← exp_cylinder_eq (k := 0) hv0 hv1 hr₁ hr₂]
    conv_rhs => rw [he, turnPlane_cylinder, twist_eq_zero hv0 hv1 hr₁ hr₂]
    simp [cylinder_apply]
  have heq := (hdiff.analyticOnNhd (isOpen_strip _ _)).eqOn_of_preconnected_of_eventuallyEq
    (Complex.differentiable_exp.differentiableOn.analyticOnNhd (isOpen_strip _ _))
    (isPreconnected_strip _ _) h0 hnear (turned_mem_strip hz)
  simpa only [hF, Homeomorph.symm_apply_apply] using heq

/-- **No real parameter**: a coordinate on the band of the turned torus which is `u` on the collar
at the north pole is no real number over `1 / u` on the collar at the south pole. -/
theorem not_plumbed_turned (hρ : 0 < ρ) (hρδ : ρ < δ) (hδ' : δ < 1) {t : ℝ} {w : FlatTorus 2 → ℂ}
    (hhol : ∀ y, collapse y ∉
        preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 ρ) ∪
          preimageAt r (Sum.inl (southPoint 0 ∅ r)) (closedBall 0 ρ) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := turnedStructure.Curve)
        (M' := (sphereCurve r).complexStructure.Curve) collapse y)
    (hw : turnedStructure.IsHolomorphicOn w (collapse ⁻¹'
      (preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 δ) ∪
        preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 δ))))
    (hp : ∀ y, collapse y ∈
        preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 δ \ closedBall 0 ρ) →
      w y = (sphereCurve r).coord (Sum.inl (northPoint 0 ∅ r)) (collapse y))
    (hq : ∀ y, collapse y ∈
        preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 δ \ closedBall 0 ρ) →
      w y = t / (sphereCurve r).coord (Sum.inl (southPoint 0 ∅ r)) (collapse y)) : False := by
  have hδ := hρ.trans hρδ
  have hl := level_lt_half hδ'
  have hl1 := level_pos hρ
  have hmono : level ρ < level δ := mul_lt_mul_of_pos_left
    (Real.arctan_lt_arctan_iff.2 hρδ) (div_pos two_pos Real.pi_pos)
  have hu : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 ∈ Ioo (level ρ) (1 - level ρ) →
      PoleSphere.chart pos (collapse (FlatTorus.proj v)) =
        Complex.exp (turnPlane (cylinder 0 v)) :=
    fun v hv => chart_collapse_turned r hρ (by linarith) hhol hv
  set t₁ := (level ρ + level δ) / 2 with ht₁
  -- the coordinate on the band is the exponential of the turned coordinate
  have hband : ∀ v : EuclideanSpace ℝ (Fin 2), |v 0| < level δ →
      w (FlatTorus.proj v) = Complex.exp (turnPlane (cylinder 0 v)) := by
    intro v hv
    have hdiff : DifferentiableOn ℂ
        (fun η => w (FlatTorus.proj ((cylinder 0).symm (turnPlane.symm η))))
        (strip (-level δ) (level δ)) := fun η hη =>
      (differentiableAt_comp_turned (hw _ ((band_iff r hδ hδ' _).2
        ⟨_, abs_lt.2 (turned_symm_mem_Ioo hη), rfl⟩))).differentiableWithinAt
    have h0 : turnPlane (cylinder 0 !₂[t₁, 0]) ∈ strip (-level δ) (level δ) :=
      turned_mem_strip (by constructor <;> simp [ht₁] <;> linarith)
    have hnear : (fun η => w (FlatTorus.proj ((cylinder 0).symm (turnPlane.symm η))))
        =ᶠ[𝓝 (turnPlane (cylinder 0 !₂[t₁, 0]))] Complex.exp := by
      filter_upwards [(isOpen_strip (level ρ) (level δ)).mem_nhds
        (turned_mem_strip (z := !₂[t₁, 0]) (by constructor <;> simp [ht₁] <;> linarith))]
        with η hη
      have hv' := turned_symm_mem_Ioo hη
      rw [hp _ (collapse_mem_collar r hρ hρδ hδ' hv')]
      change sphereCoord r _ _ = _
      rw [sphereCoord_north, hu _ ⟨hv'.1, by linarith [hv'.2]⟩, Homeomorph.apply_symm_apply,
        Homeomorph.apply_symm_apply]
    have heq := (hdiff.analyticOnNhd (isOpen_strip _ _)).eqOn_of_preconnected_of_eventuallyEq
      (Complex.differentiable_exp.differentiableOn.analyticOnNhd (isOpen_strip _ _))
      (isPreconnected_strip _ _) h0 hnear (turned_mem_strip (abs_lt.1 hv))
    simpa only [Homeomorph.symm_apply_apply] using heq
  -- one point of the collar at the south pole, seen from both sides
  set z : EuclideanSpace ℝ (Fin 2) := !₂[1 - t₁, 0]
  set z' : EuclideanSpace ℝ (Fin 2) := !₂[-t₁, 0]
  have hz0 : z 0 = 1 - t₁ := rfl
  have hf : FlatTorus.lift (FlatTorus.proj z) 0 = z 0 := by
    rw [lift_proj_apply, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
  have hne : FlatTorus.lift (FlatTorus.proj z) 0 ≠ 0 := by linarith
  have hpos : 0 < radius (z 0) := radius_pos (by linarith) (by linarith)
  have hmem : collapse (FlatTorus.proj z) ∈
      preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 δ \ closedBall 0 ρ) := by
    refine (mem_preimage_south r).2 ⟨hne, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_chart_neg_collapse hne, hf, inv_lt_comm₀ hpos hδ,
        lt_radius_iff (by linarith) (by linarith), level_inv hδ]
      linarith
    · rw [mem_closedBall_zero_iff, norm_chart_neg_collapse hne, hf, not_le,
        lt_inv_comm₀ hρ hpos, radius_lt_iff (by linarith) (by linarith), level_inv hρ]
      linarith
  have e1 : w (FlatTorus.proj z) = Complex.exp (turnPlane (cylinder 0 z)) * (t : ℂ) := by
    rw [hq _ hmem]
    change (t : ℂ) / sphereCoord r _ (collapse (FlatTorus.proj z)) = _
    rw [sphereCoord_south, chart_neg_eq_inv (collapse_mem_source _)
      (collapse_mem_neg_source.2 hne), hu z ⟨by linarith, by linarith⟩, div_inv_eq_mul, mul_comm]
  have hp' : FlatTorus.proj z' = FlatTorus.proj z := by
    rw [FlatTorus.proj_eq_proj_iff]
    intro i
    fin_cases i
    exacts [⟨1, by simp [z, z']⟩, ⟨0, by simp [z, z']⟩]
  have e2 : w (FlatTorus.proj z) = Complex.exp (turnPlane (cylinder 0 z)) *
      ((parameter : ℂ) * -Complex.I) := by
    rw [← hp', hband z' (abs_lt.2 ⟨by simp [z']; linarith, by simp [z']; linarith⟩)]
    have hz' : turnPlane (cylinder 0 z) =
        turnPlane (cylinder 0 z') + ((period : ℂ) + (π / 2 : ℝ) * Complex.I) := by
      simp only [turnPlane_cylinder, z, z']
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show 1 - t₁ = -t₁ + 1 by ring, potential_add_one, twist_add_one]
      push_cast
      ring
    rw [hz', Complex.exp_add, Complex.exp_add,
      show Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp, parameter, Real.exp_neg]
    push_cast
    field_simp [Complex.exp_ne_zero]
    simp
  have him := congrArg Complex.im (mul_left_cancel₀ (Complex.exp_ne_zero _) (e1.symm.trans e2))
  simp at him
  exact (Real.exp_pos _).ne' him

end FarTopology.PlumbedTorus

end
