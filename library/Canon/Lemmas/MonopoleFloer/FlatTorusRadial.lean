/-
A rigid irreducible trajectory on the flat three-torus.
-/
import Canon.Lemmas.MonopoleFloer.FlatTorusFlowSolutions

/-!
# A rigid irreducible trajectory

The perturbation `radialPerturbation` adds `‖Φ‖² Φ` to the spinor part of the diagonal model.  It
has a trajectory along which only the radius moves, from the reducible point `1` to the irreducible
point `(0, 1, 1)`, with decaying solutions of dimension one: the translations in time.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace MonopoleFloer

/-- The model with `‖Φ‖² Φ`, the square of the `L²` norm times the spinor, added. -/
def radialPerturbation : Field (FlatTorus 3) → Field (FlatTorus 3) := fun x =>
  ((modelPerturbation x).1,
    fun y => (modelPerturbation x).2 y + (∫ z, ‖x.2 z‖ ^ 2 ∂haar 3) • x.2 y)

/-- The spinor of the vector field of the radial perturbation. -/
theorem spinorGradient_radial {c : BlownUp (FlatTorus 3)}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) :
    spinorGradient isLocalFrameOn_torus (torusFrame 0) radialPerturbation c = fun y =>
      modelSpinor c.spinor y + (c.radius ^ 2 * ∫ z, ‖c.spinor z‖ ^ 2 ∂haar 3) • c.spinor y := by
  funext y
  set D := diracOperator isLocalFrameOn_torus (torusFrame 0) c.form c.spinor y
  set N := ∫ z, ‖c.spinor z‖ ^ 2 ∂haar 3
  have h : ∀ r : ℝ, (radialPerturbation (c.form, r • c.spinor)).2 y =
      r • (modelSpinor c.spinor y - D) + (r * r * r) • (N • c.spinor y) := fun r => by
    show modelSpinor (r • c.spinor) y -
      diracOperator isLocalFrameOn_torus (torusFrame 0) c.form (r • c.spinor) y +
      (∫ z, ‖(r • c.spinor) z‖ ^ 2 ∂haar 3) • (r • c.spinor) y = _
    rw [modelSpinor_smul, diracOperator_torus_smul c.form hφ, Pi.smul_apply, smul_sub]
    simp only [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul,
      smul_smul, N]
    rw [show r ^ 2 * (∫ z, ‖c.spinor z‖ ^ 2 ∂haar 3) * r =
      r * r * r * ∫ z, ‖c.spinor z‖ ^ 2 ∂haar 3 by ring]
  have hb : blownPerturbation radialPerturbation c y =
      modelSpinor c.spinor y - D + (c.radius ^ 2 * N) • c.spinor y := by
    unfold blownPerturbation
    split_ifs with h0
    · rw [BlownUp.blowDown, h]
      simp only [smul_add, smul_smul, inv_mul_cancel₀ h0, one_smul]
      congr 2
      field_simp [N]
    · simp only [h]
      rw [((hasDerivAt_id' (0 : ℝ)).smul_const _ |>.fun_add
        ((((hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_id' 0)).fun_mul
          (hasDerivAt_id' 0)).smul_const _)).deriv]
      simp [not_ne_iff.1 h0]
  rw [spinorGradient, hb]
  simp only [D]
  abel

/-- The vector field of the radial perturbation on the blow-up. -/
theorem blownGradient_radial {c : BlownUp (FlatTorus 3)}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) :
    blownGradient isLocalFrameOn_torus (torusFrame 0) radialPerturbation c =
      (c.form,
        ((∫ y, ⟪c.spinor y, modelSpinor c.spinor y⟫ ∂haar 3) +
          c.radius ^ 2 * (∫ z, ‖c.spinor z‖ ^ 2 ∂haar 3) ^ 2) * c.radius,
        fun y => modelSpinor c.spinor y +
          (c.radius ^ 2 * ∫ z, ‖c.spinor z‖ ^ 2 ∂haar 3) • c.spinor y -
          ((∫ z, ⟪c.spinor z, modelSpinor c.spinor z⟫ ∂haar 3) +
            c.radius ^ 2 * (∫ z, ‖c.spinor z‖ ^ 2 ∂haar 3) ^ 2) • c.spinor y) := by
  have hr : rate isLocalFrameOn_torus (torusFrame 0) radialPerturbation c =
      (∫ y, ⟪c.spinor y, modelSpinor c.spinor y⟫ ∂haar 3) +
        c.radius ^ 2 * (∫ z, ‖c.spinor z‖ ^ 2 ∂haar 3) ^ 2 := by
    rw [rate, spinorGradient_radial hφ, frameVolume_torusFrame_eq_haar]
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    set K := c.radius ^ 2 * ∫ z, ‖c.spinor z‖ ^ 2 ∂haar 3 with hK
    have i2 : Integrable (fun y => K * ‖c.spinor y‖ ^ 2) (haar 3) :=
      integrable_of_continuous_torus ((hφ.continuous.norm.pow 2).const_mul K)
    rw [integral_add (integrable_of_continuous_torus
        (hφ.continuous.inner (continuous_modelSpinor hφ.continuous))) i2,
      integral_const_mul, hK]
    ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext y k
    simp only [blownGradient, gradient, radialPerturbation, modelPerturbation, BlownUp.blowDown]
    ring
  · simp only [blownGradient, hr]
  · funext y
    simp only [blownGradient, hr, spinorGradient_radial hφ]

/-- The radius along the path: `1 / √(1 + exp (-2 t))`. -/
def radialRadius (t : ℝ) : ℝ := flowUnstable (t / 2)

/-- The path from the reducible point `1` to `(0, 1, 1)`. -/
def radialPath (t : ℝ) : BlownUp (FlatTorus 3) := ⟨0, radialRadius t, fun _ => 1⟩

/-- The radius is positive. -/
theorem radialRadius_pos (t : ℝ) : 0 < radialRadius t := flowUnstable_pos _

/-- The radius is smooth. -/
theorem contDiff_radialRadius : ContDiff ℝ ∞ radialRadius :=
  contDiff_flowUnstable.comp (contDiff_id.div_const 2)

/-- The radius moves by `r' = (1 - r²) r`. -/
theorem hasDerivAt_radialRadius (t : ℝ) :
    HasDerivAt radialRadius ((1 - radialRadius t ^ 2) * radialRadius t) t := by
  refine ((hasDerivAt_flowUnstable (t / 2)).comp t ((hasDerivAt_id t).div_const 2)).congr_deriv ?_
  unfold radialRadius
  linear_combination flowUnstable (t / 2) * flowUnstable_sq_add (t / 2)

/-- The radius is less than one. -/
theorem radialRadius_sq_lt_one (t : ℝ) : radialRadius t ^ 2 < 1 := by
  unfold radialRadius
  nlinarith [flowUnstable_sq_add (t / 2), pow_pos (flowStable_pos (t / 2)) 2]

/-- The velocity of the radius. -/
def radialSpeed (t : ℝ) : ℝ := (1 - radialRadius t ^ 2) * radialRadius t

/-- The velocity is positive. -/
theorem radialSpeed_pos (t : ℝ) : 0 < radialSpeed t :=
  mul_pos (sub_pos.2 (radialRadius_sq_lt_one t)) (radialRadius_pos t)

/-- The velocity solves the linearised radial equation. -/
theorem hasDerivAt_radialSpeed (t : ℝ) :
    HasDerivAt radialSpeed (-(3 * radialRadius t ^ 2 - 1) * radialSpeed t) t := by
  refine ((((hasDerivAt_radialRadius t).fun_pow 2).const_sub 1).fun_mul
    (hasDerivAt_radialRadius t)).congr_deriv ?_
  simp only [radialSpeed]
  ring

/-- At time zero the square of the radius is one half. -/
theorem radialRadius_zero_sq : radialRadius 0 ^ 2 = 1 / 2 := by
  have h := flowUnstable_sq_add (0 / 2)
  have e : flowStable (0 / 2) = flowUnstable (0 / 2) := by simp [flowStable, flowUnstable]
  rw [e] at h
  unfold radialRadius
  linarith

/-- The value at `p` of the spinor paired with `1`, times `r² - 1 / 2`: it vanishes on the sphere
`r² = 1 / 2`. -/
def halfLevelSection (p : FlatTorus 3) (c : BlownUp (FlatTorus 3)) : ℂ :=
  ((c.radius ^ 2 - 1 / 2 : ℝ) : ℂ) *
    spinorInner (direction isLocalFrameOn_torus (torusFrame 0) p) (c.spinor p) 1

/-- The radius tends to `0` at `-∞` and to `1` at `+∞`. -/
theorem tendsto_radialRadius :
    Tendsto radialRadius atBot (𝓝 0) ∧ Tendsto radialRadius atTop (𝓝 1) :=
  ⟨tendsto_flow_atBot.1.comp (tendsto_id.atBot_div_const two_pos),
    tendsto_flow_atTop.1.comp (tendsto_id.atTop_div_const two_pos)⟩

/-- The path tends to the reducible point `1` at `-∞` and to `(0, 1, 1)` at `+∞`. -/
theorem tendsToPoint_radialPath :
    TendsToPoint (torusFrame (d := 3)) atBot radialPath (constantPoint 1) ∧
      TendsToPoint (torusFrame (d := 3)) atTop radialPath irreduciblePoint :=
  ⟨⟨tendsSmoothly_const_family (d := fun _ => 0) (Eventually.of_forall fun _ => rfl)
      tendsto_const_nhds, tendsto_radialRadius.1,
    tendsSmoothly_const_family (d := fun _ => 1) (Eventually.of_forall fun _ => rfl)
      tendsto_const_nhds⟩,
   ⟨tendsSmoothly_const_family (d := fun _ => 0) (Eventually.of_forall fun _ => rfl)
      tendsto_const_nhds, tendsto_radialRadius.2,
    tendsSmoothly_const_family (d := fun _ => 1) (Eventually.of_forall fun _ => rfl)
      tendsto_const_nhds⟩⟩

/-- Points with constant spinor `1` are configurations. -/
theorem isConfiguration_one_radius {r : ℝ} (hr : 0 ≤ r) :
    IsConfiguration (torusFrame (d := 3)) (⟨0, r, fun _ => 1⟩ : BlownUp (FlatTorus 3)) :=
  ⟨⟨contMDiff_const, contMDiff_const⟩, hr, by simp [frameVolume_torusFrame_eq_haar]⟩

/-- The vector field at the points with constant spinor `1` is `(0, (r² - 1) r, 0)`. -/
theorem blownGradient_radial_one (r : ℝ) :
    blownGradient isLocalFrameOn_torus (torusFrame 0) radialPerturbation
      (⟨0, r, fun _ => 1⟩ : BlownUp (FlatTorus 3)) = (0, (r ^ 2 - 1) * r, 0) := by
  rw [blownGradient_radial (c := ⟨0, r, fun _ => 1⟩) contMDiff_const]
  have h : ⟪(1 : ℍ[ℝ]), unitI * unitI⟫ = (-1 : ℝ) := by
    simp [Quaternion.inner_def, unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  refine Prod.ext rfl (Prod.ext ?_ (funext fun y => ?_))
  · simp [modelSpinor_const, h]
    exact Or.inl (by ring)
  · simp [modelSpinor_const, unitI_mul_unitI]
    module

/-- Both limits of the path are critical. -/
theorem isCriticalPoint_radial :
    IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) radialPerturbation (constantPoint 1) ∧
      IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) radialPerturbation irreduciblePoint := by
  refine ⟨⟨isConfiguration_constantPoint norm_one, ?_⟩,
    ⟨isConfiguration_irreduciblePoint, ?_⟩⟩
  · exact (blownGradient_radial_one 0).trans (by simp)
  · exact (blownGradient_radial_one 1).trans (by simp)

/-- The path is a trajectory. -/
theorem isTrajectory_radialPath :
    ∃ a b, IsTrajectory isLocalFrameOn_torus (torusFrame 0) radialPerturbation a b radialPath := by
  refine ⟨Quot.mk _ ⟨constantPoint 1, isCriticalPoint_radial.1⟩,
    Quot.mk _ ⟨irreduciblePoint, isCriticalPoint_radial.2⟩,
    ⟨⟨contMDiff_const, contMDiff_const⟩, contDiff_radialRadius⟩,
    fun t => isConfiguration_one_radius (radialRadius_pos t).le, fun t => ?_,
    ⟨_, ⟨_, rfl⟩, tendsToPoint_radialPath.1⟩, ⟨_, ⟨_, rfl⟩, tendsToPoint_radialPath.2⟩⟩
  rw [radialPath, blownGradient_radial_one]
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · show deriv (fun _ : ℝ => (0 : ℝ)) t = -0
    rw [deriv_const, neg_zero]
  · show deriv radialRadius t = -((radialRadius t ^ 2 - 1) * radialRadius t)
    rw [(hasDerivAt_radialRadius t).deriv]
    ring
  · show deriv (fun _ : ℝ => (1 : ℍ[ℝ])) t = -0
    rw [deriv_const, neg_zero]

/-- The derivative of the vector field along the path, on tangent variations. -/
theorem hessian_radialPath {t : ℝ} {v : Tangent (FlatTorus 3)}
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v.2.2) (h0 : ∫ y, ⟪(1 : ℍ[ℝ]), v.2.2 y⟫ ∂haar 3 = 0) :
    hessian isLocalFrameOn_torus (torusFrame 0) radialPerturbation (radialPath t) v =
      (v.1, (3 * radialRadius t ^ 2 - 1) * v.2.1,
        fun y => modelSpinor v.2.2 y + v.2.2 y) := by
  set r := radialRadius t
  have hn := hη.continuous
  have hTn := continuous_modelSpinor hn
  set C : ℝ := ∫ y, ⟪v.2.2 y, modelSpinor v.2.2 y⟫ ∂haar 3
  set N : ℝ := ∫ y, ‖v.2.2 y‖ ^ 2 ∂haar 3
  have hre : ∫ y, ⟪v.2.2 y, unitI * 1 * unitI⟫ ∂haar 3 = 0 := by
    simp only [mul_one, unitI_mul_unitI, inner_neg_right]
    rw [integral_neg, neg_eq_zero, ← h0]
    exact integral_congr_ae (Eventually.of_forall fun y => real_inner_comm _ _)
  have hT1 : ∫ y, ⟪(1 : ℍ[ℝ]), modelSpinor v.2.2 y⟫ ∂haar 3 = 0 := by
    rw [integral_inner (integrable_of_continuous_torus hTn)]
    have hm : ∫ y, modelSpinor v.2.2 y ∂haar 3 = unitI * (∫ y, v.2.2 y ∂haar 3) * unitI := by
      unfold modelSpinor
      rw [integral_add (integrable_of_continuous_torus (by fun_prop)) (integrable_const _),
        integral_smul, integral_sub (integrable_of_continuous_torus hn) (integrable_const _)]
      simp
    rw [integral_inner (integrable_of_continuous_torus hn)] at h0
    rw [hm]
    simp only [Quaternion.inner_def] at h0 ⊢
    simp [unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h0 ⊢
    linarith
  have hA : ∀ s : ℝ, ∫ y, ⟪(1 : ℍ[ℝ]) + s • v.2.2 y,
      modelSpinor ((fun _ => (1 : ℍ[ℝ])) + s • v.2.2) y⟫ ∂haar 3 = -1 + (s * s) * C := by
    intro s
    have e : ∀ y, ⟪(1 : ℍ[ℝ]) + s • v.2.2 y,
        modelSpinor ((fun _ => (1 : ℍ[ℝ])) + s • v.2.2) y⟫ =
        -1 + s * ⟪(1 : ℍ[ℝ]), modelSpinor v.2.2 y⟫ +
          s * ⟪v.2.2 y, unitI * 1 * unitI⟫ + s * s * ⟪v.2.2 y, modelSpinor v.2.2 y⟫ := by
      intro y
      rw [modelSpinor_add (η := s • v.2.2) continuous_const (hn.const_smul s), modelSpinor_smul,
        modelSpinor_const]
      simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, mul_one, unitI_mul_unitI, inner_neg_right,
        real_inner_self_eq_norm_sq, norm_one]
      ring
    simp only [e]
    have i1 : Integrable (fun y => ⟪(1 : ℍ[ℝ]), modelSpinor v.2.2 y⟫) (haar 3) :=
      integrable_of_continuous_torus (continuous_const.inner hTn)
    have i2 : Integrable (fun y => ⟪v.2.2 y, unitI * 1 * unitI⟫) (haar 3) :=
      integrable_of_continuous_torus (hn.inner continuous_const)
    have i3 : Integrable (fun y => ⟪v.2.2 y, modelSpinor v.2.2 y⟫) (haar 3) :=
      integrable_of_continuous_torus (hn.inner hTn)
    rw [integral_add (((integrable_const _).fun_add (i1.const_mul s)).fun_add (i2.const_mul s))
        (i3.const_mul _),
      integral_add ((integrable_const _).fun_add (i1.const_mul s)) (i2.const_mul s),
      integral_add (integrable_const _) (i1.const_mul s), integral_const_mul, integral_const_mul,
      integral_const_mul, hT1, hre]
    simp [C]
  have hN : ∀ s : ℝ, ∫ y, ‖(1 : ℍ[ℝ]) + s • v.2.2 y‖ ^ 2 ∂haar 3 = 1 + (s * s) * N := by
    intro s
    have e : ∀ y, ‖(1 : ℍ[ℝ]) + s • v.2.2 y‖ ^ 2 =
        1 + 2 * s * ⟪(1 : ℍ[ℝ]), v.2.2 y⟫ + s * s * ‖v.2.2 y‖ ^ 2 := fun y => by
      rw [norm_add_sq_real, norm_one, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]
      ring
    simp only [e]
    have i1 : Integrable (fun y => ⟪(1 : ℍ[ℝ]), v.2.2 y⟫) (haar 3) :=
      integrable_of_continuous_torus (continuous_const.inner hn)
    have i2 : Integrable (fun y => ‖v.2.2 y‖ ^ 2) (haar 3) :=
      integrable_of_continuous_torus (hn.norm.pow 2)
    rw [integral_add ((integrable_const _).fun_add (i1.const_mul _)) (i2.const_mul _),
      integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, integral_const_mul,
      h0]
    simp [N]
  have hg : ∀ s : ℝ,
      blownGradient isLocalFrameOn_torus (torusFrame 0) radialPerturbation
        ((radialPath t).move s v) =
      (s • v.1, (-1 + (s * s) * C + (r + s * v.2.1) ^ 2 * (1 + (s * s) * N) ^ 2) *
          (r + s * v.2.1),
        fun y => (-1 : ℍ[ℝ]) + s • modelSpinor v.2.2 y +
          ((r + s * v.2.1) ^ 2 * (1 + (s * s) * N)) • ((1 : ℍ[ℝ]) + s • v.2.2 y) -
          (-1 + (s * s) * C + (r + s * v.2.1) ^ 2 * (1 + (s * s) * N) ^ 2) •
            ((1 : ℍ[ℝ]) + s • v.2.2 y)) := fun s => by
    rw [blownGradient_radial (c := (radialPath t).move s v)
      (contMDiff_const.add ((s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hη)),
      ← hA s, ← hN s]
    refine Prod.ext (zero_add _) (Prod.ext rfl (funext fun y => ?_))
    simp only [BlownUp.move, radialPath, Pi.add_apply, Pi.smul_apply,
      modelSpinor_add (φ := fun _ => (1 : ℍ[ℝ])) (η := s • v.2.2) continuous_const
        (hn.const_smul s), BlownUp.form_mk, BlownUp.radius_mk, BlownUp.spinor_mk, modelSpinor_smul,
          modelSpinor_const, mul_one, unitI_mul_unitI]
    rfl
  have hρ : HasDerivAt (fun s : ℝ => r + s * v.2.1) v.2.1 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const v.2.1).const_add r).congr_deriv (by simp)
  have hs2 : ∀ K : ℝ, HasDerivAt (fun s : ℝ => (s * s) * K) 0 0 := fun K =>
    (((hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_id' 0)).mul_const K).congr_deriv (by simp)
  have hm := (hρ.fun_pow 2).fun_mul ((hs2 N).const_add 1)
  have hΛ := ((hs2 C).const_add (-1)).fun_add ((hρ.fun_pow 2).fun_mul
    (((hs2 N).const_add 1).fun_pow 2))
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext y k
    simp only [hessian, hg]
    exact ((hasDerivAt_id' (0 : ℝ)).mul_const (v.1 y k)).deriv.trans (one_mul _)
  · simp only [hessian, hg]
    refine (hΛ.fun_mul hρ).deriv.trans ?_
    simp
    ring
  · funext y
    simp only [hessian, hg]
    refine (((((hasDerivAt_id' (0 : ℝ)).smul_const (modelSpinor v.2.2 y)).const_add
      (-1 : ℍ[ℝ])).fun_add (hm.fun_smul
        (((hasDerivAt_id' (0 : ℝ)).smul_const (v.2.2 y)).const_add (1 : ℍ[ℝ])))).fun_sub
      (hΛ.fun_smul
        (((hasDerivAt_id' (0 : ℝ)).smul_const (v.2.2 y)).const_add (1 : ℍ[ℝ])))).deriv.trans ?_
    simp
    module

/-- The motion along the path is a decaying solution of the linearised equation. -/
theorem isDecaying_radialSpeed :
    IsDecaying isLocalFrameOn_torus (torusFrame 0) radialPath (fun t => (0, radialSpeed t, 0)) ∧
      linearisedFlow isLocalFrameOn_torus (torusFrame 0) radialPerturbation radialPath
        (fun t => (0, radialSpeed t, 0)) = 0 := by
  have hsol : IsTangentAlong (torusFrame (d := 3)) radialPath fun t => (0, radialSpeed t, 0) :=
    ⟨⟨⟨contMDiff_const, contMDiff_const⟩,
      ((contDiff_const.sub (contDiff_radialRadius.pow 2)).mul contDiff_radialRadius)⟩,
      fun t => ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩⟩
  have hg0 : ∀ c : BlownUp (FlatTorus 3),
      gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) c
        (fun _ => 0) = 0 := fun c => by
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y => ?_))
    · simp [gaugeDirection, frameDeriv_fun_const]
    · simp [gaugeDirection]
  have hlim : Tendsto radialSpeed atBot (𝓝 0) ∧ Tendsto radialSpeed atTop (𝓝 0) := by
    obtain ⟨h0, h1⟩ := tendsto_radialRadius
    exact ⟨by unfold radialSpeed; simpa using ((h0.pow 2).const_sub 1).mul h0,
      by unfold radialSpeed; simpa using ((h1.pow 2).const_sub 1).mul h1⟩
  have htend : ∀ l : Filter ℝ, Tendsto radialSpeed l (𝓝 0) →
      TendsToTangent (torusFrame (d := 3)) l (fun t => (0, radialSpeed t, 0)) 0 := fun l hl =>
    ⟨tendsSmoothly_const_family (d := fun _ => 0) (Eventually.of_forall fun _ => rfl)
        tendsto_const_nhds, hl,
      tendsSmoothly_const_family (d := fun _ => 0) (Eventually.of_forall fun _ => rfl)
        tendsto_const_nhds⟩
  refine ⟨⟨hsol,
    ⟨_, 0, tendsToPoint_radialPath.1, ⟨fun _ => 0, contMDiff_const, (hg0 _).symm⟩,
      htend _ hlim.1⟩,
    ⟨_, 0, tendsToPoint_radialPath.2, ⟨fun _ => 0, contMDiff_const, (hg0 _).symm⟩,
      htend _ hlim.2⟩⟩, funext fun t => ?_⟩
  rw [linearisedFlow, hessian_radialPath (v := (0, radialSpeed t, 0)) contMDiff_const (by simp)]
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · simp [tangentTimeDeriv]
  · simp [tangentTimeDeriv, (hasDerivAt_radialSpeed t).deriv]
    ring
  · simp [tangentTimeDeriv, modelSpinor]

/-- The decaying solutions along the path are the multiples of the translation, modulo gauge. -/
theorem hasDimensionWithin_radialPath :
    HasDimensionWithin isLocalFrameOn_torus (torusFrame 0) radialPerturbation univ radialPath
      1 := by
  refine ⟨fun _ t => (0, radialSpeed t, 0), fun _ => ⟨mem_univ _, isDecaying_radialSpeed⟩,
    fun w _ hw h => ?_⟩
  obtain ⟨⟨⟨hsm, hwr⟩, hwt⟩, ⟨c, w₀, hc, ⟨f₀, hf₀, hw₀⟩, hb⟩,
    ⟨c', w₁, hc', ⟨f₁, hf₁, hw₁⟩, htp⟩⟩ := hw
  have hperp : ∀ t, ∫ y, ⟪(1 : ℍ[ℝ]), (w t).2.2 y⟫ ∂haar 3 = 0 := fun t => by
    have := (hwt t).2
    rwa [frameVolume_torusFrame_eq_haar] at this
  have hη : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w t).2.2 := fun t => (hwt t).1.2
  have heq : ∀ t, tangentTimeDeriv w t + ((w t).1, (3 * radialRadius t ^ 2 - 1) * (w t).2.1,
      fun y => modelSpinor (w t).2.2 y + (w t).2.2 y) = 0 := fun t => by
    rw [← hessian_radialPath (hη t) (hperp t)]
    exact congrFun h t
  -- forget the radius: a decaying solution along the constant path at `1`
  have hspin : ∀ {l : Filter ℝ} [l.NeBot] {d : BlownUp (FlatTorus 3)},
      TendsToPoint (torusFrame (d := 3)) l radialPath d → d.spinor = fun _ => 1 :=
    fun {l} _ {d} hd => funext fun y =>
      tendsto_nhds_unique (hd.2.2.tendsto y) (tendsto_const_nhds (x := (1 : ℍ[ℝ])))
  have hend : ∀ {l : Filter ℝ} [l.NeBot] {d : BlownUp (FlatTorus 3)}
      {g : FlatTorus 3 → ℝ} {u : Tangent (FlatTorus 3)},
      TendsToPoint (torusFrame (d := 3)) l radialPath d → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
      u = gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) d g →
      TendsToTangent (torusFrame (d := 3)) l w u →
      ∃ c w₂, TendsToPoint (torusFrame (d := 3)) l (fun _ => constantPoint 1) c ∧
        IsOrbitTangent isLocalFrameOn_torus (torusFrame 0) c w₂ ∧
        TendsToTangent (torusFrame (d := 3)) l (fun t => ((w t).1, 0, (w t).2.2)) w₂ := by
    intro l _ d g u hd hg hu hT
    refine ⟨constantPoint 1, u,
      ⟨tendsSmoothly_const_family (d := fun _ => 0) (Eventually.of_forall fun _ => rfl)
          tendsto_const_nhds, tendsto_const_nhds,
        tendsSmoothly_const_family (d := fun _ => 1) (Eventually.of_forall fun _ => rfl)
          tendsto_const_nhds⟩, ⟨g, hg, ?_⟩, hT.1, ?_, hT.2.2⟩
    · rw [hu]
      simp [gaugeDirection, constantPoint, hspin hd]
    · rw [hu]
      exact tendsto_const_nhds
  obtain ⟨f, hf, hwf⟩ := rest_kernel (w := fun t => ((w t).1, 0, (w t).2.2))
    ⟨⟨⟨hsm, contDiff_const⟩, fun t => hwt t⟩, hend hc hf₀ hw₀ hb, hend hc' hf₁ hw₁ htp⟩
    (funext fun t => by
      rw [linearisedFlow, show (1 : ℍ[ℝ]) = eigenSum 1 0 by simp [eigenSum]]
      rw [hessian_model (c := constantPoint (eigenSum 1 0))
        (v := ((w t).1, 0, (w t).2.2)) contMDiff_const (hη t)]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · have h1 := congrArg Prod.fst (heq t)
        simpa [tangentTimeDeriv] using h1
      · simp [tangentTimeDeriv, constantPoint]
      · refine Eq.trans (funext fun y => ?_)
          (congrArg (fun v : Tangent (FlatTorus 3) => v.2.2) (heq t))
        have e1 : eigenSum 1 0 = (1 : ℍ[ℝ]) := by simp [eigenSum]
        have hA : ⟪(1 : ℍ[ℝ]), unitI * 1 * unitI⟫ = (-1 : ℝ) := by
          simp [Quaternion.inner_def, unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
        have hB : ∫ z, ⟪(w t).2.2 z, unitI * 1 * unitI⟫ +
            ⟪(1 : ℍ[ℝ]), modelSpinor (w t).2.2 z⟫ ∂haar 3 = 0 := by
          have hn := (hη t).continuous
          rw [integral_add (integrable_of_continuous_torus (hn.inner continuous_const))
            (integrable_of_continuous_torus (continuous_const.inner (continuous_modelSpinor hn))),
            integral_inner (integrable_of_continuous_torus (continuous_modelSpinor hn))]
          simp only [real_inner_comm (unitI * (1 : ℍ[ℝ]) * unitI)]
          rw [integral_inner (integrable_of_continuous_torus hn)]
          have hm : ∫ z, modelSpinor (w t).2.2 z ∂haar 3 =
              unitI * (∫ z, (w t).2.2 z ∂haar 3) * unitI := by
            unfold modelSpinor
            rw [integral_add (integrable_of_continuous_torus (by fun_prop)) (integrable_const _),
              integral_smul, integral_sub (integrable_of_continuous_torus hn) (integrable_const _)]
            simp
          have h0 := hperp t
          rw [integral_inner (integrable_of_continuous_torus hn)] at h0
          rw [hm]
          simp only [Quaternion.inner_def] at h0 ⊢
          simp [unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h0 ⊢
          linarith
        simp only [Prod.snd_add, constantPoint, e1, modelSpinor_const, hA, hB, integral_const,
          probReal_univ, one_smul, zero_smul, sub_zero, Pi.add_apply, BlownUp.radius_mk,
            BlownUp.spinor_mk]
        simp [tangentTimeDeriv])
  have hd : ∀ t, HasDerivAt (fun s => (w s).2.1)
      ((-(3 * radialRadius t ^ 2 - 1)) • (w t).2.1) t := fun t => by
    refine ((hwr.differentiable (by simp) t).hasDerivAt).congr_deriv ?_
    have h1 := congrArg (fun v : Tangent (FlatTorus 3) => v.2.1) (heq t)
    simp only [tangentTimeDeriv, Prod.snd_add, Prod.fst_add, Prod.snd_zero, Prod.fst_zero] at h1
    simp only [smul_eq_mul]
    linarith
  have hs := exists_eq_smul_of_hasDerivAt (fun t => (radialSpeed_pos t).ne')
    hasDerivAt_radialSpeed hd
  have hgd : ∀ (t : ℝ) (g : FlatTorus 3 → ℝ),
      gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) (radialPath t)
        g = gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
          (constantPoint 1) g := fun _ _ => rfl
  refine ⟨fun _ => (radialSpeed 0)⁻¹ * (w 0).2.1, ⟨f, hf, fun t => ?_⟩,
    fun x ⟨g, _, hx⟩ => funext fun i => ?_⟩
  · rw [hgd]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simpa using congrArg Prod.fst (hwf t)
    · simp [gaugeDirection, hs t]
      ring
    · simpa using congrArg (fun v => v.2.2) (hwf t)
  · have h1 := congrArg (fun v : Tangent (FlatTorus 3) => v.2.1) (hx 0)
    simp [gaugeDirection] at h1
    rw [Fin.fin_one_eq_zero i, h1]
    field_simp [(radialSpeed_pos 0).ne']

end MonopoleFloer
