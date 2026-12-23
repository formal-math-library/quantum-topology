/-
A perturbation on the flat three-torus that makes the linearised flow equation along paths of
constant spinors diagonal.
-/
import Canon.MonopoleFloer.CriticalPoint
import Canon.Lemmas.MonopoleFloer.FlatTorusPath
import Canon.Lemmas.Manifold.TorusSmoothPrimitive

/-!
# A diagonal model on the flat three-torus

The perturbation `modelPerturbation` cancels the curvature, the quadratic term and the Dirac
operator and leaves the gradient `(a, 3 (Φ - Φ̄) + i Φ̄ i)`, `Φ̄` the mean of `Φ`.  On constant
spinors it is that of `torusPerturbation 1`, and it commutes with constant gauge transformations.

* `MonopoleFloer.not_isCriticalPoint_drift`: the perturbation `driftPerturbation` has no critical
  points.
* `MonopoleFloer.blownGradient_model`: the vector field on the blow-up.
* `MonopoleFloer.hessian_model_eigenSum`: its derivative at a constant spinor `P + S j`, split
  into the mean-zero part and the components along `i`, `k` and `-S + P j`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten

noncomputable section

namespace MonopoleFloer

/-- The linear map `φ ↦ 3 (φ - φ̄) + i φ̄ i`, with `φ̄` the mean. -/
def modelSpinor (φ : FlatTorus 3 → ℍ[ℝ]) : FlatTorus 3 → ℍ[ℝ] := fun y =>
  (3 : ℝ) • (φ y - ∫ z, φ z ∂haar 3) + unitI * (∫ z, φ z ∂haar 3) * unitI

/-- The perturbation that leaves the gradient `(a, 3 (Φ - Φ̄) + i Φ̄ i)`. -/
def modelPerturbation : Field (FlatTorus 3) → Field (FlatTorus 3) := fun x =>
  (fun y k => x.1 y k - starCurvature isLocalFrameOn_torus (torusFrame 0) x.1 y k +
      2 * (quadratic (direction isLocalFrameOn_torus (torusFrame 0) y) (x.2 y)
        (Pi.single k 1)).im,
    fun y => modelSpinor x.2 y -
      diracOperator isLocalFrameOn_torus (torusFrame 0) x.1 x.2 y)

/-- A continuous function on the torus is integrable. -/
theorem integrable_of_continuous_torus {V : Type*} [NormedAddCommGroup V] {f : FlatTorus 3 → V}
    (hf : Continuous f) : Integrable f (haar 3) :=
  (memLp_haar_of_continuous hf 1).integrable le_rfl

/-- The linear map is homogeneous. -/
theorem modelSpinor_smul (r : ℝ) (φ : FlatTorus 3 → ℍ[ℝ]) :
    modelSpinor (r • φ) = r • modelSpinor φ := by
  funext y
  simp only [modelSpinor, Pi.smul_apply, integral_smul, mul_smul_comm, smul_mul_assoc]
  module

/-- The linear map is additive on continuous spinors. -/
theorem modelSpinor_add {φ η : FlatTorus 3 → ℍ[ℝ]} (hφ : Continuous φ) (hη : Continuous η) :
    modelSpinor (φ + η) = modelSpinor φ + modelSpinor η := by
  funext y
  simp only [modelSpinor, Pi.add_apply,
    integral_add (integrable_of_continuous_torus hφ) (integrable_of_continuous_torus hη),
    mul_add, add_mul]
  module

/-- The image of a continuous spinor is continuous. -/
theorem continuous_modelSpinor {φ : FlatTorus 3 → ℍ[ℝ]} (hφ : Continuous φ) :
    Continuous (modelSpinor φ) := by
  unfold modelSpinor
  fun_prop

/-- The Dirac operator on the torus is homogeneous in the spinor. -/
theorem diracOperator_torus_smul (a : FlatTorus 3 → Fin 3 → ℝ) {φ : FlatTorus 3 → ℍ[ℝ]}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (r : ℝ) (y : FlatTorus 3) :
    diracOperator isLocalFrameOn_torus (torusFrame 0) a (r • φ) y =
      r • diracOperator isLocalFrameOn_torus (torusFrame 0) a φ y := by
  have hd : ∀ i, frameDeriv torusFrame i (r • φ) y = r • frameDeriv torusFrame i φ y := fun i =>
    frameDeriv_clm_apply torusFrame i (r • ContinuousLinearMap.id ℝ ℍ[ℝ])
      (hφ.mdifferentiableAt (by simp))
  simp only [diracOperator_torus, hd, Pi.smul_apply, mul_smul_comm, smul_mul_assoc,
    Fin.sum_univ_three]
  module

/-- The spinor of the vector field of the model. -/
theorem spinorGradient_model {c : BlownUp (FlatTorus 3)}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) :
    spinorGradient isLocalFrameOn_torus (torusFrame 0) modelPerturbation c =
      modelSpinor c.spinor := by
  funext y
  have h : ∀ r : ℝ, (modelPerturbation (c.form, r • c.spinor)).2 y =
      r • (modelSpinor c.spinor y -
        diracOperator isLocalFrameOn_torus (torusFrame 0) c.form c.spinor y) := fun r => by
    show modelSpinor (r • c.spinor) y -
      diracOperator isLocalFrameOn_torus (torusFrame 0) c.form (r • c.spinor) y = _
    rw [modelSpinor_smul, diracOperator_torus_smul c.form hφ, Pi.smul_apply, smul_sub]
  have hb : blownPerturbation modelPerturbation c y = modelSpinor c.spinor y -
      diracOperator isLocalFrameOn_torus (torusFrame 0) c.form c.spinor y := by
    unfold blownPerturbation
    split_ifs with h0
    · rw [BlownUp.blowDown, h, inv_smul_smul₀ h0]
    · simp only [h]
      exact ((hasDerivAt_id (0 : ℝ)).smul_const _).deriv.trans (one_smul _ _)
  rw [spinorGradient, hb, add_sub_cancel]

/-- The number `Λ` of the model. -/
theorem rate_model {c : BlownUp (FlatTorus 3)} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) :
    rate isLocalFrameOn_torus (torusFrame 0) modelPerturbation c =
      ∫ y, ⟪c.spinor y, modelSpinor c.spinor y⟫ ∂haar 3 := by
  rw [rate, spinorGradient_model hφ, frameVolume_torusFrame_eq_haar]

/-- The vector field of the model on the blow-up. -/
theorem blownGradient_model {c : BlownUp (FlatTorus 3)}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) :
    blownGradient isLocalFrameOn_torus (torusFrame 0) modelPerturbation c =
      (c.form, (∫ y, ⟪c.spinor y, modelSpinor c.spinor y⟫ ∂haar 3) * c.radius,
        fun y => modelSpinor c.spinor y -
          (∫ z, ⟪c.spinor z, modelSpinor c.spinor z⟫ ∂haar 3) • c.spinor y) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext y k
    simp only [blownGradient, gradient, modelPerturbation, BlownUp.blowDown]
    ring
  · simp only [blownGradient, rate_model hφ]
  · funext y
    simp only [blownGradient, rate_model hφ, spinorGradient_model hφ]

/-- On a constant spinor the linear map is `φ ↦ i φ i`. -/
theorem modelSpinor_const (p : ℍ[ℝ]) :
    modelSpinor (fun _ => p) = fun _ => unitI * p * unitI := by
  funext y
  simp [modelSpinor]

/-- At a constant point the model has the vector field of `torusPerturbation 1`. -/
theorem blownGradient_model_constantPoint (p : ℍ[ℝ]) :
    blownGradient isLocalFrameOn_torus (torusFrame 0) modelPerturbation (constantPoint p) =
      blownGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1)
        (constantPoint p) := by
  rw [blownGradient_model (c := constantPoint p) contMDiff_const]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext y k
    simp [blownGradient, gradient, starCurvature_torus, constantPoint, BlownUp.blowDown,
      quadratic, spinorInner, clifford, torusPerturbation, frameDeriv_fun_const]
  · simp [blownGradient, constantPoint]
  · funext y
    simp only [blownGradient, rate, spinorGradient_constantPoint, one_smul]
    simp [constantPoint, modelSpinor_const, frameVolume_torusFrame_eq_haar]

/-- The constant point of an eigenspinor is critical for the model. -/
theorem blownGradient_model_eigen {p : ℍ[ℝ]} (hp : ‖p‖ = 1) {s : ℝ}
    (hs : unitI * p * unitI = s • p) :
    blownGradient isLocalFrameOn_torus (torusFrame 0) modelPerturbation (constantPoint p) = 0 :=
  (blownGradient_model_constantPoint p).trans (blownGradient_constantPoint 1 s hp hs)

/-- The derivative of the vector field of the model at a smooth point. -/
theorem hessian_model {c : BlownUp (FlatTorus 3)} {v : Tangent (FlatTorus 3)}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v.2.2) :
    hessian isLocalFrameOn_torus (torusFrame 0) modelPerturbation c v =
      (v.1,
        (∫ y, ⟪c.spinor y, modelSpinor c.spinor y⟫ ∂haar 3) * v.2.1 +
          (∫ y, ⟪v.2.2 y, modelSpinor c.spinor y⟫ + ⟪c.spinor y, modelSpinor v.2.2 y⟫ ∂haar 3) *
            c.radius,
        fun y => modelSpinor v.2.2 y -
          (∫ z, ⟪c.spinor z, modelSpinor c.spinor z⟫ ∂haar 3) • v.2.2 y -
          (∫ z, ⟪v.2.2 z, modelSpinor c.spinor z⟫ + ⟪c.spinor z, modelSpinor v.2.2 z⟫ ∂haar 3) •
            c.spinor y) := by
  have hc := hφ.continuous
  have hn := hη.continuous
  have hTc := continuous_modelSpinor hc
  have hTn := continuous_modelSpinor hn
  set A : ℝ := ∫ y, ⟪c.spinor y, modelSpinor c.spinor y⟫ ∂haar 3
  set B : ℝ :=
    ∫ y, ⟪v.2.2 y, modelSpinor c.spinor y⟫ + ⟪c.spinor y, modelSpinor v.2.2 y⟫ ∂haar 3
  set C : ℝ := ∫ y, ⟪v.2.2 y, modelSpinor v.2.2 y⟫ ∂haar 3
  have hT : ∀ s : ℝ, modelSpinor (c.spinor + s • v.2.2) =
      modelSpinor c.spinor + s • modelSpinor v.2.2 := fun s => by
    rw [modelSpinor_add (η := s • v.2.2) hc (hn.const_smul s), modelSpinor_smul]
  have hs : ∀ s : ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (c.move s v).spinor := fun s =>
    hφ.add ((s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hη)
  have hL : ∀ s : ℝ, ∫ y, ⟪(c.spinor + s • v.2.2) y,
      modelSpinor (c.spinor + s • v.2.2) y⟫ ∂haar 3 = A + id s * B + (id s * id s) * C := by
    intro s
    have i0 : Integrable (fun y => ⟪c.spinor y, modelSpinor c.spinor y⟫) (haar 3) :=
      integrable_of_continuous_torus (hc.inner hTc)
    have i1 : Integrable
        (fun y => ⟪v.2.2 y, modelSpinor c.spinor y⟫ + ⟪c.spinor y, modelSpinor v.2.2 y⟫)
        (haar 3) := integrable_of_continuous_torus ((hn.inner hTc).add (hc.inner hTn))
    have i2 : Integrable (fun y => ⟪v.2.2 y, modelSpinor v.2.2 y⟫) (haar 3) :=
      integrable_of_continuous_torus (hn.inner hTn)
    have e : ∀ y, ⟪(c.spinor + s • v.2.2) y, modelSpinor (c.spinor + s • v.2.2) y⟫ =
        ⟪c.spinor y, modelSpinor c.spinor y⟫ +
          s * (⟪v.2.2 y, modelSpinor c.spinor y⟫ + ⟪c.spinor y, modelSpinor v.2.2 y⟫) +
          s * s * ⟪v.2.2 y, modelSpinor v.2.2 y⟫ := fun y => by
      rw [hT]
      simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right]
      ring
    simp only [e, id_eq]
    rw [integral_add (i0.fun_add (i1.const_mul _)) (i2.const_mul _),
      integral_add i0 (i1.const_mul _), integral_const_mul, integral_const_mul]
  have hg : ∀ s : ℝ,
      blownGradient isLocalFrameOn_torus (torusFrame 0) modelPerturbation (c.move s v) =
      (c.form + id s • v.1, (A + id s * B + (id s * id s) * C) * (c.radius + id s * v.2.1),
        fun y => (modelSpinor c.spinor y + id s • modelSpinor v.2.2 y) -
          (A + id s * B + (id s * id s) * C) • (c.spinor y + id s • v.2.2 y)) := fun s => by
    rw [blownGradient_model (hs s), ← hL s]
    refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
    show modelSpinor (c.spinor + s • v.2.2) y - (∫ z, ⟪(c.spinor + s • v.2.2) z,
      modelSpinor (c.spinor + s • v.2.2) z⟫ ∂haar 3) • (c.spinor + s • v.2.2) y = _
    rw [hT]
    rfl
  have h0 : HasDerivAt (fun s : ℝ => A + id s * B + (id s * id s) * C) B 0 :=
    ((((hasDerivAt_id (0 : ℝ)).mul_const B).const_add A).fun_add
      (((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id 0)).mul_const C)).congr_deriv (by simp)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext y k
    simp only [hessian, hg]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const (v.1 y k)).const_add (c.form y k)).deriv.trans
      (one_mul _)
  · simp only [hessian, hg]
    refine (h0.fun_mul
      (((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add c.radius)).deriv.trans ?_
    simp
    ring
  · funext y
    simp only [hessian, hg]
    refine ((((hasDerivAt_id (0 : ℝ)).smul_const (modelSpinor v.2.2 y)).const_add
      (modelSpinor c.spinor y)).fun_sub (h0.fun_smul
        (((hasDerivAt_id (0 : ℝ)).smul_const (v.2.2 y)).const_add (c.spinor y)))).deriv.trans ?_
    simp only [id_eq, mul_zero, zero_mul, zero_smul, add_zero, one_smul]
    abel

/-- The component along `-S + P j` of a quaternion. -/
def turnPart (P S : ℝ) (m : ℍ[ℝ]) : ℝ := -(S * m.re) + P * m.imJ

/-- A quaternion orthogonal to `P + S j` is the sum of its components along `i`, `k` and
`-S + P j`. -/
theorem eq_of_orthogonal_eigenSum {P S : ℝ} (h : P ^ 2 + S ^ 2 = 1) {m : ℍ[ℝ]}
    (hm : ⟪eigenSum P S, m⟫ = 0) :
    m = m.imI • unitI + m.imK • unitK + turnPart P S m • eigenTurn P S := by
  have hm' : P * m.re + S * m.imJ = 0 := by
    simpa [Quaternion.inner_def, eigenSum, unitJ, imQ_re, imQ_imI, imQ_imJ, imQ_imK] using hm
  ext <;> simp [eigenTurn, eigenSum, turnPart, unitI, unitJ, unitK, imQ_re, imQ_imI, imQ_imJ,
    imQ_imK]
  · linear_combination -(m.re * h) + P * hm'
  · linear_combination -(m.imJ * h) + S * hm'

/-- The derivative at `P + S j` in the direction `(b, t, U + I i + K k + X (-S + P j))`, where
`U` has mean zero. -/
theorem hessian_model_eigenSum {P S : ℝ} (h : P ^ 2 + S ^ 2 = 1) {v : Tangent (FlatTorus 3)}
    {U : FlatTorus 3 → ℍ[ℝ]} {I K X : ℝ} (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ U)
    (h0 : ∫ y, U y ∂haar 3 = 0)
    (hv : v.2.2 = fun y => U y + (I • unitI + K • unitK + X • eigenTurn P S)) :
    hessian isLocalFrameOn_torus (torusFrame 0) modelPerturbation
        (constantPoint (eigenSum P S)) v =
      (v.1, (S ^ 2 - P ^ 2) * v.2.1, fun y => (3 - (S ^ 2 - P ^ 2)) • U y +
        ((-(2 * S ^ 2) * I) • unitI + (2 * P ^ 2 * K) • unitK +
          ((-2 * (S ^ 2 - P ^ 2) * X) • eigenTurn P S - (2 * P * S * X) • eigenSum P S))) := by
  set m : ℍ[ℝ] := I • unitI + K • unitK + X • eigenTurn P S with hm
  have hvm : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v.2.2 := hv ▸ hU.add contMDiff_const
  have hmean : ∫ y, v.2.2 y ∂haar 3 = m := by
    rw [hv, integral_add (integrable_of_continuous_torus hU.continuous) (integrable_const _), h0]
    simp
  rw [hessian_model (c := constantPoint (eigenSum P S)) contMDiff_const hvm]
  have hA : ∫ y, ⟪(constantPoint (eigenSum P S)).spinor y,
      modelSpinor (constantPoint (eigenSum P S)).spinor y⟫ ∂haar 3 = S ^ 2 - P ^ 2 := by
    simp only [constantPoint, modelSpinor_const, unitI_conj_eigenSum, integral_const,
      probReal_univ, one_smul, BlownUp.spinor_mk]
    simp [Quaternion.inner_def, eigenSum, unitJ, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  have hB : ∫ y, ⟪v.2.2 y, modelSpinor (constantPoint (eigenSum P S)).spinor y⟫ +
      ⟪(constantPoint (eigenSum P S)).spinor y, modelSpinor v.2.2 y⟫ ∂haar 3 =
      4 * P * S * X := by
    have hc := hvm.continuous
    simp only [constantPoint, modelSpinor_const, unitI_conj_eigenSum, BlownUp.spinor_mk]
    rw [integral_add (integrable_of_continuous_torus (hc.inner continuous_const))
      (integrable_of_continuous_torus
        (continuous_const.inner (continuous_modelSpinor hc)))]
    have e1 : ∫ y, ⟪v.2.2 y, eigenSum (-P) S⟫ ∂haar 3 = ⟪m, eigenSum (-P) S⟫ := by
      simp only [real_inner_comm (eigenSum (-P) S)]
      rw [integral_inner (integrable_of_continuous_torus hc), hmean]
    have e2 : ∫ y, ⟪eigenSum P S, modelSpinor v.2.2 y⟫ ∂haar 3 =
        ⟪eigenSum P S, unitI * m * unitI⟫ := by
      rw [integral_inner (integrable_of_continuous_torus (continuous_modelSpinor hc))]
      unfold modelSpinor
      rw [integral_add (integrable_of_continuous_torus (by fun_prop)) (integrable_const _),
        integral_smul, integral_sub (integrable_of_continuous_torus hc) (integrable_const _),
        hmean]
      simp
    rw [e1, e2]
    simp [hm, Quaternion.inner_def, eigenTurn, eigenSum, unitI, unitJ, unitK, imQ_re, imQ_imI,
      imQ_imJ, imQ_imK]
    ring
  rw [hA, hB]
  refine Prod.ext rfl (Prod.ext ?_ (funext fun y => ?_))
  · simp [constantPoint]
  · simp only [modelSpinor, hmean, constantPoint, BlownUp.spinor_mk]
    rw [show v.2.2 y = U y + m from congrFun hv y, hm]
    ext <;> simp [eigenTurn, eigenSum, unitI, unitJ, unitK, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    · linear_combination -(S * X) * h
    · linear_combination I * h
    · linear_combination -(P * X) * h
    · linear_combination -(K * h)

/-- The perturbation with gradient `(∗F / i + dx₀ - 2 q(Φ) / i, Φ)`. -/
def driftPerturbation : Field (FlatTorus 3) → Field (FlatTorus 3) := fun x =>
  (fun _ k => if k = 0 then 1 else 0,
    fun y => x.2 y - diracOperator isLocalFrameOn_torus (torusFrame 0) x.1 x.2 y)

/-- It has no critical points. -/
theorem not_isCriticalPoint_drift (c : BlownUp (FlatTorus 3)) :
    ¬ IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) driftPerturbation c := by
  rintro ⟨⟨⟨ha, hφ⟩, -, hn⟩, h⟩
  have hs : ∀ y, spinorGradient isLocalFrameOn_torus (torusFrame 0) driftPerturbation c y =
      c.spinor y := fun y => by
    have hr : ∀ r : ℝ, (driftPerturbation (c.form, r • c.spinor)).2 y = r • (c.spinor y -
        diracOperator isLocalFrameOn_torus (torusFrame 0) c.form c.spinor y) := fun r => by
      show (r • c.spinor) y -
        diracOperator isLocalFrameOn_torus (torusFrame 0) c.form (r • c.spinor) y = _
      rw [diracOperator_torus_smul c.form hφ, smul_sub, Pi.smul_apply]
    rw [spinorGradient, blownPerturbation]
    split_ifs with h0
    · rw [BlownUp.blowDown, hr, inv_smul_smul₀ h0, add_sub_cancel]
    · simp only [hr]
      rw [((hasDerivAt_id' (0 : ℝ)).smul_const _).deriv, one_smul, add_sub_cancel]
  have hr : rate isLocalFrameOn_torus (torusFrame 0) driftPerturbation c = 1 := by
    simp only [rate, hs, real_inner_self_eq_norm_sq]
    exact hn
  have hrad : c.radius = 0 := by
    have h1 := congrArg (fun v : Tangent (FlatTorus 3) => v.2.1) h
    simpa [blownGradient, hr] using h1
  have hcurl : ∀ y, frameDeriv torusFrame 1 (fun z => c.form z 2) y -
      frameDeriv torusFrame 2 (fun z => c.form z 1) y + 1 = 0 := fun y => by
    have h1 := congrFun (congrFun (congrArg Prod.fst h) y) 0
    simpa [blownGradient, gradient, starCurvature_torus, BlownUp.blowDown, hrad, quadratic,
      spinorInner, clifford, spinorSMul, driftPerturbation] using h1
  have hi : ∀ i j, Integrable (fun y => frameDeriv torusFrame i (fun z => c.form z j) y)
      (haar 3) := fun i j => integrable_of_continuous_torus
    (contMDiff_frameDeriv_torusFrame (contMDiff_pi_space.1 ha j) i).continuous
  have h2 := congrArg (fun g => ∫ y, g y ∂haar 3) (funext hcurl)
  simp [integral_add ((hi 1 2).sub' (hi 2 1)) (integrable_const _),
    integral_sub (hi 1 2) (hi 2 1),
    integral_frameDeriv_eq_zero (contMDiff_pi_space.1 ha _)] at h2

end MonopoleFloer
