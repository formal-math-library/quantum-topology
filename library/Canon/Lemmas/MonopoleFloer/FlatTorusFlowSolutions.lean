/-
The decaying solutions of the linearised flow of the diagonal model along the flow path and along
the constant path at `1` on the flat three-torus.
-/
import Canon.Lemmas.MonopoleFloer.FlatTorusFlow

/-!
# The decaying solutions along the flow path

* `MonopoleFloer.flowSolution`: translation and rotation, a basis modulo gauge of the decaying
  solutions along `flowPath` (`MonopoleFloer.flowSolution_basis`).
* `MonopoleFloer.rest_kernel`: along the constant path at `1` only the phases decay.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace MonopoleFloer

/-- The eigenpath of the trajectory from `j` to `1`. -/
def flowEigenPath : EigenPath where
  P := flowUnstable
  S := flowStable
  radial := flowNorm
  meanFree t := flowUnstable t * Real.exp (-(4 * t))
  phase := flowUnstable
  cross := flowStable
  turn t := flowUnstable t * flowStable t
  unit := flowUnstable_sq_add
  smooth := ⟨contDiff_flowUnstable, contDiff_flowStable⟩
  smooth_factor := ⟨contDiff_flowNorm, contDiff_flowUnstable.mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg), contDiff_flowUnstable,
    contDiff_flowStable, contDiff_flowUnstable.mul contDiff_flowStable⟩
  factor_ne t := ⟨(flowNorm_pos t).ne', mul_ne_zero (flowUnstable_pos t).ne' (Real.exp_pos _).ne',
    (flowUnstable_pos t).ne', (flowStable_pos t).ne',
    mul_ne_zero (flowUnstable_pos t).ne' (flowStable_pos t).ne'⟩
  hasDerivAt_P := hasDerivAt_flowUnstable
  hasDerivAt_S := hasDerivAt_flowStable
  hasDerivAt_radial t := (hasDerivAt_flowNorm t).congr_deriv (by ring)
  hasDerivAt_meanFree t :=
    ((hasDerivAt_flowUnstable t).fun_mul
      ((hasDerivAt_id t).const_mul (4 : ℝ)).fun_neg.exp).congr_deriv (by
        simp only [id_eq, mul_one]
        linear_combination (flowUnstable t * Real.exp (-(4 * t))) * flowUnstable_sq_add t)
  hasDerivAt_phase := hasDerivAt_flowUnstable
  hasDerivAt_cross := hasDerivAt_flowStable
  hasDerivAt_turn t :=
    ((hasDerivAt_flowUnstable t).fun_mul (hasDerivAt_flowStable t)).congr_deriv (by ring)
  tendsto_atTop := by
    obtain ⟨hP, hS⟩ := tendsto_flow_atTop
    have he : Tendsto (fun t : ℝ => Real.exp (-(4 * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop four_pos))
    exact ⟨hP, hS, tendsto_flowNorm_atTop, by simpa using hP.mul he, hS,
      by simpa using hP.mul hS, 1, hP⟩
  tendsto_meanFree_atBot := by
    have e : (fun t => flowUnstable t * Real.exp (-(4 * t))) =
        fun t => flowStable t * Real.exp (-(2 * t)) := funext fun t => by
      simp only [flowUnstable, flowStable, div_mul_eq_mul_div, ← Real.exp_add]
      ring_nf
    rw [e]
    exact tendsto_flow_atBot.2.pos_mul_atTop one_pos
      (Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp
        (tendsto_id.const_mul_atBot two_pos)))

/-- The eigenpath resting at `1`. -/
def restEigenPath : EigenPath where
  P _ := 1
  S _ := 0
  radial := Real.exp
  meanFree t := Real.exp (-(4 * t))
  phase _ := 1
  cross t := Real.exp (-(2 * t))
  turn t := Real.exp (-(2 * t))
  unit _ := by norm_num
  smooth := ⟨contDiff_const, contDiff_const⟩
  smooth_factor := ⟨Real.contDiff_exp,
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg, contDiff_const,
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg,
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg⟩
  factor_ne t := ⟨(Real.exp_pos _).ne', (Real.exp_pos _).ne', one_ne_zero, (Real.exp_pos _).ne',
    (Real.exp_pos _).ne'⟩
  hasDerivAt_P t := (hasDerivAt_const t (1 : ℝ)).congr_deriv (by ring)
  hasDerivAt_S t := (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)
  hasDerivAt_radial t := (Real.hasDerivAt_exp t).congr_deriv (by ring)
  hasDerivAt_meanFree t :=
    ((hasDerivAt_id t).const_mul (4 : ℝ)).fun_neg.exp.congr_deriv (by simp only [id_eq]; ring)
  hasDerivAt_phase t := (hasDerivAt_const t (1 : ℝ)).congr_deriv (by ring)
  hasDerivAt_cross t :=
    ((hasDerivAt_id t).const_mul (2 : ℝ)).fun_neg.exp.congr_deriv (by simp only [id_eq]; ring)
  hasDerivAt_turn t :=
    ((hasDerivAt_id t).const_mul (2 : ℝ)).fun_neg.exp.congr_deriv (by simp only [id_eq]; ring)
  tendsto_atTop := by
    have he : ∀ c : ℝ, 0 < c → Tendsto (fun t : ℝ => Real.exp (-(c * t))) atTop (𝓝 0) :=
      fun c hc => Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))
    exact ⟨tendsto_const_nhds, tendsto_const_nhds, Real.tendsto_exp_atTop, he 4 four_pos,
      he 2 two_pos, he 2 two_pos, 1, tendsto_const_nhds⟩
  tendsto_meanFree_atBot := Real.tendsto_exp_atTop.comp
    (tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot four_pos))

/-- The resting eigenpath is the constant path at `1`. -/
theorem restEigenPath_path : restEigenPath.path = fun _ => constantPoint 1 := by
  funext t
  simp [EigenPath.path, restEigenPath, eigenSum]

/-- The flow path tends to `j` at `-∞`. -/
theorem tendsToPoint_flowPath_atBot :
    TendsToPoint (torusFrame (d := 3)) atBot flowPath (constantPoint unitJ) := by
  refine ⟨tendsSmoothly_const_family (d := fun _ => 0) (Eventually.of_forall fun t => rfl)
    tendsto_const_nhds, tendsto_const_nhds, tendsSmoothly_const_family
      (d := fun t => eigenSum (flowUnstable t) (flowStable t))
      (Eventually.of_forall fun t => rfl) ?_⟩
  convert (tendsto_flow_atBot.1.smul_const (1 : ℍ[ℝ])).add
    (tendsto_flow_atBot.2.smul_const unitJ) using 2
  · rfl
  · rw [one_smul, zero_smul, zero_add]
    rfl

/-- A path of constant spinors orthogonal to the path, with limits tangent to the orbits, decays. -/
theorem isDecaying_constFamily (d : EigenPath) {c₀ : BlownUp (FlatTorus 3)}
    (hc : TendsToPoint (torusFrame (d := 3)) atBot d.path c₀) {η : ℝ → ℍ[ℝ]}
    (hη : ContDiff ℝ ∞ η) (hperp : ∀ t, ⟪eigenSum (d.P t) (d.S t), η t⟫ = 0) {p₀ : ℍ[ℝ]} {a₀ a₁ : ℝ}
    (hp : c₀.spinor = fun _ => p₀) (h₀ : Tendsto η atBot (𝓝 (a₀ • -(p₀ * unitI))))
    (h₁ : Tendsto η atTop (𝓝 (a₁ • -unitI))) :
    IsDecaying isLocalFrameOn_torus (torusFrame 0) d.path fun t => (0, 0, fun _ => η t) := by
  refine ⟨⟨⟨⟨contMDiff_const, hη.contMDiff.comp contMDiff_fst⟩, contDiff_const⟩,
    fun t => ⟨⟨contMDiff_const, contMDiff_const⟩, ?_⟩⟩,
    ⟨c₀, (0, 0, fun _ => a₀ • -(p₀ * unitI)), hc, ⟨fun _ => a₀, contMDiff_const, ?_⟩,
      tendsSmoothly_const_family (d := fun _ => 0) (Eventually.of_forall fun t => rfl)
        tendsto_const_nhds, tendsto_const_nhds,
      tendsSmoothly_const_family (Eventually.of_forall fun t => rfl) h₀⟩,
    ⟨constantPoint 1, (0, 0, fun _ => a₁ • -unitI), d.tendsToPoint_atTop,
      ⟨fun _ => a₁, contMDiff_const, ?_⟩,
      tendsSmoothly_const_family (d := fun _ => 0) (Eventually.of_forall fun t => rfl)
        tendsto_const_nhds, tendsto_const_nhds,
      tendsSmoothly_const_family (Eventually.of_forall fun t => rfl) h₁⟩⟩
  · simp [EigenPath.path, constantPoint, hperp]
  · refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y => ?_))
    · simp [gaugeDirection, frameDeriv_fun_const]
    · simp [gaugeDirection, spinorSMul_I_torus, hp]
  · refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y => ?_))
    · simp [gaugeDirection, frameDeriv_fun_const]
    · simp [gaugeDirection, spinorSMul_I_torus, constantPoint]

/-- The gauge direction at `P + S j` by a constant. -/
theorem gaugeDirection_eigenSum (P S a : ℝ) :
    gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
        (constantPoint (eigenSum P S)) (fun _ => a) =
      (0, 0, fun _ => (-(a * P)) • unitI + (a * S) • unitK) := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y => ?_))
  · simp [gaugeDirection, frameDeriv_fun_const]
  · simp only [gaugeDirection, spinorSMul_I_torus, constantPoint]
    ext <;> simp [eigenSum, unitI, unitJ, unitK, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The two decaying solutions along the flow path: translation and rotation. -/
def flowSolution : Fin 2 → ℝ → Tangent (FlatTorus 3) :=
  ![fun t => (0, 0, fun _ =>
      (flowUnstable t * flowStable t) • eigenTurn (flowUnstable t) (flowStable t)),
    fun t => (0, 0, fun _ => flowStable t • unitK)]

/-- The combination `a` times the translation plus `b` times the rotation. -/
def flowVariation (a b : ℝ) (t : ℝ) : Tangent (FlatTorus 3) :=
  (0, 0, fun _ => (a * (flowUnstable t * flowStable t)) • eigenTurn (flowUnstable t) (flowStable t) +
    (b * flowStable t) • unitK)

/-- The combinations decay and solve the equation. -/
theorem flowVariation_spec (a b : ℝ) :
    (∀ t, (flowVariation a b t).2.1 = 0) ∧
      IsDecaying isLocalFrameOn_torus (torusFrame 0) flowPath (flowVariation a b) ∧
      linearisedFlow isLocalFrameOn_torus (torusFrame 0) modelPerturbation flowPath
        (flowVariation a b) = 0 := by
  set d := flowEigenPath
  obtain ⟨hP0, hS0⟩ := tendsto_flow_atBot
  obtain ⟨hP1, hS1⟩ := tendsto_flow_atTop
  have e : unitK = -(unitJ * unitI) := by
    ext <;> simp [unitI, unitJ, unitK, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  refine ⟨fun t => rfl, isDecaying_constFamily d tendsToPoint_flowPath_atBot
    (((contDiff_const.mul (contDiff_flowUnstable.mul contDiff_flowStable)).smul
      d.contDiff_eigenTurn).add ((contDiff_const.mul contDiff_flowStable).smul contDiff_const))
    (fun t => ?_) (p₀ := unitJ) (a₀ := b) (a₁ := 0) rfl ?_ ?_, ?_⟩
  · simp [d, flowEigenPath, Quaternion.inner_def, eigenTurn, eigenSum, unitJ, unitK, imQ_re,
      imQ_imI, imQ_imJ, imQ_imK]
    ring
  · simpa [eigenTurn, eigenSum, ← e] using (((hP0.mul hS0).const_mul a).smul
      ((hS0.neg.smul_const (1 : ℍ[ℝ])).add (hP0.smul_const unitJ))).add
      ((hS0.const_mul b).smul_const unitK)
  · simpa [eigenTurn, eigenSum] using (((hP1.mul hS1).const_mul a).smul
      ((hS1.neg.smul_const (1 : ℍ[ℝ])).add (hP1.smul_const unitJ))).add
      ((hS1.const_mul b).smul_const unitK)
  · funext t
    rw [show flowPath = d.path from rfl, d.linearisedFlow_eq (v := flowVariation a b) (U := fun _ _ => 0)
      (I := fun _ => 0) (K := fun s => b * flowStable s)
      (X := fun s => a * (flowUnstable s * flowStable s))
      (fun s => by funext y; simp [flowVariation, EigenPath.combine, d, flowEigenPath]; abel)
      contMDiff_const (by simp) (fun y => hasDerivAt_const t _) (hasDerivAt_const t _)
      (fun y => hasDerivAt_const t _) (hasDerivAt_const t _)
      ((d.hasDerivAt_cross t).const_mul b) ((d.hasDerivAt_turn t).const_mul a)]
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · simp [flowVariation]
    · simp [flowVariation]
    · simp [d, flowEigenPath, EigenPath.rateAt]
      module

/-- The two solutions decay and solve the equation. -/
theorem flowSolution_spec (i : Fin 2) :
    (∀ t, (flowSolution i t).2.1 = 0) ∧
      IsDecaying isLocalFrameOn_torus (torusFrame 0) flowPath (flowSolution i) ∧
      linearisedFlow isLocalFrameOn_torus (torusFrame 0) modelPerturbation flowPath
        (flowSolution i) = 0 := by
  have e : flowSolution = ![flowVariation 1 0, flowVariation 0 1] := by
    funext i
    fin_cases i <;> simp [flowSolution] <;> funext t <;> simp [flowVariation]
  rw [e]
  fin_cases i
  · exact flowVariation_spec 1 0
  · exact flowVariation_spec 0 1

/-- Every decaying solution is a combination of the two up to a constant phase, in one way. -/
theorem flowSolution_basis {w : ℝ → Tangent (FlatTorus 3)}
    (hw : IsDecaying isLocalFrameOn_torus (torusFrame 0) flowPath w)
    (h : linearisedFlow isLocalFrameOn_torus (torusFrame 0) modelPerturbation flowPath w = 0) :
    ∃! x : Fin 2 → ℝ, ∃ f : FlatTorus 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ t, w t =
      ∑ i, x i • flowSolution i t +
        gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
          (flowPath t) f := by
  obtain ⟨cI, cK, cX, hw⟩ := flowEigenPath.kernel_eq hw h
  refine ⟨![cX, cK + cI], ⟨fun _ => -cI, contMDiff_const, fun t => ?_⟩, fun x ⟨f, _, hx⟩ => ?_⟩
  · rw [hw, flowPath, gaugeDirection_eigenSum]
    refine Prod.ext ?_ (Prod.ext ?_ (funext fun y => ?_))
    · simp [flowSolution]
    · simp [flowSolution]
    · simp [flowSolution, flowEigenPath]
      module
  · have h0 := congrFun (congrArg (fun v => v.2.2) ((hw 0).symm.trans (hx 0))) 0
    simp only [flowPath, gaugeDirection, spinorSMul_I_torus, constantPoint] at h0
    simp [flowSolution, flowEigenPath] at h0
    have hre := congrArg (fun q : ℍ[ℝ] => q.re) h0
    have hI := congrArg (fun q : ℍ[ℝ] => q.imI) h0
    have hK := congrArg (fun q : ℍ[ℝ] => q.imK) h0
    simp [eigenTurn, eigenSum, unitI, unitJ, unitK, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      at hre hI hK
    have hP := flowUnstable_pos 0
    have hS := flowStable_pos 0
    have e0 : x 0 = cX := mul_left_cancel₀
      (mul_ne_zero (mul_pos hP hS).ne' hS.ne') (by linear_combination -hre)
    have ef : f 0 = -cI := mul_left_cancel₀ hP.ne' (by linear_combination hI)
    have e1 : x 1 = cK + cI :=
      mul_left_cancel₀ hS.ne' (by linear_combination -hK - flowStable 0 * ef)
    funext i
    fin_cases i
    · exact e0
    · exact e1

/-- The decaying solutions along the constant trajectory at `1` are constant phases. -/
theorem rest_kernel {w : ℝ → Tangent (FlatTorus 3)}
    (hw : IsDecaying isLocalFrameOn_torus (torusFrame 0) (fun _ => constantPoint 1) w)
    (h : linearisedFlow isLocalFrameOn_torus (torusFrame 0) modelPerturbation
      (fun _ => constantPoint 1) w = 0) :
    ∃ f : FlatTorus 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ t, w t =
      gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
        (constantPoint 1) f := by
  rw [← restEigenPath_path] at hw h
  obtain ⟨cI, cK, cX, hk⟩ := restEigenPath.kernel_eq hw h
  obtain ⟨-, ⟨c, w₀, -, -, hbot⟩, -⟩ := hw
  have hv : cK • unitK + cX • unitJ = (0 : ℍ[ℝ]) := by
    refine eq_zero_of_tendsto_smul (Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp
      ((tendsto_id (x := atBot)).const_mul_atBot (two_pos (α := ℝ)))))
      (((hbot.2.2.tendsto 0).sub_const (cI • unitI)).congr fun t => ?_)
    rw [hk t]
    simp [restEigenPath, eigenTurn, eigenSum, smul_smul]
    module
  have hK := congrArg (fun q : ℍ[ℝ] => q.imK) hv
  have hJ := congrArg (fun q : ℍ[ℝ] => q.imJ) hv
  simp [unitJ, unitK, imQ_imJ, imQ_imK] at hK hJ
  refine ⟨fun _ => -cI, contMDiff_const, fun t => ?_⟩
  rw [hk t, show (1 : ℍ[ℝ]) = eigenSum 1 0 by simp [eigenSum], gaugeDirection_eigenSum]
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  simp [restEigenPath, hK, hJ]

/-- Along the flow path the decaying solutions have dimension two, inside the boundary or not. -/
theorem hasDimensionWithin_flowPath {T : Set (ℝ → Tangent (FlatTorus 3))}
    (hT : ∀ v : ℝ → Tangent (FlatTorus 3), (∀ t, (v t).2.1 = 0) → v ∈ T) :
    HasDimensionWithin isLocalFrameOn_torus (torusFrame 0) modelPerturbation T flowPath 2 :=
  ⟨flowSolution, fun i => ⟨hT _ (flowSolution_spec i).1, (flowSolution_spec i).2⟩,
    fun _ _ hw h => flowSolution_basis hw h⟩

end MonopoleFloer
