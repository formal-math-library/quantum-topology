/-
The kernel of the derivative of the vector field at constant points of the flat three-torus.
-/
import Canon.Lemmas.MonopoleFloer.FlatTorusLine
import Canon.Lemmas.MonopoleFloer.FlatTorusWaves

/-!
# The kernel of the derivative at constant points of the flat three-torus

At the reducible point with constant spinor `p`, where `i p i = s p`, only the tangents of the gauge
orbit are sent to tangents of the orbit by the derivative of the perturbed vector field.  A multiple
of the spinor, added to the gradient, makes the eigenvalue at the spinor `1` zero.  The derivative
stays the same along the boundary, but it kills the normal direction.

## Main results

* `MonopoleFloer.exists_eq_gaugeDirection_of_lineDerivative`: the kernel modulo gauge.
* `MonopoleFloer.normalPerturbation μ`: the perturbation with eigenvalue zero.
* `MonopoleFloer.deriv_blownGradient_normalPerturbation`: the derivative along the boundary.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten

noncomputable section

namespace MonopoleFloer

/-- **The kernel modulo gauge.**  For `0 < |μ| < π` take an eigenspinor `p` of `ψ ↦ i ψ i` whose
eigenspace is the complex line of `p`.  A variation whose image is tangent to the gauge orbit of the
constant point of `p` is itself tangent to it. -/
theorem exists_eq_gaugeDirection_of_lineDerivative {μ σ : ℝ} (hμ0 : μ ≠ 0) (hμ : |μ| < Real.pi)
    (hσ2 : σ ^ 2 = 1) {p : ℍ[ℝ]} (hp : ‖p‖ = 1) (hσ : unitI * p * unitI = σ • p)
    (hspan : ∀ m, unitI * m * unitI = σ • m → ∃ α β : ℝ, m = α • p + β • -(p * unitI))
    {v : Tangent (FlatTorus 3)} (hv : IsSmoothField (v.1, v.2.2))
    (ho : ∫ y, ⟪p, v.2.2 y⟫ ∂haar 3 = 0) {f : FlatTorus 3 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hHf : lineDerivative μ p v = gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus
      (torusFrame 0) (constantPoint p) f) :
    ∃ h : FlatTorus 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧ v =
      gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
        (constantPoint p) h := by
  rw [gaugeDirection_constantPoint] at hHf
  set δ : ℝ := ∫ z, ⟪p, spinorLinearisation μ p v z⟫ ∂haar 3 with hδ
  have c1 : ∀ y k, frameDeriv torusFrame (k + 1) (fun z => v.1 z (k + 2)) y -
      frameDeriv torusFrame (k + 2) (fun z => v.1 z (k + 1)) y + (∫ z, v.1 z k ∂haar 3) / 2 =
      -2 * frameDeriv torusFrame k f y := fun y k => by
    rw [← lineDerivative_fst hv μ p y k, hHf]
  have c2 : v.2.1 = 0 := by
    have h := lineDerivative_radius hv μ σ hp hσ ho
    rw [hHf] at h
    have hne : μ * σ ≠ 0 := mul_ne_zero hμ0 fun h0 => by simp [h0] at hσ2
    simpa [hne] using h.symm
  have c3 : ∀ y, spinorLinearisation μ p v y - δ • p - (μ * σ) • v.2.2 y =
      f y • -(p * unitI) := fun y => by
    rw [← lineDerivative_spinor hv μ σ hp hσ ho y, hHf]
  have hb : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun q => v.1 q j := contMDiff_pi_space.1 hv.1
  have hint : ∀ g : FlatTorus 3 → ℝ, Continuous g → Integrable g (haar 3) := fun g hg =>
    (memLp_haar_of_continuous hg 1).integrable le_rfl
  have hmean : ∀ k, ∫ z, v.1 z k ∂haar 3 = 0 := by
    intro k
    have hc : ∀ i j, Integrable (fun y => frameDeriv torusFrame i (fun z => v.1 z j) y) (haar 3) :=
      fun i j => hint _ (contMDiff_frameDeriv_torusFrame (hb j) i).continuous
    have h := congrArg (fun g => ∫ y, g y ∂haar 3) (funext fun y => c1 y k)
    simp only [integral_add ((hc _ _).sub' (hc _ _)) (integrable_const _),
      integral_sub (hc _ _) (hc _ _), integral_frameDeriv_eq_zero (hb _),
      integral_const_mul, integral_frameDeriv_eq_zero hf, integral_const, probReal_univ] at h
    simpa using h
  have hlap : ∀ q, ∑ k, frameDeriv torusFrame k (frameDeriv torusFrame k f) q = 0 := by
    intro q
    have e : ∀ k, frameDeriv torusFrame k (frameDeriv torusFrame k f) q =
        -(1 / 2) *
          (frameDeriv torusFrame k (frameDeriv torusFrame (k + 1) fun z => v.1 z (k + 2)) q -
            frameDeriv torusFrame k (frameDeriv torusFrame (k + 2) fun z => v.1 z (k + 1)) q) := by
      intro k
      have e0 : frameDeriv torusFrame k f = fun y =>
          (-(1 / 2) : ℝ) * frameDeriv torusFrame (k + 1) (fun z => v.1 z (k + 2)) y +
            (1 / 2 : ℝ) * frameDeriv torusFrame (k + 2) (fun z => v.1 z (k + 1)) y := by
        funext y
        have := c1 y k
        rw [hmean] at this
        linarith
      have d1 : ∀ i j, MDifferentiableAt (𝓡 3) 𝓘(ℝ)
          (frameDeriv torusFrame i fun z => v.1 z j) q := fun i j =>
        (contMDiff_frameDeriv_torusFrame (hb j) i).mdifferentiableAt (by simp)
      rw [e0, frameDeriv_fun_add (e := torusFrame) (i := k)
        (f := fun y => (-(1 / 2) : ℝ) * frameDeriv torusFrame (k + 1) (fun z => v.1 z (k + 2)) y)
        (g := fun y => (1 / 2 : ℝ) * frameDeriv torusFrame (k + 2) (fun z => v.1 z (k + 1)) y)
        (mdifferentiableAt_const.mul (d1 _ _)) (mdifferentiableAt_const.mul (d1 _ _)),
        frameDeriv_fun_mul torusFrame k mdifferentiableAt_const (d1 _ _),
        frameDeriv_fun_mul torusFrame k mdifferentiableAt_const (d1 _ _),
        frameDeriv_fun_const, frameDeriv_fun_const]
      ring
    have hcomm : ∀ i j l, frameDeriv torusFrame i (frameDeriv torusFrame j fun z => v.1 z l) q =
        frameDeriv torusFrame j (frameDeriv torusFrame i fun z => v.1 z l) q := fun i j l =>
      frameDeriv_torusFrame_comm (contDiff_comp_proj_of_contMDiff (hb l)) i j q
    simp only [e, Fin.sum_univ_three, Fin.reduceAdd, hcomm 1 0, hcomm 2 0, hcomm 2 1]
    ring
  have hdf : ∀ k q, frameDeriv torusFrame k f q = 0 :=
    frameDeriv_eq_zero_of_laplace_eq_zero hf hlap
  have hcurl : ∀ i j q, frameDeriv torusFrame i (fun z => v.1 z j) q =
      frameDeriv torusFrame j (fun z => v.1 z i) q := by
    intro i j q
    have h0 := c1 q 0
    have h1 := c1 q 1
    have h2 := c1 q 2
    simp only [hmean, hdf, Fin.reduceAdd] at h0 h1 h2
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith
  obtain ⟨h, hh, hhb⟩ := exists_frameDeriv_eq (b := fun q j => -(1 / 2) * v.1 q j)
    (fun j => contMDiff_const.mul (hb j))
    (fun i j q => by
      rw [frameDeriv_fun_mul torusFrame i mdifferentiableAt_const
          ((hb j).mdifferentiableAt (by simp)),
        frameDeriv_fun_mul torusFrame j mdifferentiableAt_const
          ((hb i).mdifferentiableAt (by simp)),
        frameDeriv_fun_const, frameDeriv_fun_const, hcurl i j q]
      ring)
    (fun j => by rw [integral_const_mul, hmean, mul_zero])
  set q₁ : ℍ[ℝ] := -(p * unitI) with hq₁
  set η' : FlatTorus 3 → ℍ[ℝ] := fun y => v.2.2 y - h y • q₁ with hη'def
  have hhq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => h y • q₁ := hh.smul contMDiff_const
  have hη' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η' := ContMDiff.sub hv.2 hhq
  have hd' : ∀ i y, frameDeriv torusFrame i v.2.2 y =
      frameDeriv torusFrame i η' y + frameDeriv torusFrame i h y • q₁ := fun i y => by
    have e : v.2.2 = fun y => η' y + h y • q₁ := by
      funext y
      simp [hη'def]
    have hc : frameDeriv torusFrame i (fun y => h y • q₁) y = frameDeriv torusFrame i h y • q₁ :=
      frameDeriv_clm_apply torusFrame i
        ((ContinuousLinearMap.id ℝ ℝ).smulRight q₁) (hh.mdifferentiableAt (by simp))
    conv_lhs => rw [e]
    rw [frameDeriv_fun_add (e := torusFrame) (i := i) (f := η') (g := fun y => h y • q₁)
      (hη'.mdifferentiableAt (by simp)) (hhq.mdifferentiableAt (by simp)), hc]
  have hI2 : unitI * q₁ * unitI = σ • q₁ := by
    calc unitI * q₁ * unitI = -(unitI * p * unitI * unitI) := by simp [hq₁, mul_assoc]
      _ = σ • q₁ := by simp [hq₁, hσ]
  have hexpr : ∀ y, -(∑ i, imQ (Pi.single i 1) * frameDeriv torusFrame i η' y) +
      μ • (unitI * η' y * unitI - σ • η' y) = δ • p + f y • q₁ := by
    intro y
    have hvb : imQ (v.1 y) = ∑ i, (-2 * frameDeriv torusFrame i h y) • imQ (Pi.single i 1) := by
      ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK, hhb]
    have hv2 : v.2.2 y = η' y + h y • q₁ := by simp [hη'def]
    have e : spinorLinearisation μ p v y - (μ * σ) • v.2.2 y =
        -(∑ i, imQ (Pi.single i 1) * frameDeriv torusFrame i η' y) +
          μ • (unitI * η' y * unitI - σ • η' y) := by
      simp only [spinorLinearisation, hvb, hv2, hd', Fin.sum_univ_three, mul_add, add_mul,
        smul_mul_assoc, mul_smul_comm, hI2]
      simp only [hq₁, mul_neg, mul_assoc]
      module
    rw [← e, ← c3 y]
    abel
  -- the mean
  set m : ℍ[ℝ] := ∫ y, η' y ∂haar 3 with hm
  have hη'i : Integrable η' (haar 3) :=
    (memLp_haar_of_continuous hη'.continuous 1).integrable le_rfl
  set T : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ] unitI).comp ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip unitI) -
      σ • ContinuousLinearMap.id ℝ ℍ[ℝ] with hT'
  have hTapp : ∀ x, T x = unitI * x * unitI - σ • x := fun x => by
    simp [hT', mul_assoc]
  have hDint : ∫ y, ∑ i, imQ (Pi.single i 1) * frameDeriv torusFrame i η' y ∂haar 3 = 0 := by
    have hi : ∀ i : Fin 3, Integrable
        (fun y => imQ (Pi.single i 1) * frameDeriv torusFrame i η' y) (haar 3) := fun i =>
      (memLp_haar_of_continuous (continuous_const.mul
        (contMDiff_frameDeriv_torusFrame hη' i).continuous) 1).integrable le_rfl
    rw [integral_finsetSum _ fun i _ => hi i]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine ((ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single i 1))).integral_comp_comm
      ((memLp_haar_of_continuous (contMDiff_frameDeriv_torusFrame hη' i).continuous
        1).integrable le_rfl)).trans ?_
    rw [integral_frameDeriv_eq_zero hη', map_zero]
  have hmeq : μ • T m = δ • p + (∫ y, f y ∂haar 3) • q₁ := by
    have hs : Integrable (fun y => ∑ i, imQ (Pi.single i 1) * frameDeriv torusFrame i η' y)
        (haar 3) := (memLp_haar_of_continuous
          (continuous_sum_imQ_mul_frameDeriv hη') 1).integrable le_rfl
    have h := congrArg (fun g => ∫ y, g y ∂haar 3) (funext hexpr)
    simp only [← hTapp] at h
    rw [integral_add hs.fun_neg ((T.integrable_comp hη'i).fun_smul μ), integral_neg, hDint,
      neg_zero, zero_add, integral_smul, T.integral_comp_comm hη'i,
      integral_add (integrable_const _) ((hint f hf.continuous).smul_const q₁), integral_const,
      probReal_univ, one_smul, integral_smul_const] at h
    exact h
  have hTp : T p = 0 := by rw [hTapp, hσ, sub_self]
  have hTq : T q₁ = 0 := by rw [hTapp, hI2, sub_self]
  have hTT : ∀ x, T (T x) = (-2 * σ) • T x := fun x => by
    have h4 : unitI * (unitI * x * unitI) * unitI = x := by
      rw [show unitI * (unitI * x * unitI) * unitI = unitI * unitI * x * (unitI * unitI) by
        simp [mul_assoc], unitI_mul_unitI]
      simp
    simp only [hTapp, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h4]
    rw [smul_sub, smul_sub, smul_smul, smul_smul]
    rw [show (-2 * σ) * σ = -2 by rw [mul_assoc, ← sq, hσ2, mul_one], show σ * σ = 1 by
      rw [← sq, hσ2]]
    module
  have hTm : T m = 0 := by
    have h := congrArg T hmeq
    rw [map_smul, hTT, map_add, map_smul, map_smul, hTp, hTq, smul_zero, smul_zero, add_zero,
      smul_smul, smul_eq_zero] at h
    exact h.resolve_left (mul_ne_zero hμ0 (mul_ne_zero (by norm_num) fun h0 => by
      simp [h0] at hσ2))
  have hzero : δ • p + (∫ y, f y ∂haar 3) • q₁ = 0 := by rw [← hmeq, hTm, smul_zero]
  have hf0 : ∀ y, f y = ∫ z, f z ∂haar 3 := fun y => by
    have e : (fun z => f z) = fun _ => f y :=
      funext fun z => eq_const_of_frameDeriv_eq_zero hf hdf z y
    rw [e, integral_const, probReal_univ, one_smul]
  set ζ : FlatTorus 3 → ℍ[ℝ] := fun y => η' y - m with hζdef
  have hζ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ζ := hη'.sub contMDiff_const
  have hζ0 : ∀ y, ζ y = 0 := by
    refine eq_zero_of_dirac_eq hζ hμ hσ2 ?_ fun y => ?_
    · rw [hζdef, integral_sub hη'i (integrable_const _), integral_const, probReal_univ, one_smul,
        sub_self]
    · have hd : ∀ i, frameDeriv torusFrame i ζ y = frameDeriv torusFrame i η' y := fun i => by
        have e : ζ = fun z => η' z + -m := funext fun z => sub_eq_add_neg _ _
        rw [e, frameDeriv_fun_add (e := torusFrame) (i := i) (f := η') (g := fun _ => -m)
          (hη'.mdifferentiableAt (by simp)) mdifferentiableAt_const, frameDeriv_fun_const,
          add_zero]
      have hy := hexpr y
      rw [hf0 y, hzero, neg_add_eq_zero] at hy
      simp only [hζdef] at hd ⊢
      simp only [hd, ← hTapp, map_sub, hTm, sub_zero] at hy ⊢
      exact hy
  obtain ⟨α, β, hab⟩ := hspan m (sub_eq_zero.1 ((hTapp m).symm.trans hTm))
  have hη : ∀ y, v.2.2 y = α • p + (β + h y) • q₁ := fun y => by
    have h1 : η' y = m := sub_eq_zero.1 (hζ0 y)
    rw [← sub_add_cancel (v.2.2 y) (h y • q₁)]
    simp only [hη'def] at h1
    rw [h1, hab, add_smul, add_assoc]
  have hpp : ⟪p, q₁⟫ = (0 : ℝ) := by
    simp [hq₁, Quaternion.inner_def, unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  have hα : α = 0 := by
    simp only [hη, inner_add_right, inner_smul_right, hpp, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, hp, one_pow, mul_one, integral_const, probReal_univ,
      one_smul] at ho
    exact ho
  refine ⟨fun y => β + h y, contMDiff_const.add hh, ?_⟩
  rw [gaugeDirection_constantPoint]
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext c2 (funext fun y => ?_))
  · show v.1 y k = -2 * frameDeriv torusFrame k (fun z => β + h z) y
    rw [frameDeriv_fun_add (e := torusFrame) (i := k) (f := fun _ => β) (g := h)
      mdifferentiableAt_const (hh.mdifferentiableAt (by simp)), frameDeriv_fun_const, hhb]
    ring
  · show v.2.2 y = _
    rw [hη, hα, zero_smul, zero_add]

/-- The gradient `torusPerturbation μ` with `μ` times the spinor added.  It gives the constant
spinor `1` the eigenvalue zero. -/
def normalPerturbation (μ : ℝ) (x : Field (FlatTorus 3)) : Field (FlatTorus 3) :=
  torusPerturbation μ x + massPerturbation μ x

/-- The added term adds a multiple of the spinor to the perturbed Dirac operator. -/
theorem spinorGradient_normalPerturbation (μ : ℝ) (c : BlownUp (FlatTorus 3)) (y : FlatTorus 3) :
    spinorGradient isLocalFrameOn_torus (torusFrame 0) (normalPerturbation μ) c y =
      spinorGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) c y +
        μ • c.spinor y := by
  have h : blownPerturbation (normalPerturbation μ) c y =
      μ • (unitI * c.spinor y * unitI) + μ • c.spinor y := by
    unfold blownPerturbation
    split_ifs with h
    · simp [normalPerturbation, torusPerturbation, massPerturbation, BlownUp.blowDown, smul_smul,
        mul_comm μ, h]
    · have e : (fun s : ℝ => (normalPerturbation μ (c.form, s • c.spinor)).2 y) =
          fun s => s • (μ • (unitI * c.spinor y * unitI) + μ • c.spinor y) := by
        funext s
        simp [normalPerturbation, torusPerturbation, massPerturbation, smul_comm μ s]
      rw [e]
      exact ((hasDerivAt_id (0 : ℝ)).smul_const _).deriv.trans (one_smul _ _)
  simp only [spinorGradient, blownPerturbation_torus, h, add_assoc]

/-- The vector field at the constant spinor `1` at each distance from the boundary. -/
theorem blownGradient_normalPerturbation_one (μ s : ℝ) :
    blownGradient isLocalFrameOn_torus (torusFrame 0) (normalPerturbation μ) ⟨0, s, fun _ => 1⟩ =
      (fun _ => Pi.single 0 (-s ^ 2), 0, 0) := by
  have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by ext <;> simp [imQ]
  have hD (y : FlatTorus 3) : spinorGradient isLocalFrameOn_torus (torusFrame 0)
      (normalPerturbation μ) ⟨0, s, fun _ => 1⟩ y = 0 := by
    rw [spinorGradient_normalPerturbation]
    simp [spinorGradient, blownPerturbation_torus, diracOperator_torus, frameDeriv_fun_const, h0,
      unitI_mul_unitI]
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · fin_cases k <;>
    simp [blownGradient, gradient, starCurvature_torus, BlownUp.blowDown, quadratic, spinorInner,
      clifford, spinorSMul, normalPerturbation, torusPerturbation, massPerturbation,
      frameDeriv_fun_const, direction_torus, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  · simp [blownGradient, rate, hD]
  · simp [blownGradient, rate, hD]

/-- **Along the boundary** the added term does not change the derivative at the spinor `1`. -/
theorem deriv_blownGradient_normalPerturbation (μ : ℝ) {v : Tangent (FlatTorus 3)}
    (hv : IsSmoothField (v.1, v.2.2)) (ho : ∫ y, ⟪1, v.2.2 y⟫ ∂haar 3 = 0) (h0 : v.2.1 = 0) :
    ((fun y k => deriv (fun s : ℝ => (blownGradient isLocalFrameOn_torus (torusFrame 0)
        (normalPerturbation μ) (linePoint 1 v s)).1 y k) 0,
      deriv (fun s : ℝ => (blownGradient isLocalFrameOn_torus (torusFrame 0)
        (normalPerturbation μ) (linePoint 1 v s)).2.1) 0,
      fun y => deriv (fun s : ℝ => (blownGradient isLocalFrameOn_torus (torusFrame 0)
        (normalPerturbation μ) (linePoint 1 v s)).2.2 y) 0) : Tangent (FlatTorus 3)) =
      lineDerivative μ 1 v := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · simp only [lineDerivative, blownGradient, gradient, normalPerturbation, massPerturbation,
      Prod.fst_add, add_zero]
  · simp only [lineDerivative, blownGradient, linePoint, constantPoint, BlownUp.radius_mk, h0,
      mul_zero, add_zero]
  · have h1 : unitI * 1 * unitI = (-1 : ℝ) • (1 : ℍ[ℝ]) := by simp [unitI_mul_unitI]
    have hint : ∀ g : FlatTorus 3 → ℝ, Continuous g → Integrable g (haar 3) := fun g hg =>
      (memLp_haar_of_continuous hg 1).integrable le_rfl
    have hη : Continuous v.2.2 := hv.2.continuous
    have hA := continuous_spinorLinearisation hv μ 1
    have hB := continuous_spinorSecondOrder hv
    have hr (s : ℝ) : rate isLocalFrameOn_torus (torusFrame 0) (normalPerturbation μ)
        (linePoint 1 v s) = rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
          (linePoint 1 v s) + μ * (1 + s ^ 2 * ∫ y, ‖v.2.2 y‖ ^ 2 ∂haar 3) := by
      have e (y : FlatTorus 3) : ⟪1 + s • v.2.2 y, 1 + s • v.2.2 y⟫ =
          1 + 2 * s * ⟪1, v.2.2 y⟫ + s ^ 2 * ‖v.2.2 y‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq, norm_add_sq_real, inner_smul_right, norm_smul, norm_one,
          mul_pow, Real.norm_eq_abs, sq_abs]
        ring
      have hφ : (linePoint 1 v s).spinor = fun y => 1 + s • v.2.2 y := rfl
      simp only [rate, spinorGradient_normalPerturbation, inner_add_right, inner_smul_right,
        frameVolume_torusFrame_eq_haar]
      rw [integral_add (hint _ ?_) (hint _ ?_), integral_const_mul]
      · congr 2
        simp only [hφ, e]
        rw [integral_add (hint _ (by fun_prop)) (hint _ (by fun_prop)),
          integral_add (integrable_const _) (hint _ (by fun_prop)), integral_const_mul,
          integral_const_mul, ho]
        simp
      · simp only [hφ, spinorGradient_move hv μ (-1) h1]
        fun_prop
      · simp only [hφ]
        fun_prop
    have e : (fun s : ℝ => (blownGradient isLocalFrameOn_torus (torusFrame 0)
        (normalPerturbation μ) (linePoint 1 v s)).2.2 y) = fun s =>
          (blownGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
            (linePoint 1 v s)).2.2 y -
              (μ * (s ^ 2 * ∫ y, ‖v.2.2 y‖ ^ 2 ∂haar 3)) • (1 + s • v.2.2 y) := by
      funext s
      simp only [blownGradient, spinorGradient_normalPerturbation, hr]
      rw [show (linePoint 1 v s).spinor y = 1 + s • v.2.2 y from rfl]
      module
    have hG : HasDerivAt (fun s : ℝ => (μ * (s ^ 2 * ∫ y, ‖v.2.2 y‖ ^ 2 ∂haar 3)) •
        (1 + s • v.2.2 y)) 0 0 := by
      have h := ((((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const
        (∫ y, ‖v.2.2 y‖ ^ 2 ∂haar 3)).const_mul μ).fun_smul
          (((hasDerivAt_id (0 : ℝ)).smul_const (v.2.2 y)).const_add 1)
      simpa using h
    show deriv _ 0 = deriv _ 0
    rw [e]
    by_cases hF : DifferentiableAt ℝ (fun s : ℝ => (blownGradient isLocalFrameOn_torus
        (torusFrame 0) (torusPerturbation μ) (linePoint 1 v s)).2.2 y) 0
    · rw [deriv_fun_sub hF hG.differentiableAt, hG.deriv, sub_zero]
    · rw [deriv_zero_of_not_differentiableAt hF, deriv_zero_of_not_differentiableAt fun h =>
        hF (by simpa using h.fun_add hG.differentiableAt)]

end MonopoleFloer
