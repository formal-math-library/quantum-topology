import Canon.Models.CircleEmbedding.StepThree
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace KnotEmbedding

open Function Set Real Topology Manifold Complex
open scoped ContDiff Manifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "E¹" => EuclideanSpace ℝ (Fin 1)
local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-- The first two coordinates of a point of `ℝ³`, as a complex number. -/
noncomputable def planePart (p : ℝ³) : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * I

/-- The real and imaginary parts of the plane part. -/
theorem planePart_re_im (p : ℝ³) : (planePart p).re = p 0 ∧ (planePart p).im = p 1 := by
  simp [planePart]

/-- The plane part is smooth. -/
theorem contDiff_planePart : ContDiff ℝ ∞ planePart := by
  have h0 : ContDiff ℝ ∞ fun p : ℝ³ => p 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ ∞ fun p : ℝ³ => p 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  exact (ofRealCLM.contDiff.comp h0).add ((ofRealCLM.contDiff.comp h1).mul contDiff_const)

/-- The argument is smooth (over `ℝ`) on the slit plane. -/
theorem contDiffAt_arg {z : ℂ} (hz : z ∈ slitPlane) : ContDiffAt ℝ ∞ arg z := by
  have h := ((contDiffAt_log hz (n := ∞)).restrict_scalars ℝ)
  have e : arg = fun w => (log w).im := funext fun w => (log_im w).symm
  rw [e]
  exact imCLM.contDiff.contDiffAt.comp z h

/-- The angle chart of `S¹` off `-1`: `z ↦ arg z`, inverse `u ↦ e^{iu}`. -/
noncomputable def angleChart : OpenPartialHomeomorph Circle E¹ where
  toFun w := !₂[arg (w : ℂ)]
  invFun u := Circle.exp (u 0)
  source := {w | (w : ℂ) ∈ slitPlane}
  target := {u | u 0 ∈ Ioo (-π) π}
  map_source' w hw := by
    have := (mem_slitPlane_iff_arg.1 hw).1
    show (!₂[arg (w : ℂ)] : E¹) 0 ∈ Ioo (-π) π
    simp only [Matrix.cons_val_zero]
    exact ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) this⟩
  map_target' u hu := by
    have hu' : u 0 ∈ Ioo (-π) π := hu
    refine mem_slitPlane_iff_arg.2 ⟨?_, Circle.coe_ne_zero _⟩
    rw [Circle.arg_exp hu'.1 hu'.2.le]
    exact hu'.2.ne
  left_inv' w _ := by
    simp only [Matrix.cons_val_zero]
    exact Circle.exp_arg w
  right_inv' u hu := by
    have hu' : u 0 ∈ Ioo (-π) π := hu
    ext i
    fin_cases i
    simpa using Circle.arg_exp hu'.1 hu'.2.le
  open_source := isOpen_slitPlane.preimage continuous_subtype_val
  open_target := isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  continuousOn_toFun := by
    intro w hw
    refine ContinuousAt.continuousWithinAt ?_
    have ha : ContinuousAt (fun w : Circle => arg (w : ℂ)) w :=
      (continuousAt_arg hw).comp continuous_subtype_val.continuousAt
    exact (by fun_prop : Continuous fun a : ℝ => !₂[a]).continuousAt.comp ha
  continuousOn_invFun := (Circle.exp.continuous.comp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).continuousOn

/-- The coordinates of `ℝ³` are smooth. -/
theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun p : ℝ³ => p i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- The angle chart is smooth on its source. -/
theorem contMDiffOn_angleChart :
    ContMDiffOn (𝓡 1) (𝓡 1) ∞ angleChart angleChart.source := by
  have := finrank_real_complex_fact'
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := contMDiff_coe_sphere
  have ha : ContDiffOn ℝ ∞ (fun z : ℂ => (!₂[arg z] : E¹)) slitPlane := by
    refine contDiffOn_euclidean.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    exact fun z hz => (contDiffAt_arg hz).contDiffWithinAt
  exact ha.contMDiffOn.comp hc.contMDiffOn fun w hw => hw

/-- The inverse of the angle chart, `u ↦ e^{iu}`, is smooth. -/
theorem contMDiffOn_angleChart_symm :
    ContMDiffOn (𝓡 1) (𝓡 1) ∞ angleChart.symm angleChart.target :=
  (contMDiff_circleExp.comp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff).contMDiffOn

/-- The angle chart lies in the maximal atlas of `S¹`. -/
theorem angleChart_mem_maximalAtlas : angleChart ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle :=
  angleChart.mem_maximalAtlas_of_contMDiffOn contMDiffOn_angleChart contMDiffOn_angleChart_symm

/-- The cylinder coordinates `(x, y, h) ↦ (arg (x + iy), |x + iy| - 1, h)`. -/
noncomputable def cylFun (p : ℝ³) : ℝ³ := !₂[arg (planePart p), ‖planePart p‖ - 1, p 2]

/-- The inverse cylinder coordinates `(θ, s, h) ↦ ((1 + s) cos θ, (1 + s) sin θ, h)`. -/
noncomputable def cylInv (q : ℝ³) : ℝ³ :=
  !₂[(1 + q 1) * Real.cos (q 0), (1 + q 1) * Real.sin (q 0), q 2]

/-- The plane part of the inverse cylinder coordinates. -/
theorem planePart_cylInv (q : ℝ³) :
    planePart (cylInv q) = ((1 + q 1 : ℝ) : ℂ) * (Complex.cos (q 0) + Complex.sin (q 0) * I) := by
  apply Complex.ext <;> simp [planePart, cylInv, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- On the target, the inverse cylinder coordinates have argument `θ` and modulus `1 + s`. -/
theorem arg_norm_planePart_cylInv {q : ℝ³} (hq : q 0 ∈ Ioo (-π) π ∧ -1 < q 1) :
    arg (planePart (cylInv q)) = q 0 ∧ ‖planePart (cylInv q)‖ = 1 + q 1 := by
  have hr : 0 < 1 + q 1 := by linarith [hq.2]
  rw [planePart_cylInv]
  refine ⟨?_, ?_⟩
  · rw [arg_real_mul _ hr, arg_cos_add_sin_mul_I ⟨hq.1.1, hq.1.2.le⟩]
  · rw [norm_mul, norm_cos_add_sin_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- The cylinder coordinates are smooth off the closed half-plane `y = 0, x ≤ 0`. -/
theorem contDiffOn_cylFun : ContDiffOn ℝ ∞ cylFun {p | planePart p ∈ slitPlane} := by
  refine contDiffOn_euclidean.2 fun i => ?_
  fin_cases i <;>
    simp only [cylFun, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact fun p hp => ((contDiffAt_arg hp).comp p contDiff_planePart.contDiffAt).contDiffWithinAt
  · exact fun p hp => (((contDiffAt_norm ℝ (slitPlane_ne_zero hp)).comp p
      contDiff_planePart.contDiffAt).sub contDiffAt_const).contDiffWithinAt
  · exact (contDiff_coord 2).contDiffOn

/-- The inverse cylinder coordinates are smooth. -/
theorem contDiff_cylInv : ContDiff ℝ ∞ cylInv := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;>
    simp only [cylInv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact (contDiff_const.add (contDiff_coord 1)).mul (Real.contDiff_cos.comp (contDiff_coord 0))
  · exact (contDiff_const.add (contDiff_coord 1)).mul (Real.contDiff_sin.comp (contDiff_coord 0))
  · exact contDiff_coord 2

/-- The cylinder chart of `ℝ³`. -/
noncomputable def cylChart : OpenPartialHomeomorph ℝ³ ℝ³ where
  toFun := cylFun
  invFun := cylInv
  source := {p | planePart p ∈ slitPlane}
  target := {q | q 0 ∈ Ioo (-π) π ∧ -1 < q 1}
  map_source' p hp := by
    have h1 := (mem_slitPlane_iff_arg.1 hp).1
    have h2 := norm_pos_iff.2 (slitPlane_ne_zero hp)
    show cylFun p 0 ∈ Ioo (-π) π ∧ -1 < cylFun p 1
    simp only [cylFun, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) h1⟩, by linarith⟩
  map_target' q hq := by
    have h := arg_norm_planePart_cylInv hq
    refine mem_slitPlane_iff_arg.2 ⟨h.1 ▸ hq.1.2.ne, fun h0 => ?_⟩
    have := h.2
    rw [h0, norm_zero] at this
    linarith [hq.2]
  left_inv' p hp := by
    have hre := norm_mul_cos_arg (planePart p)
    have him := norm_mul_sin_arg (planePart p)
    rw [(planePart_re_im p).1] at hre
    rw [(planePart_re_im p).2] at him
    ext i
    fin_cases i <;> simp [cylInv, cylFun, hre, him]
  right_inv' q hq := by
    have h := arg_norm_planePart_cylInv hq
    ext i
    fin_cases i
    · exact h.1
    · show ‖planePart (cylInv q)‖ - 1 = q 1
      rw [h.2]
      ring
    · simp [cylFun, cylInv]
  open_source := isOpen_slitPlane.preimage contDiff_planePart.continuous
  open_target := (isOpen_Ioo.preimage (contDiff_coord 0).continuous).inter
    (isOpen_Ioi.preimage (contDiff_coord 1).continuous)
  continuousOn_toFun := contDiffOn_cylFun.continuousOn
  continuousOn_invFun := contDiff_cylInv.continuous.continuousOn

/-- The cylinder chart lies in the maximal atlas of `ℝ³`. -/
theorem cylChart_mem_maximalAtlas : cylChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ³) ∞ ℝ³ :=
  cylChart.mem_maximalAtlas_of_contMDiffOn contDiffOn_cylFun.contMDiffOn
    contDiff_cylInv.contMDiff.contMDiffOn

/-- The splitting `ℝ¹ × ℝ² ≃ ℝ³`, `(u, v) ↦ (u₀, v₀, v₁)`, as a linear equivalence. -/
noncomputable def splitLinear : (E¹ × E²) ≃ₗ[ℝ] ℝ³ where
  toFun x := !₂[x.1 0, x.2 0, x.2 1]
  invFun q := (!₂[q 0], !₂[q 1, q 2])
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp
  right_inv q := by ext i; fin_cases i <;> simp

/-- The splitting `ℝ¹ × ℝ² ≃ ℝ³`, as a continuous linear equivalence. -/
noncomputable def splitEquiv : (E¹ × E²) ≃L[ℝ] ℝ³ := splitLinear.toContinuousLinearEquiv

/-- The plane part of the plane circle at `z` is `z`. -/
theorem planePart_planeCircle (z : Circle) : planePart (planeCircle z) = z := by
  apply Complex.ext <;> simp [planePart, planeCircle]

/-- In cylinder coordinates the plane circle at `e^{iu}`, `u ∈ (-π, π)`, is `(u, 0, 0)`. -/
theorem cylFun_planeCircle_exp {u : E¹} (hu : u 0 ∈ Ioo (-π) π) :
    cylFun (planeCircle (Circle.exp (u 0))) = splitLinear (u, 0) := by
  rw [cylFun, planePart_planeCircle, Circle.arg_exp hu.1 hu.2.le, Circle.norm_coe, sub_self]
  ext i
  fin_cases i <;> simp [splitLinear, planeCircle]

/-- The plane circle is a smooth immersion, with complement `ℝ²`, at every point off `-1`. -/
theorem isImmersionAt_planeCircle {z : Circle} (hz : (z : ℂ) ∈ slitPlane) :
    IsImmersionAtOfComplement E² (𝓡 1) 𝓘(ℝ, ℝ³) ∞ planeCircle z := by
  have hcont : Continuous planeCircle := by
    unfold planeCircle
    fun_prop
  refine IsImmersionAtOfComplement.mk_of_continuousAt hcont.continuousAt splitEquiv angleChart
    cylChart hz ?_ angleChart_mem_maximalAtlas cylChart_mem_maximalAtlas ?_
  · show planePart (planeCircle z) ∈ slitPlane
    rwa [planePart_planeCircle]
  · intro u hu
    simp only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
      preimage_id_eq, id_eq] at hu
    have hu' : u 0 ∈ Ioo (-π) π := hu.1
    simp only [comp_apply, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq]
    show cylFun (planeCircle (Circle.exp (u 0))) = splitLinear (u, 0)
    exact cylFun_planeCircle_exp hu'

/-- The point of `ℝ³` with plane part `w` and height `h`. -/
noncomputable def planeVec (w : ℂ) (h : ℝ) : ℝ³ := !₂[w.re, w.im, h]

/-- The plane part of `planeVec w h` is `w`. -/
theorem planePart_planeVec (w : ℂ) (h : ℝ) : planePart (planeVec w h) = w := by
  apply Complex.ext <;> simp [planePart, planeVec]

/-- A point of `ℝ³` is rebuilt from its plane part and its height. -/
theorem planeVec_planePart (p : ℝ³) : planeVec (planePart p) (p 2) = p := by
  ext i
  fin_cases i <;> simp [planeVec, planePart]

/-- The turn of `ℝ³` about the vertical axis that multiplies the plane part by `c⁻¹`. -/
noncomputable def turn (c : Circle) (p : ℝ³) : ℝ³ :=
  planeVec (((c⁻¹ : Circle) : ℂ) * planePart p) (p 2)

/-- The turn by `c` is smooth. -/
theorem contDiff_turn (c : Circle) : ContDiff ℝ ∞ (turn c) := by
  have hw : ContDiff ℝ ∞ fun p : ℝ³ => ((c⁻¹ : Circle) : ℂ) * planePart p :=
    contDiff_const.mul contDiff_planePart
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;>
    simp only [turn, planeVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact reCLM.contDiff.comp hw
  · exact imCLM.contDiff.comp hw
  · exact contDiff_coord 2

/-- The turn by `c⁻¹` undoes the turn by `c`. -/
theorem turn_inv_turn (c : Circle) (p : ℝ³) : turn c⁻¹ (turn c p) = p := by
  have h2 : ∀ (w : ℂ) (h : ℝ), planeVec w h 2 = h := fun w h => by simp [planeVec]
  rw [turn, turn, planePart_planeVec, h2, inv_inv, ← mul_assoc, ← Circle.coe_mul,
    mul_inv_cancel, Circle.coe_one, one_mul, planeVec_planePart]

/-- The turn of `ℝ³` by `c`, as a homeomorphism. -/
noncomputable def turnHomeo (c : Circle) : ℝ³ ≃ₜ ℝ³ where
  toFun := turn c
  invFun := turn c⁻¹
  left_inv := turn_inv_turn c
  right_inv p := by simpa using turn_inv_turn c⁻¹ p
  continuous_toFun := (contDiff_turn c).continuous
  continuous_invFun := (contDiff_turn c⁻¹).continuous

/-- The turn by `c` carries the plane circle at `w` to the plane circle at `c⁻¹ w`. -/
theorem turn_planeCircle (c w : Circle) : turn c (planeCircle w) = planeCircle (c⁻¹ * w) := by
  have h2 : planeCircle w 2 = 0 := by simp [planeCircle]
  rw [turn, planePart_planeCircle, h2, ← Circle.coe_mul]
  rfl

/-- The angle chart turned by `c`: `w ↦ arg (c⁻¹ w)`. -/
noncomputable def angleChartAt (c : Circle) : OpenPartialHomeomorph Circle E¹ :=
  (Homeomorph.mulLeft c⁻¹).toOpenPartialHomeomorph.trans angleChart

/-- The cylinder chart turned by `c`. -/
noncomputable def cylChartAt (c : Circle) : OpenPartialHomeomorph ℝ³ ℝ³ :=
  (turnHomeo c).toOpenPartialHomeomorph.trans cylChart

/-- The turned angle chart lies in the maximal atlas of `S¹`. -/
theorem angleChartAt_mem_maximalAtlas (c : Circle) :
    angleChartAt c ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle := by
  refine (angleChartAt c).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · exact contMDiffOn_angleChart.comp contMDiff_mul_left.contMDiffOn fun w hw => by
      simpa [angleChartAt] using hw
  · refine contMDiff_mul_left.comp_contMDiffOn (contMDiffOn_angleChart_symm.mono fun u hu => ?_)
    simpa [angleChartAt] using hu

/-- The turned cylinder chart lies in the maximal atlas of `ℝ³`. -/
theorem cylChartAt_mem_maximalAtlas (c : Circle) :
    cylChartAt c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ³) ∞ ℝ³ := by
  refine (cylChartAt c).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · refine (contDiffOn_cylFun.comp (contDiff_turn c).contDiffOn fun p hp => ?_).contMDiffOn
    simp only [cylChartAt, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, univ_inter, mem_preimage] at hp
    exact hp
  · exact ((contDiff_turn c⁻¹).comp contDiff_cylInv).contDiffOn.contMDiffOn

/-- The plane circle is a smooth immersion, with complement `ℝ²`, at every point. -/
theorem isImmersionAt_planeCircle' (z : Circle) :
    IsImmersionAtOfComplement E² (𝓡 1) 𝓘(ℝ, ℝ³) ∞ planeCircle z := by
  have hcont : Continuous planeCircle := by
    unfold planeCircle
    fun_prop
  have h1 : ((z⁻¹ * z : Circle) : ℂ) ∈ slitPlane := by
    rw [inv_mul_cancel, Circle.coe_one]
    exact one_mem_slitPlane
  refine IsImmersionAtOfComplement.mk_of_continuousAt hcont.continuousAt splitEquiv
    (angleChartAt z) (cylChartAt z) ?_ ?_ (angleChartAt_mem_maximalAtlas z)
    (cylChartAt_mem_maximalAtlas z) ?_
  · exact ⟨trivial, h1⟩
  · refine ⟨trivial, ?_⟩
    show planePart (turn z (planeCircle z)) ∈ slitPlane
    rwa [turn_planeCircle, planePart_planeCircle]
  · intro u hu
    simp only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
      preimage_id_eq, id_eq, angleChartAt, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target, preimage_univ, inter_univ] at hu
    have hu' : u 0 ∈ Ioo (-π) π := hu.1
    show cylFun (turn z (planeCircle (z⁻¹⁻¹ * Circle.exp (u 0)))) = splitLinear (u, 0)
    rw [turn_planeCircle, inv_inv, inv_mul_cancel_left]
    exact cylFun_planeCircle_exp hu'

/-- The plane circle is injective. -/
theorem injective_planeCircle : Injective planeCircle := fun z w h => by
  have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
  simp only [planeCircle, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Circle.ext (Complex.ext h0 h1)

/-- The plane circle is a smooth embedding `S¹ → ℝ³`, unconditionally. -/
theorem isSmoothEmbedding_planeCircle : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℝ³) ∞ planeCircle := by
  have hcont : Continuous planeCircle := by
    unfold planeCircle
    fun_prop
  exact ⟨IsImmersionOfComplement.isImmersion (F := E²) isImmersionAt_planeCircle',
    (hcont.isClosedEmbedding injective_planeCircle).isEmbedding⟩

end KnotEmbedding
