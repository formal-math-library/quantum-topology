/-
Perturbations on the flat three-torus that leave a simple flow.
-/
import Canon.Lemmas.MonopoleFloer.FlatTorusModel
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.SeibergWitten.Dirac
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.SeibergWitten.DirectionHomotopy

/-!
# Perturbations with a prescribed flow of the mean one-form

For a field `u` without zeros on the flat three-torus and a map `f` of triples of numbers the
perturbation `meanPerturbation u f` leaves the gradient `(a - m + f m, T Φ)`, with `m` the mean of
`a`.  The unit eigenvectors of `T` are the complex multiples of the constant spinor `1`, so the
critical points lie over the zeros of `f`.  They are non-degenerate if the zeros of `f` are.

## Main definitions

* `MonopoleFloer.offLine`: the part of a spinor orthogonal to the complex line of `1`.
* `MonopoleFloer.lineField`: the map `T`.
* `MonopoleFloer.meanPerturbation`: the perturbation.
* `MonopoleFloer.saddleField`: a map `f` with two zeros, saddles joined by a flow line.

## Main results

* `MonopoleFloer.isCriticalPoint_mean_iff`: the critical points.
* `MonopoleFloer.hessian_mean`: the derivative of the vector field.
* `MonopoleFloer.isNondegenerate_mean`, `MonopoleFloer.isNondegenerate_saddle`: the critical points
  are non-degenerate.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten

noncomputable section

namespace MonopoleFloer

/-- The scalar product of two spinors on the flat three-torus. -/
def spinorPairing (φ ψ : FlatTorus 3 → ℍ[ℝ]) : ℝ := ∫ y, ⟪φ y, ψ y⟫ ∂haar 3

variable (u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x)

/-- The direction of `u` as an imaginary quaternion. -/
def axisSpinor : FlatTorus 3 → ℍ[ℝ] := fun y => imQ (direction isLocalFrameOn_torus u y)

/-- The part of a spinor orthogonal to the complex line of the constant spinor `1`. -/
def offLine (φ : FlatTorus 3 → ℍ[ℝ]) : FlatTorus 3 → ℍ[ℝ] :=
  φ - spinorPairing 1 φ • 1 - spinorPairing (axisSpinor u) φ • axisSpinor u

/-- The spinor `φ + ψ + (|ψ|² / |φ|²) ψ n`, with `ψ` the part of `φ` orthogonal to the complex line
of `1` and `n` the direction of `u`. -/
def lineField (φ : FlatTorus 3 → ℍ[ℝ]) : FlatTorus 3 → ℍ[ℝ] :=
  φ + offLine u φ + (spinorPairing (offLine u φ) (offLine u φ) / spinorPairing φ φ) •
    (offLine u φ * axisSpinor u)

/-- The perturbation that leaves the gradient `(a - m + f m, T Φ)`, with `m` the mean of `a` and
`T` the map `lineField`. -/
def meanPerturbation (f : (Fin 3 → ℝ) → Fin 3 → ℝ) : Field (FlatTorus 3) → Field (FlatTorus 3) :=
  fun x => (fun y => x.1 y - (∫ z, x.1 z ∂haar 3) + f (∫ z, x.1 z ∂haar 3), lineField u x.2) -
    gradient isLocalFrameOn_torus u 0 x

variable {u} {φ ψ χ : FlatTorus 3 → ℍ[ℝ]}

section Pairing

/-- The scalar product is symmetric. -/
theorem spinorPairing_comm (φ ψ : FlatTorus 3 → ℍ[ℝ]) :
    spinorPairing φ ψ = spinorPairing ψ φ := by
  simp only [spinorPairing, real_inner_comm]

/-- The scalar product is homogeneous. -/
theorem spinorPairing_smul (r : ℝ) : spinorPairing φ (r • ψ) = r * spinorPairing φ ψ := by
  simp only [spinorPairing, Pi.smul_apply, real_inner_smul_right, integral_const_mul]

/-- The square is homogeneous. -/
theorem spinorPairing_smul_smul (r : ℝ) :
    spinorPairing (r • φ) (r • φ) = r * r * spinorPairing φ φ := by
  rw [spinorPairing_smul, spinorPairing_comm, spinorPairing_smul, mul_assoc]

/-- The scalar product is additive. -/
theorem spinorPairing_add (hχ : Continuous χ) (hφ : Continuous φ) (hψ : Continuous ψ) :
    spinorPairing χ (φ + ψ) = spinorPairing χ φ + spinorPairing χ ψ := by
  simp only [spinorPairing, Pi.add_apply, inner_add_right]
  exact integral_add (integrable_of_continuous_torus (hχ.inner hφ))
    (integrable_of_continuous_torus (hχ.inner hψ))

/-- The scalar product is definite. -/
theorem eq_zero_of_spinorPairing_self (hφ : Continuous φ) (h : spinorPairing φ φ = 0) : φ = 0 :=
  funext fun y => inner_self_eq_zero.1 (eq_zero_of_integral_eq_zero (hφ.inner hφ)
    (fun _ => real_inner_self_nonneg) h y)

/-- Configurations have unit spinors. -/
theorem spinorPairing_self_of_isConfiguration {c : BlownUp (FlatTorus 3)}
    (hc : IsConfiguration (torusFrame (d := 3)) c) : spinorPairing c.spinor c.spinor = 1 := by
  have h := hc.2.2
  rw [frameVolume_torusFrame_eq_haar] at h
  simpa only [spinorPairing, real_inner_self_eq_norm_sq] using h

end Pairing

/-- Multiplication by `i`. -/
theorem spinorSMul_I_direction (y : FlatTorus 3) (p : ℍ[ℝ]) :
    spinorSMul (direction isLocalFrameOn_torus u y) Complex.I p = -(p * axisSpinor u y) := by
  simp [spinorSMul, axisSpinor]

/-- Multiplication by the axis is skew. -/
theorem inner_mul_axisSpinor (y : FlatTorus 3) (p q : ℍ[ℝ]) :
    ⟪p, q * axisSpinor u y⟫ = -⟪p * axisSpinor u y, q⟫ := by
  have h : star (axisSpinor u y) = -axisSpinor u y := by
    ext <;> simp [axisSpinor, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, h]
  simp only [neg_mul, mul_neg, Quaternion.re_neg, mul_assoc]

/-- Multiplication by the axis turns every spinor by a right angle. -/
theorem inner_self_mul_axisSpinor (y : FlatTorus 3) (p : ℍ[ℝ]) : ⟪p, p * axisSpinor u y⟫ = 0 := by
  have h := inner_mul_axisSpinor (u := u) y p p
  rw [real_inner_comm p] at h
  exact self_eq_neg.1 h

/-- The part is homogeneous. -/
theorem offLine_smul (r : ℝ) : offLine u (r • φ) = r • offLine u φ := by
  simp only [offLine, spinorPairing_smul]
  module

/-- The map of spinors is homogeneous. -/
theorem lineField_smul (r : ℝ) : lineField u (r • φ) = r • lineField u φ := by
  simp only [lineField, offLine_smul, spinorPairing_smul_smul, smul_mul_assoc]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [mul_div_mul_left _ _ (mul_ne_zero hr hr)]
    module

/-- The Dirac operator is homogeneous. -/
theorem diracOperator_smul_of_contMDiff (a : FlatTorus 3 → Fin 3 → ℝ)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (r : ℝ) (y : FlatTorus 3) :
    diracOperator isLocalFrameOn_torus u a (r • φ) y =
      r • diracOperator isLocalFrameOn_torus u a φ y := by
  have h (i : Fin 3) : frameDeriv torusFrame i (r • φ) y = r • frameDeriv torusFrame i φ y :=
    frameDeriv_clm_apply torusFrame i (r • ContinuousLinearMap.id ℝ ℍ[ℝ])
      (hφ.mdifferentiableAt (by simp))
  simp only [diracOperator, h, smul_neg]
  exact congrArg Neg.neg (dirac_smul isLocalFrameOn_torus u y (a y) r (φ y) _)

variable {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {c : BlownUp (FlatTorus 3)}

/-- The spinor of the vector field. -/
theorem spinorGradient_mean (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) :
    spinorGradient isLocalFrameOn_torus u (meanPerturbation u f) c = lineField u c.spinor := by
  funext y
  have h (r : ℝ) : (meanPerturbation u f (c.form, r • c.spinor)).2 y =
      r • (lineField u c.spinor y - diracOperator isLocalFrameOn_torus u c.form c.spinor y) := by
    simp only [meanPerturbation, gradient, Prod.snd_sub, Pi.sub_apply, Pi.zero_apply,
      Prod.snd_zero, add_zero, lineField_smul, diracOperator_smul_of_contMDiff c.form hφ,
      Pi.smul_apply, smul_sub]
  have hb : blownPerturbation (meanPerturbation u f) c y = lineField u c.spinor y -
      diracOperator isLocalFrameOn_torus u c.form c.spinor y := by
    unfold blownPerturbation
    split_ifs with h0
    · rw [BlownUp.blowDown, h, inv_smul_smul₀ h0]
    · simp only [h]
      exact ((hasDerivAt_id (0 : ℝ)).smul_const _).deriv.trans (one_smul _ _)
  rw [spinorGradient, hb, add_sub_cancel]

variable (hu : ∀ y, u y ≠ 0)
include hu

/-- The axis is a unit. -/
theorem axisSpinor_mul_self (y : FlatTorus 3) : axisSpinor u y * axisSpinor u y = -1 := by
  have h := sum_sq_direction isLocalFrameOn_torus u (hu y)
  rw [Fin.sum_univ_three] at h
  ext <;> simp [axisSpinor, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> nlinarith

/-- Multiplication by `i` on the line. -/
theorem neg_mul_axisSpinor (h0 : offLine u φ = 0) : -(φ * axisSpinor u) =
    spinorPairing (axisSpinor u) φ • 1 + (-spinorPairing 1 φ) • axisSpinor u := by
  have h1 : φ = spinorPairing 1 φ • 1 + spinorPairing (axisSpinor u) φ • axisSpinor u := by
    rwa [offLine, sub_sub, sub_eq_zero] at h0
  have h2 : axisSpinor u * axisSpinor u = -1 := funext (axisSpinor_mul_self hu)
  conv_lhs => rw [h1]
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, h2, one_mul]
  module

/-- Multiplication by the axis is an isometry. -/
theorem inner_mul_axisSpinor_mul (y : FlatTorus 3) (p q : ℍ[ℝ]) :
    ⟪p * axisSpinor u y, q * axisSpinor u y⟫ = ⟪p, q⟫ := by
  rw [inner_mul_axisSpinor, mul_assoc, axisSpinor_mul_self hu, mul_neg_one, inner_neg_left, neg_neg]

/-- The constant spinor `1` and the axis are orthogonal unit vectors. -/
theorem spinorPairing_axis : spinorPairing 1 1 = 1 ∧ spinorPairing 1 (axisSpinor u) = 0 ∧
    spinorPairing (axisSpinor u) (axisSpinor u) = 1 := by
  have h0 (y : FlatTorus 3) : ⟪(1 : ℍ[ℝ]), axisSpinor u y⟫ = 0 := by
    simp [Quaternion.inner_def, axisSpinor, imQ_re]
  have h (y : FlatTorus 3) : ⟪axisSpinor u y, axisSpinor u y⟫ = 1 := by
    have h1 := inner_mul_axisSpinor_mul hu y 1 1
    rwa [one_mul, real_inner_self_eq_norm_sq 1, norm_one, one_pow] at h1
  refine ⟨by simp [spinorPairing], by simp [spinorPairing, h0], ?_⟩
  simp only [spinorPairing, h, integral_const, probReal_univ, one_smul]

variable (hs : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
  (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) (FlatTorus 3))))
include hs

/-- The axis is smooth. -/
theorem contMDiff_axisSpinor : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (axisSpinor u) :=
  imQCLM.contMDiff.comp (contMDiff_direction isLocalFrameOn_torus u hs hu)

/-- The part is continuous. -/
theorem continuous_offLine (hφ : Continuous φ) : Continuous (offLine u φ) := by
  have hc := (contMDiff_axisSpinor hu hs).continuous
  unfold offLine
  fun_prop

/-- The scalar product in terms of the line and its complement. -/
theorem spinorPairing_eq_add (hχ : Continuous χ) (hφ : Continuous φ) : spinorPairing χ φ =
    spinorPairing χ (offLine u φ) + spinorPairing 1 φ * spinorPairing 1 χ +
      spinorPairing (axisSpinor u) φ * spinorPairing (axisSpinor u) χ := by
  have hc := (contMDiff_axisSpinor hu hs).continuous
  have ho := continuous_offLine hu hs hφ
  have h : φ = offLine u φ + spinorPairing 1 φ • 1 +
      spinorPairing (axisSpinor u) φ • axisSpinor u := by
    rw [offLine]
    module
  conv_lhs => rw [h]
  rw [spinorPairing_add hχ (ho.add (continuous_one.const_smul _)) (hc.const_smul _),
    spinorPairing_add hχ ho (continuous_one.const_smul _), spinorPairing_smul, spinorPairing_smul,
    spinorPairing_comm χ 1, spinorPairing_comm χ (axisSpinor u)]

/-- The part is orthogonal to the line. -/
theorem spinorPairing_offLine (hφ : Continuous φ) :
    spinorPairing 1 (offLine u φ) = 0 ∧ spinorPairing (axisSpinor u) (offLine u φ) = 0 := by
  obtain ⟨h1, h2, h3⟩ := spinorPairing_axis hu
  have h4 := spinorPairing_eq_add hu hs continuous_one hφ
  have h5 := spinorPairing_eq_add hu hs (contMDiff_axisSpinor hu hs).continuous hφ
  rw [h1, spinorPairing_comm _ 1, h2] at h4
  rw [h3, h2] at h5
  constructor <;> linarith

/-- The square in terms of the line and its complement. -/
theorem spinorPairing_self (hφ : Continuous φ) : spinorPairing φ φ =
    spinorPairing (offLine u φ) (offLine u φ) + spinorPairing 1 φ ^ 2 +
      spinorPairing (axisSpinor u) φ ^ 2 := by
  have ho := continuous_offLine hu hs hφ
  obtain ⟨h1, h2⟩ := spinorPairing_offLine hu hs hφ
  rw [spinorPairing_eq_add hu hs hφ hφ, spinorPairing_comm φ, spinorPairing_eq_add hu hs ho hφ, h1,
    h2]
  ring

/-- The turned part is orthogonal to the line and to the part. -/
theorem spinorPairing_offLine_mul (hφ : Continuous φ) :
    spinorPairing 1 (offLine u φ * axisSpinor u) = 0 ∧
      spinorPairing (axisSpinor u) (offLine u φ * axisSpinor u) = 0 ∧
        spinorPairing φ (offLine u φ * axisSpinor u) = 0 := by
  obtain ⟨h1, h2⟩ := spinorPairing_offLine hu hs hφ
  have h3 : spinorPairing 1 (offLine u φ * axisSpinor u) = 0 := by
    simp only [spinorPairing, Pi.mul_apply, Pi.one_apply, inner_mul_axisSpinor, one_mul,
      integral_neg] at h2 ⊢
    rw [h2, neg_zero]
  have h4 : spinorPairing (axisSpinor u) (offLine u φ * axisSpinor u) = 0 := by
    rw [← h1]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have h := inner_mul_axisSpinor_mul hu y 1 (offLine u φ y)
    rwa [one_mul] at h
  refine ⟨h3, h4, ?_⟩
  rw [spinorPairing_comm, spinorPairing_eq_add hu hs ((continuous_offLine hu hs hφ).mul
    (contMDiff_axisSpinor hu hs).continuous) hφ, h3, h4, spinorPairing_comm]
  simp [spinorPairing, inner_self_mul_axisSpinor]

/-- The map of spinors preserves continuity. -/
theorem continuous_lineField (hφ : Continuous φ) : Continuous (lineField u φ) :=
  (hφ.add (continuous_offLine hu hs hφ)).add (((continuous_offLine hu hs hφ).mul
    (contMDiff_axisSpinor hu hs).continuous).const_smul _)

/-- Scalar products with the map of spinors. -/
theorem spinorPairing_lineField (hφ : Continuous φ) :
    spinorPairing 1 (lineField u φ) = spinorPairing 1 φ ∧
      spinorPairing (axisSpinor u) (lineField u φ) = spinorPairing (axisSpinor u) φ ∧
        spinorPairing φ (lineField u φ) =
          spinorPairing φ φ + spinorPairing (offLine u φ) (offLine u φ) := by
  have hc := (contMDiff_axisSpinor hu hs).continuous
  have ho := continuous_offLine hu hs hφ
  obtain ⟨h1, h2⟩ := spinorPairing_offLine hu hs hφ
  obtain ⟨h3, h4, h5⟩ := spinorPairing_offLine_mul hu hs hφ
  have h (χ : FlatTorus 3 → ℍ[ℝ]) (hχ : Continuous χ) : spinorPairing χ (lineField u φ) =
      spinorPairing χ φ + spinorPairing χ (offLine u φ) +
        spinorPairing (offLine u φ) (offLine u φ) / spinorPairing φ φ *
          spinorPairing χ (offLine u φ * axisSpinor u) := by
    rw [lineField, spinorPairing_add hχ (hφ.add ho) ((ho.mul hc).const_smul _),
      spinorPairing_add hχ hφ ho, spinorPairing_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [h 1 continuous_one, h1, h3, mul_zero, add_zero, add_zero]
  · rw [h _ hc, h2, h4, mul_zero, add_zero, add_zero]
  · rw [h _ hφ, h5, spinorPairing_comm φ (offLine u φ), spinorPairing_eq_add hu hs ho hφ, h1, h2]
    ring

/-- **The vector field on the blow-up.** -/
theorem blownGradient_mean (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) {R : ℝ}
    (hR : spinorPairing c.spinor c.spinor +
      spinorPairing (offLine u c.spinor) (offLine u c.spinor) = R) :
    blownGradient isLocalFrameOn_torus u (meanPerturbation u f) c =
      (fun y => c.form y - (∫ z, c.form z ∂haar 3) + f (∫ z, c.form z ∂haar 3), R * c.radius,
        lineField u c.spinor - R • c.spinor) := by
  have hr : rate isLocalFrameOn_torus u (meanPerturbation u f) c = R := by
    rw [rate, spinorGradient_mean hφ, frameVolume_torusFrame_eq_haar, ← hR]
    exact (spinorPairing_lineField hu hs hφ.continuous).2.2
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · simp only [blownGradient, gradient, meanPerturbation, BlownUp.blowDown, Prod.fst_sub,
      Pi.sub_apply, Pi.add_apply, Pi.zero_apply, Prod.fst_zero]
    ring
  · simp only [blownGradient, hr]
  · simp only [blownGradient, hr, spinorGradient_mean hφ, Pi.sub_apply, Pi.smul_apply]

/-- **The critical points** are the points with constant data over the zeros of `f` and the line of
`1`. -/
theorem isCriticalPoint_mean_iff :
    IsCriticalPoint isLocalFrameOn_torus u (meanPerturbation u f) c ↔
      IsConfiguration (torusFrame (d := 3)) c ∧ (∃ m, f m = 0 ∧ c.form = fun _ => m) ∧
        c.radius = 0 ∧ offLine u c.spinor = 0 := by
  refine and_congr_right fun hcc => ?_
  have h1 := spinorPairing_self_of_isConfiguration hcc
  obtain ⟨⟨ha, hφ⟩, -⟩ := hcc
  dsimp only at ha hφ
  have hc := hφ.continuous
  rw [blownGradient_mean hu hs hφ (by rw [h1])]
  constructor
  · intro h
    have e1 (y : FlatTorus 3) :
        c.form y - (∫ z, c.form z ∂haar 3) + f (∫ z, c.form z ∂haar 3) = 0 :=
      congrFun (congrArg Prod.fst h) y
    have e2 : (1 + spinorPairing (offLine u c.spinor) (offLine u c.spinor)) * c.radius = 0 :=
      congrArg (fun v => v.2.1) h
    have e3 : lineField u c.spinor -
        (1 + spinorPairing (offLine u c.spinor) (offLine u c.spinor)) • c.spinor = 0 :=
      congrArg (fun v => v.2.2) h
    have hm := (contMDiff_axisSpinor hu hs).continuous
    have ho := continuous_offLine hu hs hc
    obtain ⟨h3, h4, h5⟩ := spinorPairing_offLine_mul hu hs hc
    set ψ := offLine u c.spinor with hψ
    set k := spinorPairing ψ ψ
    have hχ : Continuous (ψ * axisSpinor u) := ho.mul hm
    have h6 : spinorPairing (ψ * axisSpinor u) (ψ * axisSpinor u) = k :=
      integral_congr_ae (.of_forall fun y => inner_mul_axisSpinor_mul hu y _ _)
    have h7 : ψ + k • (ψ * axisSpinor u) = k • c.spinor := by
      rw [lineField, h1, div_one, add_smul, one_smul, add_assoc, add_sub_add_left_eq_sub] at e3
      exact sub_eq_zero.1 e3
    have h8 := congrArg (spinorPairing (ψ * axisSpinor u)) h7
    have h9 : spinorPairing (ψ * axisSpinor u) ψ = 0 := by
      have h10 := spinorPairing_eq_add hu hs hχ hc
      rw [h3, h4, spinorPairing_comm, h5] at h10
      linarith
    rw [spinorPairing_add hχ ho (hχ.const_smul k), h9, spinorPairing_smul, spinorPairing_smul, h6,
      spinorPairing_comm _ c.spinor, h5, zero_add, mul_zero] at h8
    have hk : k = 0 := mul_self_eq_zero.1 h8
    have hf : f (∫ z, c.form z ∂haar 3) = 0 := by
      have i1 := integrable_of_continuous_torus ha.continuous
      have h10 : ∫ y, (c.form y - (∫ z, c.form z ∂haar 3) + f (∫ z, c.form z ∂haar 3)) ∂haar 3 =
          0 := by
        simp only [e1, integral_zero]
      rw [integral_add (i1.sub' (integrable_const _)) (integrable_const _),
        integral_sub i1 (integrable_const _)] at h10
      simpa using h10
    exact ⟨⟨_, hf, funext fun y => by simpa [hf, sub_eq_zero] using e1 y⟩,
      by rwa [hk, add_zero, one_mul] at e2, eq_zero_of_spinorPairing_self ho hk⟩
  · rintro ⟨⟨m, hm, ha⟩, hr, h0⟩
    refine Prod.ext (funext fun y => ?_) (Prod.ext ?_ ?_)
    · simp [ha, hm]
    · simp [hr]
    · simp [lineField, h0, spinorPairing]

/-- The part is additive. -/
theorem offLine_add (hφ : Continuous φ) (hψ : Continuous ψ) :
    offLine u (φ + ψ) = offLine u φ + offLine u ψ := by
  have hc := (contMDiff_axisSpinor hu hs).continuous
  simp only [offLine, spinorPairing_add continuous_one hφ hψ, spinorPairing_add hc hφ hψ]
  module

variable {v : Tangent (FlatTorus 3)} {f' : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ}

/-- **The derivative of the vector field** at a spinor on the line. -/
theorem hessian_mean (hc : IsConfiguration (torusFrame (d := 3)) c) (h0 : offLine u c.spinor = 0)
    (hv : IsTangent (torusFrame (d := 3)) c v) (hf : HasFDerivAt f f' (∫ z, c.form z ∂haar 3)) :
    hessian isLocalFrameOn_torus u (meanPerturbation u f) c v =
      (fun y => v.1 y - (∫ z, v.1 z ∂haar 3) + f' (∫ z, v.1 z ∂haar 3), v.2.1,
        offLine u v.2.2) := by
  have h1 := spinorPairing_self_of_isConfiguration hc
  obtain ⟨⟨ha, hφ⟩, -⟩ := hc
  obtain ⟨⟨hb, hη⟩, h2⟩ := hv
  dsimp only at ha hφ hb hη
  rw [frameVolume_torusFrame_eq_haar] at h2
  set m := ∫ z, c.form z ∂haar 3
  set w := ∫ z, v.1 z ∂haar 3
  set N := spinorPairing v.2.2 v.2.2 with hNdef
  set K := spinorPairing (offLine u v.2.2) (offLine u v.2.2)
  have hsη (s : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (s • v.2.2) :=
    (s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hη
  have ho (s : ℝ) : offLine u (c.spinor + s • v.2.2) = s • offLine u v.2.2 := by
    rw [offLine_add hu hs hφ.continuous (hsη s).continuous, h0, zero_add, offLine_smul]
  have hN (s : ℝ) : spinorPairing (c.spinor + s • v.2.2) (c.spinor + s • v.2.2) =
      1 + s * s * N := by
    have h3 := hφ.continuous
    have h4 := (hsη s).continuous
    have h5 : spinorPairing c.spinor (s • v.2.2) = 0 := by
      rw [spinorPairing_smul, show spinorPairing c.spinor v.2.2 = 0 from h2, mul_zero]
    have h6 := spinorPairing_comm (c.spinor + s • v.2.2)
    rw [spinorPairing_add (h3.add h4) h3 h4, h6 c.spinor, h6 (s • v.2.2),
      spinorPairing_add h3 h3 h4, spinorPairing_add h4 h3 h4,
      spinorPairing_comm (s • v.2.2) c.spinor, h1, h5, spinorPairing_smul_smul, add_zero, zero_add]
  have hm (s : ℝ) : ∫ z, (c.form + s • v.1) z ∂haar 3 = m + s • w := by
    have i1 := integrable_of_continuous_torus ha.continuous
    have i2 := integrable_of_continuous_torus hb.continuous
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [integral_add i1 (i2.fun_smul s), integral_smul]
  have hg (s : ℝ) := blownGradient_mean (f := f) (c := c.move s v) hu hs (hφ.add (hsη s))
    (R := 1 + s * s * (N + K)) (by
      show spinorPairing (c.spinor + s • v.2.2) (c.spinor + s • v.2.2) +
        spinorPairing (offLine u (c.spinor + s • v.2.2)) (offLine u (c.spinor + s • v.2.2)) = _
      rw [hN, ho, spinorPairing_smul_smul]
      ring)
  have hid := hasDerivAt_id (0 : ℝ)
  have hR : HasDerivAt (fun s : ℝ => 1 + s * s * (N + K)) 0 0 :=
    (((hid.fun_mul hid).mul_const (N + K)).const_add 1).congr_deriv (by simp)
  have hl {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b : V) :
      HasDerivAt (fun s : ℝ => a + s • b) b 0 :=
    ((hid.smul_const b).const_add a).congr_deriv (one_smul ℝ b)
  refine Prod.ext (funext fun y => funext fun j => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · have h4 : HasDerivAt (fun s : ℝ => f (m + s • w)) (f' w) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hf) (hl m w)
    simp only [hessian, hg]
    show deriv (fun s : ℝ => ((c.form + s • v.1) y - (∫ z, (c.form + s • v.1) z ∂haar 3) +
      f (∫ z, (c.form + s • v.1) z ∂haar 3)) j) 0 = _
    simp only [hm]
    exact (hasDerivAt_pi.1 (((hl (c.form y) (v.1 y)).fun_sub (hl m w)).fun_add h4) j).deriv
  · simp only [hessian, hg]
    refine (hR.fun_mul (hl c.radius v.2.1)).deriv.trans ?_
    simp
  · have hq : HasDerivAt (fun s : ℝ => s * s * K / (1 + s * s * N) * s) 0 0 :=
      ((((hid.fun_mul hid).mul_const K).fun_div (((hid.fun_mul hid).mul_const N).const_add 1)
        (by simp)).fun_mul hid).congr_deriv (by simp)
    have h3 := hl (c.spinor y) (v.2.2 y)
    simp only [hessian, hg]
    show deriv (fun s : ℝ => (lineField u (c.spinor + s • v.2.2) -
      (1 + s * s * (N + K)) • (c.spinor + s • v.2.2)) y) 0 = _
    simp only [lineField, ho, hN, spinorPairing_smul_smul, smul_mul_assoc, smul_smul]
    refine (((h3.fun_add (hid.smul_const (offLine u v.2.2 y))).fun_add
      (hq.smul_const ((offLine u v.2.2 * axisSpinor u) y))).fun_sub (hR.fun_smul h3)).deriv.trans ?_
    simp

/-- The spinors on the line have no other part. -/
theorem offLine_eq_zero (a b : ℝ) : offLine u (a • 1 + b • axisSpinor u) = 0 := by
  have hN := (contMDiff_axisSpinor hu hs).continuous
  obtain ⟨h1, h2, h3⟩ := spinorPairing_axis hu
  simp only [offLine, spinorPairing_smul, h1, h2, h3, spinorPairing_comm (axisSpinor u) 1,
    spinorPairing_add continuous_one (continuous_one.const_smul a) (hN.const_smul b),
    spinorPairing_add hN (continuous_one.const_smul a) (hN.const_smul b)]
  module

/-- A spinor orthogonal to a unit spinor `φ` on the line is the sum of its part and a multiple of
`i φ`. -/
theorem eq_offLine_add (hφ : Continuous φ) (h0 : offLine u φ = 0) (h1 : spinorPairing φ φ = 1)
    (hχ : Continuous χ) (h : spinorPairing φ χ = 0) : χ = offLine u χ +
      spinorPairing (-(φ * axisSpinor u)) χ • -(φ * axisSpinor u) := by
  have hz (χ : FlatTorus 3 → ℍ[ℝ]) : spinorPairing χ (offLine u φ) = 0 := by
    simp [h0, spinorPairing]
  rw [spinorPairing_eq_add hu hs hφ hφ, hz, zero_add] at h1
  rw [spinorPairing_comm, spinorPairing_eq_add hu hs hχ hφ, hz, zero_add] at h
  have h2 : spinorPairing (-(φ * axisSpinor u)) χ = spinorPairing (axisSpinor u) φ *
      spinorPairing 1 χ - spinorPairing 1 φ * spinorPairing (axisSpinor u) χ := by
    rw [spinorPairing_comm, neg_mul_axisSpinor hu h0,
      spinorPairing_add hχ (continuous_one.const_smul _)
        ((contMDiff_axisSpinor hu hs).continuous.const_smul _), spinorPairing_smul,
      spinorPairing_smul, spinorPairing_comm χ 1, spinorPairing_comm χ (axisSpinor u)]
    ring
  rw [h2, neg_mul_axisSpinor hu h0, offLine]
  set a := spinorPairing 1 φ
  set b := spinorPairing (axisSpinor u) φ
  set α := spinorPairing 1 χ
  set β := spinorPairing (axisSpinor u) χ
  match_scalars
  · ring
  · linear_combination (-α) * h1 + a * h
  · linear_combination (-β) * h1 + b * h

/-- **Critical points over non-degenerate zeros of `f` are non-degenerate.** -/
theorem isNondegenerate_mean
    (hc : IsCriticalPoint isLocalFrameOn_torus u (meanPerturbation u f) c)
    (hf : HasFDerivAt f f' (∫ z, c.form z ∂haar 3)) (h0 : ∀ w, f' w = 0 → w = 0) :
    IsNondegenerate isLocalFrameOn_torus u (meanPerturbation u f) c := by
  refine ⟨hc, fun v hv ⟨g, hg, h⟩ => ?_⟩
  obtain ⟨hcc, -, -, ho⟩ := (isCriticalPoint_mean_iff hu hs).1 hc
  rw [hessian_mean hu hs hcc ho hv hf] at h
  obtain ⟨⟨hb, hη⟩, h2⟩ := hv
  dsimp only at hb hη
  rw [frameVolume_torusFrame_eq_haar] at h2
  have e1 (y : FlatTorus 3) (k : Fin 3) : (v.1 y - (∫ z, v.1 z ∂haar 3) +
      f' (∫ z, v.1 z ∂haar 3)) k = -2 * frameDeriv torusFrame k g y :=
    congrFun (congrFun (congrArg Prod.fst h) y) k
  have hw : ∫ z, v.1 z ∂haar 3 = 0 := by
    refine h0 _ (funext fun k => ?_)
    have i1 := integrable_of_continuous_torus hb.continuous
    have h3 : ∫ y, (v.1 y - (∫ z, v.1 z ∂haar 3) + f' (∫ z, v.1 z ∂haar 3)) ∂haar 3 =
        f' (∫ z, v.1 z ∂haar 3) := by
      rw [integral_add (i1.sub' (integrable_const _)) (integrable_const _),
        integral_sub i1 (integrable_const _)]
      simp
    rw [← h3, eval_integral]
    · simp only [e1, integral_const_mul, integral_frameDeriv_eq_zero hg, mul_zero, Pi.zero_apply]
    · intro k
      simp only [e1]
      exact (integrable_of_continuous_torus
        (contMDiff_frameDeriv_torusFrame hg k).continuous).const_mul _
  refine ⟨fun y => g y + spinorPairing (-(c.spinor * axisSpinor u)) v.2.2, hg.add contMDiff_const,
    Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext (congrArg (fun v => v.2.1) h)
      (funext fun y => ?_))⟩
  · have h6 := e1 y k
    rw [hw, map_zero, sub_zero, add_zero] at h6
    dsimp only [gaugeDirection]
    rw [h6, frameDeriv_fun_add _ _ (hg.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      frameDeriv_fun_const, add_zero]
  · refine (congrFun (eq_offLine_add hu hs hcc.1.2.continuous ho
      (spinorPairing_self_of_isConfiguration hcc) hη.continuous h2) y).trans ?_
    have h3 : offLine u v.2.2 y = _ := congrFun (congrArg (fun v => v.2.2) h) y
    dsimp only [gaugeDirection] at h3 ⊢
    rw [Pi.add_apply, h3, spinorSMul_I_direction, add_smul]
    rfl

/-- A vector field with two zeros, both saddles, and a flow line that joins them. -/
def saddleField (m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * (m 0 ^ 2 - 1), -(m 0 * m 1), m 2]

/-- The derivative of `saddleField`. -/
def saddleDeriv (m : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
  ContinuousLinearMap.pi ![(4 * m 0) • ContinuousLinearMap.proj 0,
    -(m 0 • ContinuousLinearMap.proj 1 + m 1 • ContinuousLinearMap.proj 0),
    ContinuousLinearMap.proj 2]

omit hu hs in
/-- The derivative of `saddleField`. -/
theorem hasFDerivAt_saddleField (m : Fin 3 → ℝ) : HasFDerivAt saddleField (saddleDeriv m) m := by
  have h (k : Fin 3) : HasFDerivAt (fun m : Fin 3 → ℝ => m k)
    (ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ) m := hasFDerivAt_apply k m
  refine hasFDerivAt_pi.2 fun k => ?_
  fin_cases k
  · refine ((((h 0).pow 2).sub_const 1).const_mul 2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w => ?_
    show _ = 4 * m 0 * w 0
    simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  · refine ((h 0).mul (h 1)).neg.congr_fderiv ?_
    rfl
  · exact h 2

/-- Over `saddleField` all critical points are non-degenerate. -/
theorem isNondegenerate_saddle
    (hc : IsCriticalPoint isLocalFrameOn_torus u (meanPerturbation u saddleField) c) :
    IsNondegenerate isLocalFrameOn_torus u (meanPerturbation u saddleField) c := by
  obtain ⟨-, ⟨m, hm, ha⟩, -⟩ := (isCriticalPoint_mean_iff hu hs).1 hc
  have h0 : 2 * (m 0 ^ 2 - 1) = 0 := congrFun hm 0
  have h1 : -(m 0 * m 1) = 0 := congrFun hm 1
  refine isNondegenerate_mean hu hs hc (hasFDerivAt_saddleField _) fun w hw => ?_
  rw [ha, integral_const, probReal_univ, one_smul] at hw
  have w0 : 4 * m 0 * w 0 = 0 := congrFun hw 0
  have w1 : -(m 0 * w 1 + m 1 * w 0) = 0 := congrFun hw 1
  have w2 : w 2 = 0 := congrFun hw 2
  have hm0 : m 0 ≠ 0 := fun h => by norm_num [h] at h0
  have e0 : w 0 = 0 := by simpa [hm0] using w0
  have e1 : w 1 = 0 := by simpa [hm0, e0] using w1
  funext k
  fin_cases k
  exacts [e0, e1, w2]

end MonopoleFloer
