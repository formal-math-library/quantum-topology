/-
The unitary gauge as a conjugation defined on the whole manifold.
-/
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Phase
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.RotatedFlat
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The unitary gauge as a conjugation

Far along the ends, where the part `α` of a spinor has no zero, its phase is a map to the unit
quaternions which fixes the direction.  Subtract a constant which is avoided by a smooth map of the
three-manifold to the quaternions: the phase then extends to a smooth map of the whole manifold to
the unit quaternions.  So the unitary gauge is a conjugation, which on the ends keeps the field,
and read in the turned frame it gives the constant solution plus the field in the unitary gauge.

## Main results

* `SeibergWitten.Cylinder.exists_conjugation_unitaryPhase`: the map.
* `SeibergWitten.Cylinder.conjugationForm_phase`: its one-form.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.flatReading_conjugate`: the conjugated monopole.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter Quaternion Manifold Module

noncomputable section

namespace SeibergWitten.Cylinder

/-- The action of a number on a spinor is the product with its action on one. -/
theorem spinorSMul_eq_mul_one (n : Fin 3 → ℝ) (z : ℂ) (p : ℍ[ℝ]) :
    spinorSMul n z p = p * spinorSMul n z 1 := by
  simp [spinorSMul]

/-- The inverse of a phase as a quaternion. -/
theorem spinorSMul_inv_one {z : ℂ} (hz : ‖z‖ = 1) (n : Fin 3 → ℝ) :
    spinorSMul n z⁻¹ 1 = z.re • (1 : ℍ[ℝ]) + z.im • imQ n := by
  have h1 : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  simp [spinorSMul, Complex.inv_re, Complex.inv_im, h1, ← Quaternion.coe_mul_eq_smul]

/-- The derivative of a phase against the phase. -/
theorem imVec_phase_dotProduct {n m : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hm : n ⬝ᵥ m = 0)
    (p q c d : ℝ) :
    imVec ((c • (1 : ℍ[ℝ]) + (d • imQ n + q • imQ m)) * star (p • (1 : ℍ[ℝ]) + q • imQ n)) ⬝ᵥ n =
      p * d - q * c := by
  simp only [dotProduct, Fin.sum_univ_three] at hn hm
  simp [imVec, dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  linear_combination (p * d - q * c) * hn + p * q * hm

/-- A phase about a unit vector has norm one. -/
theorem normSq_spinorSMul_inv_one {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    normSq (spinorSMul n z⁻¹ 1) = 1 := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  simp only [dotProduct, Fin.sum_univ_three] at hn
  rw [spinorSMul_inv_one hz]
  simp [Quaternion.normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  linear_combination z.im ^ 2 * hn + h1

/-- A phase about a unit vector fixes it. -/
theorem star_spinorSMul_one_mul {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    star (spinorSMul n z⁻¹ 1) * imQ n * spinorSMul n z⁻¹ 1 = imQ n := by
  have h1 := normSq_spinorSMul_inv_one hn hz
  have h : imQ n * spinorSMul n z⁻¹ 1 = spinorSMul n z⁻¹ 1 * imQ n := by
    rw [spinorSMul_inv_one hz]
    simp [mul_add, add_mul]
  rw [mul_assoc, h, ← mul_assoc, Quaternion.star_mul_self, h1, Quaternion.coe_one, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M}

/-- **The one-form of a phase.** -/
theorem conjugationForm_phase (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {γ : M → ℂ} {x : M}
    (hγ : MDifferentiableAt I 𝓘(ℝ, ℂ) γ x) (h1 : ∀ᶠ y in 𝓝 x, ‖γ y‖ = 1) {g : M → ℍ[ℝ]}
    (hg : g =ᶠ[𝓝 x] fun y => spinorSMul (direction he u y) (γ y)⁻¹ 1) (i : Fin 3) :
    conjugationForm he u g x i = 2 * ((γ x)⁻¹ * frameDeriv e i γ x).im := by
  have hev : g =ᶠ[𝓝 x] fun y => Complex.reCLM (γ y) • (1 : ℍ[ℝ]) +
      Complex.imCLM (γ y) • imQ (direction he u y) := hg.trans <| by
    filter_upwards [h1] with y hy using spinorSMul_inv_one hy _
  rw [congrFun (conjugationForm_congr hev) i]
  have hN := frameDeriv_clm_apply e i imQCLM (hdir.mdifferentiableAt (by simp) (x := x))
  have hr : MDifferentiableAt I 𝓘(ℝ) (fun y => Complex.reCLM (γ y)) x :=
    Complex.reCLM.differentiableAt.comp_mdifferentiableAt hγ
  have hi : MDifferentiableAt I 𝓘(ℝ) (fun y => Complex.imCLM (γ y)) x :=
    Complex.imCLM.differentiableAt.comp_mdifferentiableAt hγ
  have hm : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (direction he u y)) x :=
    (imQCLM.contMDiff.comp hdir).mdifferentiableAt (by simp)
  have hd : frameDeriv e i (fun y => Complex.reCLM (γ y) • (1 : ℍ[ℝ]) +
      Complex.imCLM (γ y) • imQ (direction he u y)) x =
      (frameDeriv e i γ x).re • (1 : ℍ[ℝ]) + ((frameDeriv e i γ x).im • imQ (direction he u x) +
        (γ x).im • imQ (frameDeriv e i (direction he u) x)) := by
    have hc : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun _ : M => (1 : ℍ[ℝ])) x := mdifferentiableAt_const
    have hrc : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ])
        (fun y => Complex.reCLM (γ y) • (1 : ℍ[ℝ])) x := hr.smul hc
    have him : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ])
        (fun y => Complex.imCLM (γ y) • imQ (direction he u y)) x := hi.smul hm
    rw [frameDeriv_fun_add e i hrc him,
      frameDeriv_fun_smul e i hr hc, frameDeriv_fun_smul e i hi hm,
      frameDeriv_fun_const, frameDeriv_clm_apply e i Complex.reCLM hγ,
      frameDeriv_clm_apply e i Complex.imCLM hγ, smul_zero, zero_add]
    rw [show frameDeriv e i (fun y => imQ (direction he u y)) x =
      imQ (frameDeriv e i (direction he u) x) from hN]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
    abel
  simp only [conjugationForm, mulFrameVec]
  rw [hd, Complex.reCLM_apply, Complex.imCLM_apply, imVec_phase_dotProduct (hn x) (direction_dotProduct_frameDeriv_of_unit hdir hn i x)]
  have h2 : Complex.normSq (γ x) = 1 := by
    rw [Complex.normSq_eq_norm_sq, h1.self_of_nhds, one_pow]
  simp [Complex.inv_re, Complex.inv_im, h2]
  ring

/-- **The unitary gauge extends to a conjugation of the whole manifold.** -/
theorem exists_conjugation_unitaryPhase [FiniteDimensional ℝ E] [SecondCountableTopology M]
    (hE : finrank ℝ E = 3) (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {τ : M → ℝ}
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) {f : M → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ f) {T : ℝ}
    (hn2 : ∀ x, T < τ x → direction he u x 2 = 0)
    (hα : ∀ x, T < τ x → alphaSq (flatReading he u f x).1 ≠ 0) :
    ∃ g : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ (∀ x, normSq (g x) = 1) ∧
      ∀ x, T + 1 ≤ τ x → g x =
        spinorSMul (direction he u x) (unitaryPhase (flatReading he u f x).1)⁻¹ 1 := by
  set d := direction he u
  set q0 : M → ℍ[ℝ] := fun x => (f x).1.re • (1 : ℍ[ℝ]) -
    (d x 0 * (f x).1.imI + d x 1 * (f x).1.imJ + d x 2 * (f x).1.imK) • imQ (d x)
  let re' : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (QuaternionAlgebra.reₗ (-1) 0 (-1))
  let I' : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (QuaternionAlgebra.imIₗ (-1) 0 (-1))
  let J' : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (QuaternionAlgebra.imJₗ (-1) 0 (-1))
  let K' : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (QuaternionAlgebra.imKₗ (-1) 0 (-1))
  have hre : ContDiff ℝ ∞ fun q : ℍ[ℝ] => q.re := re'.contDiff
  have hI : ContDiff ℝ ∞ fun q : ℍ[ℝ] => q.imI := I'.contDiff
  have hJ : ContDiff ℝ ∞ fun q : ℍ[ℝ] => q.imJ := J'.contDiff
  have hK : ContDiff ℝ ∞ fun q : ℍ[ℝ] => q.imK := K'.contDiff
  have hψ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (f x).1 :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contDiff.contMDiff.comp hf
  have hdk := contMDiff_pi_space.1 hdir
  have hq0 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q0 :=
    ((hre.contMDiff.comp hψ).smul contMDiff_const).sub
      (((((hdk 0).mul (hI.contMDiff.comp hψ)).add ((hdk 1).mul (hJ.contMDiff.comp hψ))).add
        ((hdk 2).mul (hK.contMDiff.comp hψ))).smul (imQCLM.contMDiff.comp hdir))
  set χ : M → ℝ := fun x => Real.smoothTransition (T + 1 - τ x)
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).contMDiff.comp hτ
  have hs : IsOpen {x | τ x < T + 1} := isOpen_lt hτ.continuous continuous_const
  obtain ⟨c, hc⟩ := (dense_compl_image_of_contMDiffOn (I := I) (f := fun x => (χ x)⁻¹ • q0 x) hs
    (fun x hx => ((((hχ.of_le (by simp)) x).inv₀ (Real.smoothTransition.pos_of_pos
      (sub_pos.2 hx)).ne').smul ((hq0.of_le (by simp)) x)).contMDiffWithinAt)
    (by rw [hE, Quaternion.finrank_eq_four]; norm_num)).nonempty
  have hfar : ∀ x, T < τ x → alphaSq (flatReading he u f x).1 = normSq (q0 x) ∧
      ∀ hz : alphaSq (flatReading he u f x).1 ≠ 0,
        spinorSMul (d x) (unitaryPhase (flatReading he u f x).1)⁻¹ 1 = ‖q0 x‖⁻¹ • q0 x := by
    intro x hx
    have h2 := hn2 x hx
    have hnx := hn x
    simp only [dotProduct, Fin.sum_univ_three, h2] at hnx
    have hre' : (flatReading he u f x).1.re = (f x).1.re := rfl
    have him : (flatReading he u f x).1.imI = d x 0 * (f x).1.imI + d x 1 * (f x).1.imJ := by
      simp [flatReading, rotQ, axisTurn, imVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, d]
    have hsq : alphaSq (flatReading he u f x).1 = normSq (q0 x) := by
      simp only [alphaSq, hre', him]
      simp [q0, Quaternion.normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK, h2, d]
      linear_combination (-(d x 0 * (f x).1.imI + d x 1 * (f x).1.imJ) ^ 2) * hnx
    refine ⟨hsq, fun hz => ?_⟩
    have hnorm : √(alphaSq (flatReading he u f x).1) = ‖q0 x‖ := by
      rw [hsq, Quaternion.normSq_eq_norm_mul_self, Real.sqrt_mul_self (norm_nonneg _)]
    rw [spinorSMul_inv_one (norm_unitaryPhase hz)]
    simp only [q0, h2, zero_mul, add_zero, smul_sub, smul_smul]
    simp only [unitaryPhase, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hnorm, hre', him]
    simp only [q0, h2, zero_mul, add_zero]
    module
  set q : M → ℍ[ℝ] := fun x => q0 x - χ x • c
  have hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q := hq0.sub (hχ.smul contMDiff_const)
  have hne : ∀ x, q x ≠ 0 := fun x h0 => by
    by_cases hx : τ x < T + 1
    · refine hc ⟨x, hx, ?_⟩
      show (χ x)⁻¹ • q0 x = c
      rw [sub_eq_zero.1 h0, smul_smul,
        inv_mul_cancel₀ (Real.smoothTransition.pos_of_pos (sub_pos.2 hx)).ne', one_smul]
    · have hT : T < τ x := by linarith
      refine hα x hT ((hfar x hT).1.trans ?_)
      rw [show q0 x = q x by simp [q, χ, Real.smoothTransition.zero_of_nonpos
        (show T + 1 - τ x ≤ 0 by linarith)], h0, map_zero]
  refine ⟨fun x => ‖q x‖⁻¹ • q x, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · exact ((((contDiffAt_norm ℝ (hne x)).contMDiffAt).comp x (hq x)).inv₀
      (norm_ne_zero_iff.2 (hne x))).smul (hq x)
  · rw [Quaternion.normSq_eq_norm_mul_self, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x)), one_mul]
  · have hT : T < τ x := by linarith
    show ‖q x‖⁻¹ • q x = _
    rw [(hfar x hT).2 (hα x hT)]
    have : q x = q0 x := by simp [q, χ, Real.smoothTransition.zero_of_nonpos
      (show T + 1 - τ x ≤ 0 by linarith)]
    rw [this]

/-- **The conjugated monopole**: where the conjugation is the phase, read in the turned frame it
is the constant solution plus the field in the unitary gauge. -/
theorem IsRotatedFlatRegion.flatReading_conjugate [FiniteDimensional ℝ E]
    (h : IsRotatedFlatRegion he u U)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {Φ : (Fin 3 → ℝ) → M} {O : Set (Fin 3 → ℝ)} (hO : IsOpen O)
    (hΦ : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ O) (hΦU : MapsTo Φ O U)
    (hΦd : ∀ y ∈ O, ∀ k,
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = flatField he u k (Φ y)) (r : ℝ)
    {w : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hw : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w U)
    {y : Fin 3 → ℝ} (hy : y ∈ O) (hy0 : alphaSq (flatReading he u w (Φ y)).1 ≠ 0)
    {g : M → ℍ[ℝ]} (hg : g =ᶠ[𝓝 (Φ y)] fun x =>
      spinorSMul (direction he u x) (unitaryPhase (flatReading he u w x).1)⁻¹ 1) :
    flatReading he u (fun x => ((w x).1 * g x, (w x).2 + conjugationForm he u g x)) (Φ y) =
      (((2 * √r : ℝ) : ℍ[ℝ]) + (unitaryField r (fun z => (flatReading he u w (Φ z)).1)
          (fun z => (flatReading he u w (Φ z)).2) y).1,
        (unitaryField r (fun z => (flatReading he u w (Φ z)).1)
          (fun z => (flatReading he u w (Φ z)).2) y).2) := by
  obtain ⟨hγ, h1, h2⟩ := h.unitaryField_eq_gauge hu hu0 hO hΦ hΦU hΦd r hw hy hy0
  have hdir := contMDiff_direction he u hu hu0
  have hev : ∀ᶠ x in 𝓝 (Φ y), ‖unitaryPhase (flatReading he u w x).1‖ = 1 := by
    filter_upwards [(hγ.continuousAt).norm.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) <
      ‖unitaryPhase (flatReading he u w (Φ y)).1‖ by rw [norm_unitaryPhase hy0]; norm_num))]
      with x (hx : 1 / 2 < _)
    refine norm_unitaryPhase fun h0 => ?_
    rw [show unitaryPhase (flatReading he u w x).1 = 0 by simp [unitaryPhase, h0], norm_zero] at hx
    norm_num at hx
  rw [h1, h2]
  refine Prod.ext ?_ ?_
  · simp only [flatReading, hg.eq_of_nhds]
    rw [← spinorSMul_eq_mul_one]
  · simp only [flatReading]
    congr 1
    funext i
    rw [Pi.add_apply, conjugationForm_phase hdir (fun x => dotProduct_direction_self he u (hu0 x))
      (hγ.mdifferentiableAt (by simp)) hev hg i]
    rfl

end SeibergWitten.Cylinder
