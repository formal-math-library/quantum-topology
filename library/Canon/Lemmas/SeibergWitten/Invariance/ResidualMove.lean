/-
The map of the slice given by one gauge transformation with harmonic form.
-/
import Canon.Lemmas.Manifold.FrameHodge.Operator
import Canon.Lemmas.SeibergWitten.GaugeGroup.Equivariance
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.SeibergWitten.Invariance.SliceRotation

/-!
# The map of the slice given by one gauge transformation

A map `γ` to the circle with harmonic form rotates the spinor of a point of the slice by
`conj γ` and adds twice its form to the one-form.  It does this on the slice and on its closure
in square mean, in the same way as on configurations.

## Main definitions and results

* `SeibergWitten.gaugeQuaternion`: the quaternion of the multiplication by `conj γ`.
* `SeibergWitten.exists_residualMove`: the linear part and the translation.
* `SeibergWitten.phaseRot_phaseAt`: constants act as the phases.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.FrameHodge
open scoped Manifold ContDiff ENNReal RealInnerProductSpace ComplexConjugate

noncomputable section

namespace SeibergWitten

/-- The unit quaternion by which `conj z` acts from the right on spinors with direction `n`. -/
def gaugeQuaternion (n : Fin 3 → ℝ) (z : ℂ) : ℍ[ℝ] := spinorSMul n (conj z) 1

theorem mul_gaugeQuaternion (n : Fin 3 → ℝ) (z : ℂ) (ψ : ℍ[ℝ]) :
    ψ * gaugeQuaternion n z = spinorSMul n (conj z) ψ := by
  simp [gaugeQuaternion, spinorSMul]

theorem gaugeQuaternion_one (n : Fin 3 → ℝ) : gaugeQuaternion n 1 = 1 := by
  simp [gaugeQuaternion, spinorSMul]

theorem gaugeQuaternion_mul {n : Fin 3 → ℝ} (hn : ∑ j, n j ^ 2 = 1) (z w : ℂ) :
    gaugeQuaternion n (z * w) = gaugeQuaternion n w * gaugeQuaternion n z := by
  rw [Fin.sum_univ_three] at hn
  rw [mul_gaugeQuaternion, gaugeQuaternion, gaugeQuaternion, spinorSMul_spinorSMul hn,
    ← map_mul, mul_comm z w]

theorem normSq_gaugeQuaternion {n : Fin 3 → ℝ} (hn : ∑ j, n j ^ 2 = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    normSq (gaugeQuaternion n z) = 1 := by
  rw [Fin.sum_univ_three] at hn
  have h : (conj z).re ^ 2 + (conj z).im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    simp only [Complex.conj_re, Complex.conj_im, pow_two] at this ⊢
    linarith
  simpa [gaugeQuaternion, spinorSMul] using normSq_scalar_of_unit hn h

/-- Constants act as the phases. -/
theorem phaseRot_phaseAt {n : Fin 3 → ℝ} (hn : ∑ j, n j ^ 2 = 1) (θ : ℝ) (y : TripleSpace) :
    y + Real.sin θ • phaseAt n y + (1 - Real.cos θ) • phaseAt n (phaseAt n y) =
      spinorRightMul (gaugeQuaternion n (Circle.exp (-θ) : ℂ)) y := by
  rw [Fin.sum_univ_three] at hn
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective y
  simp only [phaseAt_tripleEquiv, spinorRightMul_tripleEquiv, ← map_smul, ← map_add]
  refine congrArg tripleEquiv (Prod.ext ?_ (by ext <;> simp))
  have hI : imQ n * imQ n = -1 := imQ_mul_imQ_of_unit hn
  have hc : conj (Circle.exp (-θ) : ℂ) = Complex.mk (Real.cos θ) (Real.sin θ) := by
    rw [Circle.coe_exp]
    refine Complex.ext ?_ ?_ <;>
      simp [Complex.exp_re, Complex.exp_im]
  simp only [Prod.fst_add, Prod.smul_fst, mul_gaugeQuaternion, hc, spinorSMul_I]
  simp only [spinorSMul, neg_mul, neg_neg, mul_assoc, hI, mul_sub, mul_smul_comm,
    ← Quaternion.coe_one, mul_neg, Quaternion.mul_coe_eq_smul]
  simp only [one_smul]
  module

/-- The phases commute with the rotations and kill the translations. -/
theorem phaseAt_spinorRightMul_add (n : Fin 3 → ℝ) (z : ℂ) (y : TripleSpace) (b : Fin 3 → ℝ) :
    phaseAt n (spinorRightMul (gaugeQuaternion n z) y + tripleEquiv (0, b, 0)) =
      spinorRightMul (gaugeQuaternion n z) (phaseAt n y) := by
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective y
  simp only [spinorRightMul_tripleEquiv, ← map_add, phaseAt_tripleEquiv, Prod.fst_add, add_zero,
    mul_gaugeQuaternion, spinorSMul_comm n Complex.I (conj z)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiff_gaugeQuaternion {n : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) {γ : M → ℂ} (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => gaugeQuaternion (n x) (γ x) := by
  let Re : ℂ →L[ℝ] ℍ[ℝ] := Complex.reCLM.smulRight (1 : ℍ[ℝ])
  refine ((Re.contMDiff.comp hγ).add (contMDiff_bilin (ContinuousLinearMap.lsmul ℝ ℝ)
    (Complex.imCLM.contDiff.comp_contMDiff hγ) (imQCLM.contMDiff.comp hn))).congr fun x => ?_
  rw [gaugeQuaternion]
  simp [spinorSMul, Re, imQCLM_apply, Algebra.smul_def]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- Twice a harmonic form is the translation of a point of the slice. -/
theorem exists_residualTranslation (he : IsLocalFrameOn I E ∞ e univ) {θ : M → Fin 3 → ℝ}
    (hθ : θ ∈ harmonicForms he) :
    ∃ b : coclosedSlice he, ∀ᵐ x ∂frameVolume e, (b.1.1 x).1 = (0, (2 : ℝ) • θ x) := by
  obtain ⟨hs, -, hdiv⟩ := (mem_harmonicForms he).1 hθ
  let L : (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) :=
    (0 : (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ]).prod ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
  have hF : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ fun x => L (θ x) := L.contMDiff.comp hs
  have hd : ∀ x i, (frameDeriv e i (fun y => L (θ y)) x).2 i =
      2 * frameDeriv e i (fun y => θ y i) x := fun x i => by
    rw [frameDeriv_clm_apply e i L (hs.mdifferentiableAt (by simp))]
    have h := frameDeriv_clm_apply e i (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)
      (hs.mdifferentiableAt (x := x) (by simp))
    simp only [ContinuousLinearMap.proj_apply] at h
    simp [L, h]
  refine ⟨⟨smoothJet he hF, mem_coclosedSlice.2 ?_⟩, ?_⟩
  · filter_upwards [coeFn_smoothJet he hF] with x hx
    have h0 : ∑ i, (frameDeriv e i (fun y => θ y i) x + frameDivergence he i x * θ x i) = 0 := by
      simpa [codifferential] using hdiv x
    rw [hx]
    simp only [hd]
    rw [← mul_zero (2 : ℝ), ← h0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [L]; ring
  · filter_upwards [coeFn_smoothJet he hF] with x hx
    exact (congrArg Prod.fst hx).trans (by simp [L])

/-- **The linear part and the translation** of one gauge
transformation with harmonic form, on the slice and on its closure in square mean. -/
theorem exists_residualMove (he : IsLocalFrameOn I E ∞ e univ) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, ∑ j, n x j ^ 2 = 1)
    {γ : M → ℂ} (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (h1 : ∀ x, ‖γ x‖ = 1) {θ : M → Fin 3 → ℝ}
    (hθ : θ ∈ harmonicForms he) :
    ∃ (A : coclosedSlice he ≃L[ℝ] coclosedSlice he) (U : sliceTarget he ≃ₗᵢ[ℝ] sliceTarget he)
      (b : coclosedSlice he),
      (∀ f, sliceIncl he (A f) = U (sliceIncl he f)) ∧
      (∀ f, ∀ᵐ x ∂frameVolume e, ((A f + b).1.1 x).1 =
        (spinorSMul (n x) (conj (γ x)) (f.1.1 x).1.1, (f.1.1 x).1.2 + (2 : ℝ) • θ x)) ∧
      (∀ y, ⇑(U y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
        fun x => spinorRightMul (gaugeQuaternion (n x) (γ x))
          ((y : Lp TripleSpace 2 (frameVolume e)) x)) ∧
      ∀ y, ⇑(U y + sliceIncl he b : sliceTarget he).1 =ᵐ[frameVolume e] fun x =>
        spinorRightMul (gaugeQuaternion (n x) (γ x))
            ((y : Lp TripleSpace 2 (frameVolume e)) x) +
          tripleEquiv (0, (2 : ℝ) • θ x, 0) := by
  obtain ⟨A, U, hAU, hA, hU⟩ := exists_sliceRotation he (contMDiff_gaugeQuaternion hn hγ)
    fun x => normSq_gaugeQuaternion (hn1 x) (h1 x)
  obtain ⟨b, hb⟩ := exists_residualTranslation he hθ
  refine ⟨A, U, b, hAU, fun f => ?_, hU, fun y => ?_⟩
  · filter_upwards [hA f, hb, Lp.coeFn_add (A f).1.1 b.1.1] with x h1 h2 h3
    rw [show (A f + b).1.1 x = (A f).1.1 x + b.1.1 x from h3, Prod.fst_add, h1, h2,
      mul_gaugeQuaternion, Prod.mk_add_mk, add_zero]
  · filter_upwards [hU y, hb, coeFn_sliceValue he b,
      Lp.coeFn_add (U y).1 (sliceIncl he b).1] with x h1 h2 h3 h4
    rw [Submodule.coe_add, h4, Pi.add_apply, h1, coe_sliceIncl, h3, h2]
    rfl

end SeibergWitten
