/-
General position by Sard's theorem, for the proof that the evaluation of a ribbon diagram does not
depend on the tails of its coupons.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.DiscreteSubset

/-!
# General position of a moving curve and a fixed curve

A curve that moves with a parameter `s` meets a fixed curve, with parameter `u`, where a map
`F (s, u)` with values in the plane vanishes. If the moving curve is pushed by `g (s, u) • v`,
for a vector `v` of the plane, the meetings are the zeros of `F - g • v`.

## Main results

* `RibbonGraphB.TailIndep.ae_nondegenerate_zeros`: for almost every `v`, the derivative of
  `F - g • v` is invertible at every zero at which `g` does not vanish.
* `RibbonGraphB.TailIndep.finite_zeros_of_nondegenerate`: a map with invertible derivative at each
  of its zeros in a compact set has finitely many zeros there.
* `RibbonGraphB.TailIndep.ae_finite_nondegenerate_zeros`: both together, on a compact set on
  which `F` does not vanish where `g` does.
-/

open Set MeasureTheory Filter Topology

namespace RibbonGraphB.TailIndep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f = g • ψ` near `z`, where `ψ` vanishes at `z`, then the derivative of `f` at `z` is
`g z` times the derivative of `ψ`. -/
theorem hasFDerivAt_smul_of_eq_zero {g : E → ℝ} {ψ : E → E} {z : E} {g' : E →L[ℝ] ℝ}
    {ψ' : E →L[ℝ] E} (hg : HasFDerivAt g g' z) (hψ : HasFDerivAt ψ ψ' z) (h0 : ψ z = 0) :
    HasFDerivAt (fun y => g y • ψ y) (g z • ψ') z := by
  have h := HasFDerivAt.smul hg hψ
  rw [h0] at h
  have e : g z • ψ' + g'.smulRight (0 : E) = g z • ψ' := by
    ext y
    simp
  rwa [e] at h

/-- **General position.** Let `F` be a differentiable map of a finite-dimensional space `E` to
itself and `g` a differentiable function on `E`. For almost every vector `v`, the derivative of
`F - g • v` is invertible at every zero `z` of this map at which `g z ≠ 0`. -/
theorem ae_nondegenerate_zeros [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E)
    [μ.IsAddHaarMeasure] {F : E → E} {g : E → ℝ} (hF : Differentiable ℝ F)
    (hg : Differentiable ℝ g) :
    ∀ᵐ v ∂μ, ∀ z, g z ≠ 0 → F z = g z • v →
      (fderiv ℝ (fun y => F y - g y • v) z).det ≠ 0 := by
  -- The quotient `Ψ = F / g` on the set where `g ≠ 0`, and its derivative.
  set Ψ : E → E := fun z => (g z)⁻¹ • F z with hΨ
  set Ψ' : E → E →L[ℝ] E := fun z => fderiv ℝ Ψ z with hΨ'
  set S : Set E := {z | g z ≠ 0 ∧ (Ψ' z).det = 0} with hS
  have hdiff : ∀ z, g z ≠ 0 → HasFDerivAt Ψ (Ψ' z) z := by
    intro z hz
    exact (DifferentiableAt.smul (DifferentiableAt.inv (hg z) hz) (hF z)).hasFDerivAt
  have hnull : μ (Ψ '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun z hz => (hdiff z hz.1).hasFDerivWithinAt) (fun z hz => hz.2)
  have hae : ∀ᵐ v ∂μ, v ∉ Ψ '' S := measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [hae] with v hv z hz hzero
  have hΨz : Ψ z = v := by
    simp only [hΨ]
    rw [hzero, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have hdet : (Ψ' z).det ≠ 0 := fun h => hv ⟨z, ⟨hz, h⟩, hΨz⟩
  -- Near `z`, `F - g • v = g • (Ψ - v)`.
  have hev : (fun y => F y - g y • v) =ᶠ[𝓝 z] fun y => g y • (Ψ y - v) := by
    have hopen : IsOpen {y | g y ≠ 0} := isOpen_ne_fun hg.continuous continuous_const
    filter_upwards [hopen.mem_nhds hz] with y hy
    simp only [hΨ, smul_sub, smul_smul, mul_inv_cancel₀ hy, one_smul]
  have hsub : HasFDerivAt (fun y => Ψ y - v) (Ψ' z) z := (hdiff z hz).sub_const v
  have hder : HasFDerivAt (fun y => F y - g y • v) (g z • Ψ' z) z :=
    (hasFDerivAt_smul_of_eq_zero (hg z).hasFDerivAt hsub (by rw [hΨz, sub_self])).congr_of_eventuallyEq
      hev
  rw [hder.fderiv]
  intro h
  have h1 : (g z • Ψ' z).det = g z ^ Module.finrank ℝ E * (Ψ' z).det := by
    change LinearMap.det ((g z • Ψ' z : E →L[ℝ] E) : E →ₗ[ℝ] E) = _
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
  rw [h1] at h
  rcases mul_eq_zero.mp h with h2 | h2
  · exact pow_ne_zero _ hz h2
  · exact hdet h2

/-- A continuously differentiable map of a finite-dimensional space to itself has only finitely
many zeros in a compact set if its derivative is invertible at each of them. -/
theorem finite_zeros_of_nondegenerate [FiniteDimensional ℝ E] {f : E → E} (hf : ContDiff ℝ 1 f)
    {K : Set E} (hK : IsCompact K) (hdet : ∀ z ∈ K, f z = 0 → (fderiv ℝ f z).det ≠ 0) :
    {z ∈ K | f z = 0}.Finite := by
  have hclosed : IsClosed {z | f z = 0} := isClosed_eq hf.continuous continuous_const
  have hcompact : IsCompact {z ∈ K | f z = 0} := hK.inter_right hclosed
  refine hcompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_)
  rintro z ⟨hzK, hz⟩
  have hstrict : HasStrictFDerivAt f
      (((fderiv ℝ f z).toContinuousLinearEquivOfDetNeZero (hdet z hzK hz) : E ≃L[ℝ] E) :
        E →L[ℝ] E) z := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact ContDiff.hasStrictFDerivAt hf one_ne_zero
  refine ⟨(hstrict.toOpenPartialHomeomorph f).source,
    (hstrict.toOpenPartialHomeomorph f).open_source, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hy, -, hy0⟩
    refine (hstrict.toOpenPartialHomeomorph f).injOn hy
      hstrict.mem_toOpenPartialHomeomorph_source ?_
    rw [hstrict.toOpenPartialHomeomorph_coe, hy0, hz]
  · rintro rfl
    exact ⟨hstrict.mem_toOpenPartialHomeomorph_source, hzK, hz⟩

/-- **General position, finitely many meetings.** Let `F` be a continuously differentiable map of
a finite-dimensional space `E` to itself, `g` a continuously differentiable function on `E`, and
`K` a compact set on which `F` does not vanish where `g` does. For almost every vector `v`, the
map `F - g • v` has finitely many zeros in `K`, and its derivative is invertible at each of
them. -/
theorem ae_finite_nondegenerate_zeros [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {F : E → E} {g : E → ℝ} (hF : ContDiff ℝ 1 F)
    (hg : ContDiff ℝ 1 g) {K : Set E} (hK : IsCompact K) (h0 : ∀ z ∈ K, g z = 0 → F z ≠ 0) :
    ∀ᵐ v ∂μ, {z ∈ K | F z = g z • v}.Finite ∧
      ∀ z ∈ K, F z = g z • v → (fderiv ℝ (fun y => F y - g y • v) z).det ≠ 0 := by
  filter_upwards [ae_nondegenerate_zeros μ (hF.differentiable one_ne_zero)
    (hg.differentiable one_ne_zero)] with v hv
  have hgz : ∀ z ∈ K, F z = g z • v → g z ≠ 0 := by
    intro z hz hzero hg0
    exact h0 z hz hg0 (by rw [hzero, hg0, zero_smul])
  have hdet : ∀ z ∈ K, F z = g z • v → (fderiv ℝ (fun y => F y - g y • v) z).det ≠ 0 :=
    fun z hz hzero => hv z (hgz z hz hzero) hzero
  refine ⟨?_, hdet⟩
  have hfin := finite_zeros_of_nondegenerate (f := fun y => F y - g y • v)
    (hF.sub (hg.smul contDiff_const)) hK
    (fun z hz hzero => hdet z hz (sub_eq_zero.mp hzero))
  refine hfin.subset ?_
  rintro z ⟨hz, hzero⟩
  exact ⟨hz, sub_eq_zero.mpr hzero⟩

end RibbonGraphB.TailIndep
