/-
Right derivatives in exponential coordinates of a compact group of matrices.
-/
import Canon.Lemmas.WittenVolume.TupleChart

/-!
# Right derivatives in exponential coordinates

The derivative of a differentiable map into a compact group of matrices, read on the right, takes
its values in the Lie algebra.  For the exponential in coordinates the absolute value of its
determinant is the density of the Haar measure, as the adjoint action has determinant `±1`.

## Main statements

* `WittenVolume.exists_rightDeriv`: the derivative, read on the right, in coordinates.
* `WittenVolume.exists_expDeriv`: the derivative of the exponential and its determinant.
-/

open Filter Topology NormedSpace Matrix
open scoped ContDiff

namespace WittenVolume

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : G →* 𝔸} (hι : Continuous ι) (hinj : Function.Injective ι)
  {𝔤 : Submodule ℝ 𝔸} (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
  {ν : Type*} [Fintype ν] [DecidableEq ν] (bs : Module.Basis ν ℝ 𝔤)
  {ec : (ν → ℝ) → G} (hec : ∀ w, ι (ec w) = exp (ofCoordCLM bs w))

include hι hinj h𝔤 hec in
omit [IsTopologicalGroup G] [DecidableEq ν] in
/-- The derivative of a map into the group, read on the right, has values in the Lie algebra. -/
theorem exists_rightDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → G}
    (hh : DifferentiableAt ℝ (fun v => ι (h v)) 0) :
    ∃ D : E →L[ℝ] (ν → ℝ), HasRightDeriv ι h ((ofCoordCLM bs).comp D) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  obtain ⟨O, U, lg, hO, h1, -, hU0, hlg, hleft, hright⟩ := exists_smoothLog hι hinj h𝔤 bs hec
  have hlg1 : lg 1 = 0 := by simpa using (hleft 0 hU0).2
  set R : E → 𝔸 := fun v => ι (h v) * ι (h 0)⁻¹ with hR
  have hRd : DifferentiableAt ℝ R 0 := hh.mul_const _
  have hR0 : R 0 = 1 := by
    show ι (h 0) * ι (h 0)⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  have hlgd : DifferentiableAt ℝ lg (R 0) :=
    (hlg.contDiffAt (hO.mem_nhds (hR0 ▸ h1))).differentiableAt (by simp)
  set D := fderiv ℝ (fun v => lg (R v)) 0
  have hD : HasFDerivAt (fun v => lg (R v)) D 0 := (hlgd.comp (0 : E) hRd).hasFDerivAt
  refine ⟨D, ?_⟩
  have he : HasFDerivAt (fun v => exp (ofCoordCLM bs (lg (R v)))) ((ofCoordCLM bs).comp D) 0 := by
    have h₁ := (ofCoordCLM bs).hasFDerivAt.comp (0 : E) hD
    have h₂ : HasFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (ofCoordCLM bs (lg (R 0))) := by
      rw [hR0, hlg1, map_zero]
      exact (hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).hasFDerivAt
    exact (h₂.comp (0 : E) h₁).congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  have hev : ∀ᶠ v in 𝓝 (0 : E), exp (ofCoordCLM bs (lg (R v))) = R v := by
    filter_upwards [hRd.continuousAt.preimage_mem_nhds (hO.mem_nhds (hR0 ▸ h1))] with v hv
    have hv' : ι (h v * (h 0)⁻¹) ∈ O := by rw [map_mul]; exact hv
    have hR' := (hright _ hv').2
    rw [show R v = ι (h v * (h 0)⁻¹) from (map_mul ι _ _).symm, ← hec, hR']
  have hR' : HasFDerivAt R ((ofCoordCLM bs).comp D) 0 :=
    he.congr_of_eventuallyEq (hev.mono fun v hv => hv.symm)
  refine ((hR'.mul_const' (ι (h 0))).congr_of_eventuallyEq
    (Eventually.of_forall fun v => ?_)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  · show ι (h v) = ι (h v) * ι (h 0)⁻¹ * ι (h 0)
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  · simp

variable (hO : ∀ p, adMatrix h𝔤 bs p * (adMatrix h𝔤 bs p)ᵀ = 1)

omit [IsTopologicalGroup G] in
include hι hinj h𝔤 hec hO in
/-- **The derivative of the exponential in coordinates**, read on the right: the absolute value of
its determinant is the density of the Haar measure. -/
theorem exists_expDeriv (Y : ν → ℝ) : ∃ D : (ν → ℝ) →L[ℝ] (ν → ℝ),
    HasRightDeriv ι (fun δ => ec (Y + δ)) ((ofCoordCLM bs).comp D) ∧
      |D.det| = coordDensity bs Y := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hfd : HasFDerivAt (fun δ => ι (ec (Y + δ)))
      ((fderiv ℝ exp (ofCoordCLM bs Y)).comp (ofCoordCLM bs)) 0 := by
    have h₁ : HasFDerivAt (fun δ => ofCoordCLM bs (Y + δ)) (ofCoordCLM bs) 0 :=
      ((ofCoordCLM bs).hasFDerivAt.comp (0 : ν → ℝ) ((hasFDerivAt_id 0).const_add Y)).congr_fderiv
        (ContinuousLinearMap.comp_id _)
    have h₂ : HasFDerivAt (exp : 𝔸 → 𝔸) (fderiv ℝ exp (ofCoordCLM bs Y))
        (ofCoordCLM bs (Y + 0)) := by
      rw [add_zero]
      exact (exp_analytic (𝕂 := ℝ) _).differentiableAt.hasFDerivAt
    exact (h₂.comp (0 : ν → ℝ) h₁).congr_of_eventuallyEq (Eventually.of_forall fun δ => hec _)
  obtain ⟨D, hD⟩ := exists_rightDeriv hι hinj h𝔤 bs hec hfd.differentiableAt
  refine ⟨D, hD, ?_⟩
  have huniq := hfd.unique hD
  set p := ec (Y + 0) with hp
  have hexp : exp (-(ofCoordCLM bs Y)) = ι p⁻¹ := by
    have h1 : ι p * ι p⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [← mul_one (exp (-(ofCoordCLM bs Y))), ← h1, ← mul_assoc, hp, hec, add_zero,
      exp_neg_mul_exp, one_mul]
  set M := ((adMatrix h𝔤 bs p⁻¹).mulVecLin).comp D.toLinearMap with hM
  have key : (dexpLeft 𝔤 (bs.equivFun.symm Y)).toLinearMap =
      bs.equivFun.symm.toLinearMap ∘ₗ M ∘ₗ bs.equivFun.toLinearMap := by
    refine LinearMap.ext fun X => ?_
    have hX : (X : 𝔸) = ofCoordCLM bs (bs.equivFun X) := by
      show (X : 𝔸) = ((bs.equivFun.symm (bs.equivFun X) : 𝔤) : 𝔸)
      rw [LinearEquiv.symm_apply_apply]
    have h' := congrArg (fun L => L (bs.equivFun X)) huniq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply'] at h'
    show proj 𝔤 (exp (-((bs.equivFun.symm Y : 𝔤) : 𝔸)) *
      fderiv ℝ exp ((bs.equivFun.symm Y : 𝔤) : 𝔸) (X : 𝔸)) = _
    rw [show ((bs.equivFun.symm Y : 𝔤) : 𝔸) = ofCoordCLM bs Y from rfl, hexp, hX, h',
      ← mul_assoc]
    have hc : ι p⁻¹ * ofCoordCLM bs (D (bs.equivFun X)) * ι p =
        conjCLM ι p⁻¹ (ofCoordCLM bs (D (bs.equivFun X))) := by
      rw [conjCLM_apply, inv_inv]
    rw [show ec (Y + 0) = p from rfl, hc, conjCLM_ofCoord h𝔤 bs]
    exact proj_apply 𝔤 _
  have hdet := congrArg (fun L => |LinearMap.det L|) key
  have hconj := LinearMap.det_conj M bs.equivFun.symm
  simp only [LinearEquiv.symm_symm] at hconj
  simp only [hconj] at hdet
  rw [hM, LinearMap.det_comp, abs_mul, ← Matrix.toLin'_apply', LinearMap.det_toLin',
    SymplecticVolume.abs_det_eq_one (hO _), one_mul] at hdet
  exact hdet.symm

end WittenVolume
