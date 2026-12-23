/-
Two smooth structures on one space for which the same map is an immersion.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Smooth structures making a map an immersion

Let a space carry two smooth structures and let a map to a finite-dimensional vector space be
smooth at a point for both, with injective derivative for the second. If the second has no
boundary, the identity from the first to the second is smooth at the point.

## Main results

* `Manifold.contMDiffAt_id_of_injective_mfderiv`.
-/

open Filter Set Function
open scoped Manifold ContDiff Topology

namespace Manifold

variable {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K}
  {F' K' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace K']
  {J' : ModelWithCorners ℝ F' K'} [J'.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace K P] [ChartedSpace K' P]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- If a map to a finite-dimensional vector space is smooth at `p` for two smooth structures on
one space and its derivative for the second, which has no boundary, is injective, then the
identity from the first structure to the second is smooth at `p`. -/
theorem contMDiffAt_id_of_injective_mfderiv {φ : P → V} {p : P}
    (h : ContMDiffAt J 𝓘(ℝ, V) ∞ φ p) (h' : ContMDiffAt J' 𝓘(ℝ, V) ∞ φ p)
    (hinj : Injective (mfderiv J' 𝓘(ℝ, V) φ p)) :
    ContMDiffAt J J' ∞ (fun q : P => q) p := by
  set c := extChartAt J' p with hc
  set Ψ : F' → V := φ ∘ c.symm with hΨ
  have hΨc : ContDiffAt ℝ ∞ Ψ (c p) := by
    have := (contMDiffAt_iff.1 h').2
    simpa [J'.range_eq_univ, contDiffWithinAt_univ, hΨ, hc, Function.comp_def,
      chartAt_self_eq] using this
  have hL : mfderiv J' 𝓘(ℝ, V) φ p = fderiv ℝ Ψ (c p) := by
    rw [(h'.mdifferentiableAt (by simp)).mfderiv, J'.range_eq_univ, fderivWithin_univ]
    rfl
  let L : F' →ₗ[ℝ] V := (fderiv ℝ Ψ (c p) : F' →L[ℝ] V)
  have hLinj : Injective L := by
    intro u w huw
    refine hinj ?_
    rw [hL]
    exact huw
  have : FiniteDimensional ℝ F' := FiniteDimensional.of_injective L hLinj
  have : CompleteSpace F' := FiniteDimensional.complete ℝ F'
  obtain ⟨A, hA⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hLinj)
  let A' : V →L[ℝ] F' := LinearMap.toContinuousLinearMap A
  have hd : HasFDerivAt (fun z => A' (Ψ z))
      ((ContinuousLinearEquiv.refl ℝ F' : F' ≃L[ℝ] F') : F' →L[ℝ] F') (c p) := by
    refine (A'.hasFDerivAt.comp (c p) (hΨc.differentiableAt (by simp)).hasFDerivAt).congr_fderiv ?_
    ext v
    exact LinearMap.congr_fun hA v
  have hg : ContDiffAt ℝ ∞ (fun z => A' (Ψ z)) (c p) := A'.contDiff.contDiffAt.comp _ hΨc
  set k := hg.localInverse hd (by simp)
  have hk : ContDiffAt ℝ ∞ k (A' (Ψ (c p))) := hg.to_localInverse hd (by simp)
  have hΨφ : ∀ q ∈ c.source, Ψ (c q) = φ q := fun q hq => by
    rw [hΨ, comp_apply, c.left_inv hq]
  have heq : ∀ᶠ q in 𝓝 p, k (A' (φ q)) = c q := by
    have h1 : ∀ᶠ z in 𝓝 (c p), k (A' (Ψ z)) = z :=
      (hg.hasStrictFDerivAt' hd (by simp)).eventually_left_inverse
    filter_upwards [(continuousAt_extChartAt (I := J') p).tendsto.eventually h1,
      extChartAt_source_mem_nhds (I := J') p] with q hq hqs
    rw [← hΨφ q hqs]
    exact hq
  rw [contMDiffAt_iff_target]
  refine ⟨continuousAt_id, ?_⟩
  have h2 : ContMDiffAt J 𝓘(ℝ, F') ∞ (fun q : P => k (A' (φ q))) p := by
    have hk' : ContDiffAt ℝ ∞ k (A' (φ p)) := hΨφ p (mem_extChartAt_source p) ▸ hk
    exact hk'.contMDiffAt.comp p (A'.contMDiff.contMDiffAt.comp p h)
  exact h2.congr_of_eventuallyEq (heq.mono fun q hq => hq.symm)

end Manifold
