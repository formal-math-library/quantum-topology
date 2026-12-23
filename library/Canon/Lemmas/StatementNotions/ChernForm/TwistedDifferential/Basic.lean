/-
First lemmas: the form `dφ ∘ J`.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# The form `dφ ∘ J`: first lemmas
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)

/-- At a local maximum the second derivative is not positive. -/
theorem deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} {r : ℝ} (hg : ContinuousAt g r)
    (h : IsLocalMax g r) : deriv (deriv g) r ≤ 0 := by
  by_contra hlt
  rw [not_le] at hlt
  have hmin := isLocalMin_of_deriv_deriv_pos hlt h.deriv_eq_zero hg
  have hconst : g =ᶠ[𝓝 r] fun _ => g r := (h.and hmin).mono fun x hx => le_antisymm hx.1 hx.2
  rw [hconst.deriv.deriv_eq] at hlt
  simp at hlt

/-- At a local maximum the second derivative is not positive in any direction. -/
theorem fderiv_fderiv_nonpos_of_isLocalMax {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f z)
    (h : IsLocalMax f z) (v : E) : fderiv ℝ (fderiv ℝ f) z v v ≤ 0 := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have hz : z + (0 : ℝ) • v = z := by simp
  have hc : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    simpa only [hz] using (hline 0).continuousAt.tendsto
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (z + t • v) :=
    hc.eventually ((hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp))
  have h1 : deriv (fun t : ℝ => f (z + t • v)) =ᶠ[𝓝 0] fun t => fderiv ℝ f (z + t • v) v := by
    filter_upwards [hd] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (z + t • v) v) (fderiv ℝ (fderiv ℝ f) z v v) 0 := by
    have hf' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) (z + (0 : ℝ) • v) := by
      rw [hz]
      exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0
      (hf'.comp_hasDerivAt (0 : ℝ) (hline 0)))
  have h3 : IsLocalMax (fun t : ℝ => f (z + t • v)) 0 := by
    filter_upwards [hc.eventually h] with t ht
    simpa using ht
  have h4 : deriv (deriv fun t : ℝ => f (z + t • v)) 0 ≤ 0 := deriv_deriv_nonpos_of_isLocalMax
    (ContinuousAt.comp_of_eq hf.continuousAt (hline 0).continuousAt hz) h3
  rwa [h1.deriv_eq, h2.deriv] at h4

end StatementNotions
