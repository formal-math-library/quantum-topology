import Canon.Lemmas.MicrolocalSheaf.LineSheaves
import Canon.Geometry.Manifold.Symplectic.ExactLagrangian
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Test functions on the line

The coordinate of a covector on the line, the sign of a `C¹` function near a simple zero, and the
supported stalks of the sheaves `k_Z` that these test functions see.
-/

universe w

open CategoryTheory Limits TopologicalSpace Opposite Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace MicrolocalSheaf

/-- The coordinate `ξ` of a covector `(x, ξ)` on the line. -/
def coord (p : Manifold.CotangentBundle 𝓘(ℝ, ℝ) ℝ) : ℝ :=
  let ξ : ℝ →L[ℝ] ℝ := p.2
  ξ 1

/-- The coordinate of a covector is continuous. -/
theorem continuous_coord : Continuous coord := by
  let fibre : Manifold.CotangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ →L[ℝ] ℝ := fun p => p.2
  have h : Continuous fibre := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have h := ((trivializationAt (ℝ →L[ℝ] ℝ)
      (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] Bundle.Trivial ℝ ℝ x) p.proj).continuousAt
        FiberBundle.mem_trivializationAt_proj_source).snd
    convert h using 1
    funext q
    rw [hom_trivializationAt]
    ext
    simp [fibre, Bundle.Trivialization.continuousLinearMap_apply]
    rfl
  exact h.clm_apply continuous_const

/-- The base point of a covector is continuous. -/
theorem continuous_covector_proj :
    Continuous fun p : Manifold.CotangentBundle 𝓘(ℝ, ℝ) ℝ => p.proj :=
  FiberBundle.continuous_proj (ℝ →L[ℝ] ℝ)
    fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] Bundle.Trivial ℝ ℝ x

/-- The coordinate of a differential is the derivative. -/
theorem coord_mk_mfderiv (φ : ℝ → ℝ) (x : ℝ) :
    coord (⟨x, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ x⟩ : Manifold.CotangentBundle 𝓘(ℝ, ℝ) ℝ) =
      deriv φ x := by
  simp only [coord, mfderiv_eq_fderiv]
  exact fderiv_apply_one_eq_deriv

/-- Near a zero where its derivative is not zero, a `C¹` function has the sign of its
linearisation. -/
theorem exists_ball_sign {φ : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O)
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 φ O) {x : ℝ} (hx : x ∈ O) (h0 : φ x = 0)
    (hd : deriv φ x ≠ 0) :
    ∃ δ > 0, Metric.ball x δ ⊆ O ∧
      ∀ y ∈ Metric.ball x δ, (φ y < 0 ↔ deriv φ x * (y - x) < 0) := by
  have hC := contMDiffOn_iff_contDiffOn.1 hφ
  have hcont : ContinuousAt (deriv φ) x :=
    (ContDiffOn.continuousOn_deriv_of_isOpen hC hO le_rfl).continuousAt (hO.mem_nhds hx)
  rcases hd.lt_or_gt with hn | hp
  · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem (hO.mem_nhds hx) (hcont.preimage_mem_nhds (Iio_mem_nhds hn)))
    have hmono : StrictAntiOn φ (Metric.ball x δ) :=
      strictAntiOn_of_deriv_neg (convex_ball x δ) (hC.continuousOn.mono fun y hy => (hsub hy).1)
        fun y hy => (hsub (interior_subset hy)).2
    refine ⟨δ, hδ, fun y hy => (hsub hy).1, fun y hy => ?_⟩
    rw [← h0, hmono.lt_iff_gt hy (Metric.mem_ball_self hδ)]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem (hO.mem_nhds hx) (hcont.preimage_mem_nhds (Ioi_mem_nhds hp)))
    have hmono : StrictMonoOn φ (Metric.ball x δ) :=
      strictMonoOn_of_deriv_pos (convex_ball x δ) (hC.continuousOn.mono fun y hy => (hsub hy).1)
        fun y hy => (hsub (interior_subset hy)).2
    refine ⟨δ, hδ, fun y hy => (hsub hy).1, fun y hy => ?_⟩
    rw [← h0, hmono.lt_iff_lt hy (Metric.mem_ball_self hδ)]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩

variable {k : Type} [Ring k]
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) (TopCat.of ℝ))]

/-- The supported stalk of `k_Z` at a point of `Z` is nonzero when `Ω` misses `Z`. -/
theorem not_supportStalkVanishes_lineSheaf [Nontrivial k] {Z : Set ℝ}
    {Ω : Opens (TopCat.of ℝ)} {x : ℝ} (hx : x ∈ Z) (h : ∀ z ∈ Z, z ∉ Ω) :
    ¬ SupportStalkVanishes Ω x ((DerivedCategory.singleFunctor _ 0).obj (lineSheaf k Z)) := by
  refine not_supportStalkVanishes_of_section (V := ⊤) trivial (lineSection Z ⊤ 1) ?_ ?_
  · rw [map_lineSection]
    exact lineSection_eq_zero _ _ _ fun z hz hzV => h z hz hzV.2
  · intro W hW hxW
    rw [map_lineSection]
    exact lineSection_ne_zero _ _ one_ne_zero hx hxW

end MicrolocalSheaf
