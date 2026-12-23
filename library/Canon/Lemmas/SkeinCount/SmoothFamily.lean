/-
Maps which depend smoothly on time.
-/
import Canon.Geometry.Manifold.RiemannSurface.Bordered
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Smooth families of maps

The derivatives of maps which depend smoothly on time are continuous in time.
-/

open Set
open scoped Manifold ContDiff

namespace SkeinsOnBranes

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The maps `Φ t` of an open set depend continuously on `t`, with their derivatives. -/
theorem continuousOn_family {T : Set ℝ} {U : Set E} {Φ : ℝ → E → F} (hT : IsOpen T) (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ ∞ (fun q : ℝ × E => Φ q.1 q.2) (T ×ˢ U)) :
    ContinuousOn (fun q : ℝ × TangentBundle 𝓘(ℝ, E) E => (Φ q.1 q.2.proj,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (Φ q.1) q.2.proj q.2.2 : F))) {q | q.1 ∈ T ∧ q.2.proj ∈ U} := by
  have hTU := hT.prod hU
  have h1 := hΦ.continuousOn_fderiv_of_isOpen hTU (by simp)
  have h2 := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous.comp
    (continuous_snd (X := ℝ) (Y := TangentBundle 𝓘(ℝ, E) E))).continuousOn
      (s := {q | q.1 ∈ T ∧ q.2.proj ∈ U})
  have h3 := continuous_fst.continuousOn.prodMk (continuous_fst.comp_continuousOn h2)
  refine ((hΦ.continuousOn.comp h3 fun q hq => hq).prodMk ((h1.comp h3 fun q hq => hq).clm_apply
    ((continuousOn_const (c := (0 : ℝ))).prodMk (continuous_snd.comp_continuousOn h2)))).congr
      fun q hq => Prod.ext rfl ?_
  have h4 := ((hΦ.contDiffAt (hTU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp
    q.2.proj (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2.proj)
  exact DFunLike.congr_fun h4.hasMFDerivAt.mfderiv _

/-- A smooth map of an open set does not depend on time. -/
theorem continuousOn_standing {T : Set ℝ} {U : Set E} {Φ : E → F} (hT : IsOpen T) (hU : IsOpen U)
    (hΦ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ U) : IsOpen {q : ℝ × E | q.1 ∈ T ∧ q.2 ∈ U} ∧
      ContinuousOn (fun q : ℝ × TangentBundle 𝓘(ℝ, E) E => (Φ q.2.proj,
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ q.2.proj q.2.2 : F))) {q | q.1 ∈ T ∧ q.2.proj ∈ U} :=
  ⟨(hT.preimage continuous_fst).inter (hU.preimage continuous_snd),
    continuousOn_family (Φ := fun _ => Φ) hT hU
      (hΦ.contDiffOn.comp contDiff_snd.contDiffOn fun _ hq => hq.2)⟩

/-- The derivatives of the maps `x ↦ Φ (t, f x)` of a surface depend continuously on `t`. -/
theorem continuous_tangentMap_comp {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {Φ : ℝ × ℂ → E}
    (hΦ : ContDiff ℝ ∞ Φ) {f : S → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f) :
    Continuous fun p : ℝ × TangentBundle (𝓡∂ 2) S =>
      tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (fun x => Φ (p.1, f x)) p.2 := by
  have h0 := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).continuous.comp
    (hf.continuous_tangentMap (by simp))).comp
      (continuous_snd (X := ℝ) (Y := TangentBundle (𝓡∂ 2) S))
  have h1 := (continuous_fst (X := ℝ) (Y := TangentBundle (𝓡∂ 2) S)).prodMk
    (continuous_fst.comp h0)
  refine (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).isInducing.continuous_iff.2
    (((hΦ.continuous.comp h1).prodMk (((hΦ.continuous_fderiv (by simp)).comp h1).clm_apply
      ((continuous_const (y := (0 : ℝ))).prodMk (continuous_snd.comp h0)))).congr
        fun q => Prod.ext rfl ?_)
  have h2 := ((hΦ.differentiable (by simp)) (q.1, f q.2.proj)).hasFDerivAt.comp
    (f q.2.proj) (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 (f q.2.proj))
  have h3 := h2.hasMFDerivAt.comp q.2.proj ((hf.mdifferentiable (by simp)) q.2.proj).hasMFDerivAt
  exact (DFunLike.congr_fun h3.mfderiv q.2.2).symm

end SkeinsOnBranes
