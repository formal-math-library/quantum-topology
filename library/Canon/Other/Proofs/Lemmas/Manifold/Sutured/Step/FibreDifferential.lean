import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelPlane
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-!
# Differentials along the fibre of a submersion

A function that is constant near a point on the fibre of a map which is a submersion there has
differential zero on the kernel of the map: Lagrange multipliers, read in a chart.

## Main results

* `Canon.mfderiv_eq_zero_of_eventually_fibre`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The differential of a function that is constant near a point on the fibre of a map which is a
submersion there vanishes along it. -/
theorem mfderiv_eq_zero_of_eventually_fibre {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {h : N → F} {g : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ h)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {x : N}
    (hreg : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, F) h x)) (hg0 : ∀ᶠ y in 𝓝 x, h y = h x → g y = g x)
    {v : TangentSpace (𝓡 3) x} (hv : mfderiv (𝓡 3) 𝓘(ℝ, F) h x v = 0) :
    mvfderiv (𝓡 3) g x v = 0 := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hd : HasStrictFDerivAt (h ∘ e.symm) (fderiv ℝ (h ∘ e.symm) (e x)) (e x) :=
    ((contMDiffOn_iff_contDiffOn.1 (hh.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x)))).contDiffAt
        (e.open_target.mem_nhds (e.map_source hxe))).hasStrictFDerivAt (by simp)
  have hd' : HasStrictFDerivAt (g ∘ e.symm) (fderiv ℝ (g ∘ e.symm) (e x)) (e x) :=
    ((contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x)))).contDiffAt
        (e.open_target.mem_nhds (e.map_source hxe))).hasStrictFDerivAt (by simp)
  have hext : IsLocalExtrOn (g ∘ e.symm) {z | (h ∘ e.symm) z = (h ∘ e.symm) (e x)} (e x) := by
    refine .inl ?_
    have he : ∀ᶠ z in 𝓝 (e x), h (e.symm z) = h x → g (e.symm z) = g x :=
      ((e.tendsto_symm hxe).eventually hg0)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds he] with z
      (hz : h (e.symm z) = h (e.symm (e x))) hz0
    rw [e.left_inv hxe] at hz
    simp [hz0 hz, e.left_inv hxe]
  obtain ⟨Λ, Λ₀, hne, hΛ⟩ := hext.exists_linear_map_of_hasStrictFDerivAt hd hd'
  have hcF : ∀ u : TangentSpace (𝓡 3) x,
      mfderiv (𝓡 3) 𝓘(ℝ, F) h x u = fderiv ℝ (h ∘ e.symm) (e x) u := fun u => by
    rw [((hh x).mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  have hcg : ∀ u : TangentSpace (𝓡 3) x,
      mvfderiv (𝓡 3) g x u = fderiv ℝ (g ∘ e.symm) (e x) u := fun u =>
    Chartwise.mfderiv_eq_fderiv_chartAt ((hg x).mdifferentiableAt (by simp)) u
  have hv' : fderiv ℝ (h ∘ e.symm) (e x) v = 0 := (hcF v).symm.trans hv
  rw [hcg]
  have h1 := hΛ v
  rw [hv', map_zero, zero_add, smul_eq_mul] at h1
  refine (mul_eq_zero.1 h1).resolve_left fun h0 => hne (Prod.ext (LinearMap.ext fun w => ?_) h0)
  obtain ⟨u, hu⟩ := hreg w
  have h2 := hΛ u
  rw [h0, zero_smul, add_zero] at h2
  have : Λ w = 0 := by rw [← hu, hcF]; exact h2
  simpa using this

end Canon

end
