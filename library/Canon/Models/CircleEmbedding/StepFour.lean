import Canon.Models.CircleEmbedding.PlaneCircle

namespace KnotEmbedding

open Function Set Real Topology Manifold Complex
open scoped ContDiff Manifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "E¹" => EuclideanSpace ℝ (Fin 1)
local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-- A point `z` of the circle lies in the source of the angle chart turned by `z`. -/
theorem mem_angleChartAt_source (z : Circle) : z ∈ (angleChartAt z).source := by
  refine ⟨trivial, ?_⟩
  show ((z⁻¹ * z : Circle) : ℂ) ∈ slitPlane
  rw [inv_mul_cancel, Circle.coe_one]
  exact one_mem_slitPlane

/-- A chart of the smooth maximal atlas of `S¹` is differentiable, and so is its inverse. -/
theorem mdifferentiable_of_mem_maximalAtlas_circle {φ : OpenPartialHomeomorph Circle E¹}
    (hA : φ ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle) : φ.MDifferentiable (𝓡 1) (𝓡 1) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas hA).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas hA).mdifferentiableOn (by simp)⟩

/-- Step 4 at a point, from the straightening of curves: a smooth map `S¹ → ℝ³` with injective
manifold derivative at `z` is a smooth immersion at `z` with complement `ℝ²`. -/
theorem injectiveImmersionAt_of (hS : StraightenCurve) : InjectiveImmersionAt := by
  intro f hf z hinj
  have hA := angleChartAt_mem_maximalAtlas z
  have hz := mem_angleChartAt_source z
  set φ := angleChartAt z
  have hd := mdifferentiable_of_mem_maximalAtlas_circle hA
  have hu₀ : φ z ∈ φ.target := φ.map_source hz
  have hback : φ.symm (φ z) = z := φ.left_inv hz
  have hc : ContDiffOn ℝ ∞ (f ∘ φ.symm) φ.target :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hA))
  have hci : Injective (fderiv ℝ (f ∘ φ.symm) (φ z)) := by
    have hfd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ³) f (φ.symm (φ z)) :=
      hf.mdifferentiable (by simp) _
    have h1 : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ³) f (φ.symm (φ z))) := by
      rw [hback]
      exact hinj
    rw [← mfderiv_eq_fderiv, mfderiv_comp (φ z) hfd (hd.symm.mdifferentiableAt hu₀)]
    exact h1.comp (hd.symm.mfderiv_injective hu₀)
  obtain ⟨ψ, e, hψ, hψs, hev⟩ := hS (f ∘ φ.symm) φ.target (φ z) φ.open_target hu₀ hc hci
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 hev
  have hso := φ.isOpen_inter_preimage hVo
  set φ' := φ.restrOpen _ hso
  have hA' : φ' ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle :=
    φ'.mem_maximalAtlas_of_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hA).mono fun _ h => h.1)
      ((contMDiffOn_symm_of_mem_maximalAtlas hA).mono fun _ h => h.1)
  have hψA : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ³) ∞ ℝ³ :=
    ψ.mem_maximalAtlas_of_contMDiffOn hψ.contMDiffOn hψs.contMDiffOn
  have hfz : f z ∈ ψ.source := by
    have := (hV _ hzV).1
    rwa [comp_apply, hback] at this
  refine IsImmersionAtOfComplement.mk_of_continuousAt hf.continuous.continuousAt e φ' ψ
    ⟨hz, hz, hzV⟩ hfz hA' hψA fun u hu => ?_
  have hu' : u ∈ φ.target ∧ φ.symm u ∈ φ.source ∩ φ ⁻¹' V := by
    simpa [φ'] using hu
  have hφu : φ (φ.symm u) = u := φ.right_inv hu'.1
  have := (hV u (hφu ▸ hu'.2.2)).2
  simpa [φ'] using this

end KnotEmbedding
