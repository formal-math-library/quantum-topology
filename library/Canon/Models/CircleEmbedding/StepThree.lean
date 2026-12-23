import Canon.Models.CircleEmbedding.Prelude

namespace KnotEmbedding

open Function Set Real Topology Manifold
open scoped ContDiff Manifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A smooth immersion at `x`, from a manifold modelled on a normed space into a normed space,
has injective manifold derivative at `x`. -/
theorem injective_mfderiv_of_isImmersionAt {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] {f : M → E'} {x : M}
    (h : IsImmersionAt 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f x) :
    Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x) := by
  set φ := h.domChart
  set ψ := h.codChart
  have hφA : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) h.domChart_mem_maximalAtlas
  have hψA : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 1 E' :=
    IsManifold.maximalAtlas_subset_of_le (by simp) h.codChart_mem_maximalAtlas
  have hφd : φ.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨fun y hy => (mdifferentiableAt_of_mem_maximalAtlas hφA hy).mdifferentiableWithinAt,
      fun y hy => (mdifferentiableAt_symm_of_mem_maximalAtlas hφA hy).mdifferentiableWithinAt⟩
  let L : E →L[ℝ] E' :=
    (h.equiv : E × h.complement →L[ℝ] E').comp (ContinuousLinearMap.inl ℝ E h.complement)
  have hL : Injective L := fun a b hab => congrArg Prod.fst (h.equiv.injective hab)
  have hEq : ∀ y ∈ φ.source, ψ (f y) = L (φ y) := by
    intro y hy
    have hy' : φ.extend 𝓘(ℝ, E) y ∈ (φ.extend 𝓘(ℝ, E)).target :=
      (φ.extend 𝓘(ℝ, E)).map_source (by rwa [φ.extend_source])
    have := h.writtenInCharts hy'
    simp only [comp_apply, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, id_eq,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm] at this
    rw [show h.domChart.symm (φ y) = y from φ.left_inv hy] at this
    exact this
  have hloc : ψ ∘ f =ᶠ[𝓝 x] L ∘ φ :=
    Filter.eventually_of_mem (φ.open_source.mem_nhds h.mem_domChart_source) hEq
  have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x := h.contMDiffAt.mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E') ψ (f x) :=
    mdifferentiableAt_of_mem_maximalAtlas hψA h.mem_codChart_source
  have hφx : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x := hφd.mdifferentiableAt h.mem_domChart_source
  have e1 := mfderiv_comp x hψ hf
  have e2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (ψ ∘ f) x = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (L ∘ φ) x :=
    hloc.mfderiv_eq
  have e3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (L ∘ φ) x =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') L (φ x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x) :=
    mfderiv_comp x L.mdifferentiableAt hφx
  have e4 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') L (φ x) = L := L.hasMFDerivAt.mfderiv
  have key : ∀ u, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψ (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x u) =
      L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x u) := fun u => by
    have := congrArg (fun T => T u) (e1.symm.trans (e2.trans e3))
    simp only [e4, ContinuousLinearMap.comp_apply] at this
    exact this
  intro v w hvw
  exact (hφd.mfderiv_bijective h.mem_domChart_source).1 (hL (by rw [← key, ← key, hvw]))

/-- Step 3, at a point, proved. -/
theorem immersionAtInjective : ImmersionAtInjective :=
  fun _ _ h => injective_mfderiv_of_isImmersionAt h

/-- Step 3, proved. -/
theorem immersionInjective : ImmersionInjective :=
  immersionInjective_of immersionAtInjective

end KnotEmbedding
