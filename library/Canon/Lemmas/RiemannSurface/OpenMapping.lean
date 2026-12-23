import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The open mapping theorem for injective holomorphic maps of Riemann surfaces

A holomorphic map between complex manifolds of dimension one that is injective on an open set
maps that set onto an open set.  This is the open mapping theorem of the plane, read in charts.
-/

noncomputable section

namespace RiemannSurfaceOpenMapping

open Set Filter
open scoped Manifold Topology

/-- A differentiable map of the plane that is injective on an open set maps every neighbourhood
of a point of that set, within the set, onto a neighbourhood of its image. -/
theorem nhds_le_map_nhds_of_injOn {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hinj : InjOn g U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    𝓝 (g z₀) ≤ map g (𝓝 z₀) := by
  refine ((hg.analyticAt (hU.mem_nhds hz₀)).eventually_constant_or_nhds_le_map_nhds).resolve_left
    fun h => ?_
  have h1 : ∀ᶠ z in 𝓝[≠] z₀, False := by
    filter_upwards [(h.and (hU.mem_nhds hz₀)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hne
    exact hne (hinj hz.2 hz₀ hz.1)
  exact (NeBot.ne inferInstance) (eventually_false_iff_eq_bot.1 h1)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) 1 N]

/-- A holomorphic map between complex manifolds of dimension one that is injective on an open set
maps that set onto an open set. -/
theorem isOpen_image_of_mdifferentiableOn_of_injOn {f : M → N} {V : Set M} (hV : IsOpen V)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V) (hinj : InjOn f V) : IsOpen (f '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hy, rfl⟩
  -- the part `W` of `V` around `y` where the charts at `y` and at `f y` can be used
  have hW : IsOpen ((V ∩ f ⁻¹' (chartAt ℂ (f y)).source) ∩ (chartAt ℂ y).source) :=
    (hf.continuousOn.isOpen_inter_preimage hV (chartAt ℂ (f y)).open_source).inter
      (chartAt ℂ y).open_source
  set W := (V ∩ f ⁻¹' (chartAt ℂ (f y)).source) ∩ (chartAt ℂ y).source with hWdef
  have hyW : y ∈ W := ⟨⟨hy, mem_chart_source ℂ (f y)⟩, mem_chart_source ℂ y⟩
  have hWV : W ⊆ V := fun x hx => hx.1.1
  have hWφ : W ⊆ (chartAt ℂ y).source := fun x hx => hx.2
  have hWψ : MapsTo f W (chartAt ℂ (f y)).source := fun x hx => hx.1.2
  -- `f` read in the charts
  have hg := (mdifferentiableOn_iff_of_mem_maximalAtlas' (IsManifold.chart_mem_maximalAtlas y)
    (IsManifold.chart_mem_maximalAtlas (f y)) hWφ hWψ).1 (hf.mono hWV)
  simp only [mfld_simps] at hg
  have hU : IsOpen (chartAt ℂ y '' W) := (chartAt ℂ y).isOpen_image_of_subset_source hW hWφ
  have hval : ∀ x ∈ W, (chartAt ℂ (f y) ∘ f ∘ (chartAt ℂ y).symm) (chartAt ℂ y x) =
      chartAt ℂ (f y) (f x) := fun x hx => by
    simp only [Function.comp_apply, (chartAt ℂ y).left_inv (hWφ hx)]
  have hginj : InjOn (chartAt ℂ (f y) ∘ f ∘ (chartAt ℂ y).symm) (chartAt ℂ y '' W) := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ h
    rw [hval x₁ hx₁, hval x₂ hx₂] at h
    rw [hinj (hWV hx₁) (hWV hx₂) ((chartAt ℂ (f y)).injOn (hWψ hx₁) (hWψ hx₂) h)]
  have hnhds := nhds_le_map_nhds_of_injOn hU hg hginj (mem_image_of_mem _ hyW)
  rw [hval y hyW] at hnhds
  -- the image of `W` in the chart at `f y` is a neighbourhood of the image of `f y`
  have himg : chartAt ℂ (f y) '' (f '' W) ∈ 𝓝 (chartAt ℂ (f y) (f y)) := by
    have h1 := hnhds (image_mem_map (hU.mem_nhds (mem_image_of_mem _ hyW)))
    refine mem_of_superset h1 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨f x, mem_image_of_mem f hx, (hval x hx).symm⟩
  rw [← (chartAt ℂ (f y)).map_nhds_eq (mem_chart_source ℂ (f y)), mem_map] at himg
  refine mem_of_superset (inter_mem himg
    ((chartAt ℂ (f y)).open_source.mem_nhds (mem_chart_source ℂ (f y)))) ?_
  rintro p ⟨⟨_, ⟨x, hx, rfl⟩, hp⟩, hps⟩
  rw [← (chartAt ℂ (f y)).injOn (hWψ hx) hps hp]
  exact mem_image_of_mem f (hWV hx)

end RiemannSurfaceOpenMapping

end
