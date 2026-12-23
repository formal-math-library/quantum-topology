/-
Points with open image under a map of bijective differential are interior points.
-/
import Canon.Lemmas.Manifold.HalfSpaceInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Open images and interior points

If a map from a manifold with boundary into a manifold without boundary is continuously
differentiable with bijective differential at a point and carries its neighbourhoods to
neighbourhoods of the image, the point is an interior point: in charts the map extends to a local
homeomorphism of the whole space, which would carry the half-space to a neighbourhood.

## Main results

* `Manifold.isInteriorPoint_of_nhds_le_map`: the statement.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- A point with bijective differential at which a map into a manifold without boundary is open is
an interior point. -/
theorem isInteriorPoint_of_nhds_le_map {f : M → N} {x : M}
    (hf : ContMDiffAt (𝓡∂ n) J 1 f x) (hbij : Function.Bijective (mfderiv (𝓡∂ n) J f x))
    (hopen : 𝓝 (f x) ≤ map f (𝓝 x)) : (𝓡∂ n).IsInteriorPoint x := by
  set ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin n) with hℓ
  have hℓe₀ : ℓ (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = 1 := by simp [hℓ]
  have hrange : range (𝓡∂ n) = {u | 0 ≤ ℓ u} := range_modelWithCornersEuclideanHalfSpace n
  set e := extChartAt (𝓡∂ n) x
  set κ := extChartAt J (f x)
  set φ : EuclideanSpace ℝ (Fin n) → F := writtenInExtChartAt (𝓡∂ n) J x f
  have hnonneg : ∀ w : M, 0 ≤ ℓ (e w) := fun w => hrange.subset (mem_range_self _)
  have hc : ContDiffWithinAt ℝ 1 φ {u | 0 ≤ ℓ u} (e x) := hrange ▸ (contMDiffAt_iff.1 hf).2
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] F,
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] F) = mfderiv (𝓡∂ n) J f x :=
    ⟨ContinuousLinearEquiv.ofBijective
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] F from mfderiv (𝓡∂ n) J f x)
      (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2), by ext v; rfl⟩
  have hd : HasFDerivWithinAt φ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] F) {u | 0 ≤ ℓ u} (e x) := by
    rw [hA, ← hrange]
    exact (hf.mdifferentiableAt (by simp)).hasMFDerivAt.2
  obtain ⟨ψ, hψ, hψφ, -⟩ :=
    HalfSpace.exists_hasStrictFDerivAt_eqOn ℓ hℓe₀ (hnonneg x) hc hd
  set Θ := hψ.toOpenPartialHomeomorph ψ
  have hΘ : ⇑Θ = ψ := hψ.toOpenPartialHomeomorph_coe
  set V : Set M := (e.source ∩ f ⁻¹' κ.source) ∩ e ⁻¹' Θ.source
  have hV : V ∈ 𝓝 x := inter_mem (inter_mem (extChartAt_source_mem_nhds x)
    (hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f x))))
    ((continuousAt_extChartAt x).preimage_mem_nhds
      (Θ.open_source.mem_nhds hψ.mem_toOpenPartialHomeomorph_source))
  have heq : ∀ w ∈ V, κ (f w) = Θ (e w) := fun w hw => by
    rw [hΘ, hψφ _ (hnonneg w)]
    exact congrArg (κ ∘ f) (e.left_inv hw.1.1).symm
  have h1 : κ '' (f '' V) ∈ 𝓝 (κ (f x)) := by
    rw [← map_extChartAt_nhds_of_boundaryless (f x)]
    exact image_mem_map (hopen (image_mem_map hV))
  have h2 : Θ '' (e '' V) ∈ 𝓝 (Θ (e x)) := by
    rwa [image_image, image_congr heq, ← image_image Θ e, heq x (mem_of_mem_nhds hV)] at h1
  have h3 : e '' V ∈ 𝓝 (e x) := by
    filter_upwards [(Θ.continuousAt hψ.mem_toOpenPartialHomeomorph_source).preimage_mem_nhds h2,
      Θ.open_source.mem_nhds hψ.mem_toOpenPartialHomeomorph_source] with u hu hus
    obtain ⟨w, hw, hwu⟩ := hu
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨v, hv, Θ.injOn hv.2 hus hwu⟩
  exact mem_interior_iff_mem_nhds.2 (mem_of_superset h3 (by
    rintro _ ⟨w, -, rfl⟩
    exact mem_range_self _))

end Manifold
