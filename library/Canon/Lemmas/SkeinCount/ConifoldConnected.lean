/-
The resolved conifold is connected.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Conifold
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The resolved conifold is connected

The resolved conifold is a vector bundle over the two-sphere: its points are joined to the zero
section by segments in the fibres.

* `Supplements.isPathConnected_resolvedConifold`: the resolved conifold is path-connected.
* `Supplements.connectedSpace_of_isResolvedConifold`: so is each manifold that it is embedded in.
-/

open ConifoldTransition Set SkeinCount
open scoped ContDiff Manifold Matrix

noncomputable section

namespace Supplements

/-- The unit vectors of `ℝ³`, in coordinates, form a path-connected set. -/
theorem isPathConnected_setOf_dotProduct_self_eq_one :
    IsPathConnected {n : Fin 3 → ℝ | n ⬝ᵥ n = 1} := by
  have h := (isPathConnected_sphere (E := EuclideanSpace ℝ (Fin 3)) (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num) 0 zero_le_one).image (PiLp.continuous_ofLp 2 _)
  convert h using 1
  ext n
  refine ⟨fun hn => ⟨WithLp.toLp 2 n, ?_, rfl⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [dotProduct, ← pow_two] using hn
  · rintro ⟨n, hn, rfl⟩
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hn
    simpa [dotProduct, ← pow_two] using hn

/-- **The resolved conifold is path-connected.** -/
theorem isPathConnected_resolvedConifold : IsPathConnected resolvedConifold := by
  have h1 := isPathConnected_setOf_dotProduct_self_eq_one.image
    (f := fun n => ((n, 0) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))) (by fun_prop)
  have h0 : (fun n => ((n, 0) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))) '' {n | n ⬝ᵥ n = 1} ⊆
      resolvedConifold := image_subset_iff.2 fun n hn => ⟨hn, by simp⟩
  have h2 {x} (hx : x ∈ resolvedConifold) : JoinedIn resolvedConifold (x.1, 0) x := by
    refine JoinedIn.of_segment_subset ?_
    rw [segment_eq_image]
    rintro _ ⟨t, -, rfl⟩
    refine ⟨?_, ?_⟩
    · have h3 : ((1 - t) • (x.1, (0 : Fin 2 → Fin 2 → ℂ)) + t • x).1 = x.1 := by
        simp [← add_smul]
      rw [h3, hx.1]
    · have h3 : ((1 - t) • (x.1, (0 : Fin 2 → Fin 2 → ℂ)) + t • x).1 = x.1 := by
        simp [← add_smul]
      have h4 : Matrix.of ((1 - t) • (x.1, (0 : Fin 2 → Fin 2 → ℂ)) + t • x).2 =
          t • Matrix.of x.2 := by
        simp
      rw [h3, h4, Matrix.mul_smul, hx.2]
  refine isPathConnected_iff.2 ⟨h1.nonempty.mono h0, fun x hx y hy => ?_⟩
  exact (h2 hx).symm.trans (((h1.joinedIn _ (mem_image_of_mem _ hx.1) _
    (mem_image_of_mem _ hy.1)).mono h0).trans (h2 hy))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A manifold that is the resolved conifold is connected. -/
theorem connectedSpace_of_isResolvedConifold
    {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
    {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {σ : SymplecticForm 𝓘(ℝ, E) X}
    (h : IsResolvedConifold η e σ) : ConnectedSpace X := by
  have h1 : IsConnected (e '' univ) := by
    rw [image_univ, h.range_eq]
    exact isPathConnected_resolvedConifold.isConnected
  exact connectedSpace_iff_univ.2 ⟨image_nonempty.1 h1.nonempty,
    h.isSmoothEmbedding.isEmbedding.isInducing.isPreconnected_image.1 h1.isPreconnected⟩

end Supplements
