/-
The inverse of flat coordinates on a part of a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatCalculus

/-!
# The inverse of flat coordinates

Functions of the coordinates on a flat region are smooth functions on the three-manifold.

## Main results

* `SeibergWitten.VortexSurface.IsFlatRegion.isOpen_image`: images of open sets.
* `SeibergWitten.VortexSurface.IsFlatRegion.contMDiffAt_invFunOn`: the inverse is smooth.
-/

open Filter Function Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexSurface.IsFlatRegion

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v m : Fin 3 → ℝ}
  {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} (hf : IsFlatRegion e v m D f)
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include hf he

theorem isOpen_image {S : Set (ℝ × ℂ)} (hS : IsOpen S) (hSD : S ⊆ D) : IsOpen (f '' S) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [← (hf.isLocalDiffeomorphAt (he := he) (hSD hp)).map_nhds_eq']
  exact image_mem_map (hS.mem_nhds hp)

/-- **The inverse of flat coordinates** is smooth. -/
theorem contMDiffAt_invFunOn (hinj : InjOn f D) {p : ℝ × ℂ} (hp : p ∈ D) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (invFunOn f D) (f p) := by
  have h := hf.isLocalDiffeomorphAt (he := he) hp
  refine h.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  rw [EventuallyEq, ← h.map_nhds_eq', eventually_map]
  filter_upwards [h.localInverse_eventuallyEq_left, hf.isOpen.mem_nhds hp] with q hq hqD
  exact (hinj.leftInvOn_invFunOn hqD).trans hq.symm

end SeibergWitten.VortexSurface.IsFlatRegion
