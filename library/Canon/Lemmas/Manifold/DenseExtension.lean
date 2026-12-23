/-
Smooth extension of a map from a dense set.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Smooth extension of a map from a dense set

A map given on a dense subset of a manifold has a smooth extension as soon as it has one near every
point.

## Main result

* `Manifold.exists_contMDiff_of_dense`
-/

open Set
open scoped Manifold ContDiff Topology

namespace Manifold

/-- **Smooth extension of a map from a dense set**: local extensions give a global one. -/
theorem exists_contMDiff_of_dense {E E' H H' M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] {D : Set M} (hD : Dense D) {f : M → Y}
    (h : ∀ x, ∃ (U : Set M) (g : M → Y), IsOpen U ∧ x ∈ U ∧ ContMDiffOn I J ∞ g U ∧
      EqOn g f (U ∩ D)) :
    ∃ g : M → Y, ContMDiff I J ∞ g ∧ EqOn g f D := by
  choose U g hU hx hg he using h
  refine ⟨fun x => g x x, fun x => ?_, fun x hxD => he x ⟨hx x, hxD⟩⟩
  refine ((hg x).congr fun y hy => ?_).contMDiffAt ((hU x).mem_nhds (hx x))
  have h1 : EqOn (g y) (g x) (U y ∩ U x ∩ D) := fun z hz =>
    (he y ⟨hz.1.1, hz.2⟩).trans (he x ⟨hz.1.2, hz.2⟩).symm
  exact h1.of_subset_closure ((hg y).continuousOn.mono inter_subset_left)
    ((hg x).continuousOn.mono inter_subset_right) inter_subset_left
    (hD.open_subset_closure_inter ((hU y).inter (hU x))) ⟨hx y, hy⟩

end Manifold
