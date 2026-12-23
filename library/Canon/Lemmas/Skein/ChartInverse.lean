/-
Orientation-preserving parametrisations by three-space.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.SpaceLocalDiffeomorph
import Canon.Lemmas.Skein.WideStrip

/-!
# Orientation-preserving parametrisations by `ℝ³`

## Main results

* `Skein.CoreTube.isOpen_range_of_preserves`: the range is open.
* `Skein.CoreTube.contMDiffOn_invFunOn_of_preserves`: the inverse is smooth on it.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.CoreTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ι : EuclideanSpace ℝ (Fin 3) → M}

/-- The range of a smooth orientation-preserving map of `ℝ³` is open. -/
theorem isOpen_range_of_preserves (hι : ContMDiff (𝓡 3) I ∞ ι)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o ι) : IsOpen (range ι) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, rfl⟩
  have hloc := isLocalDiffeomorphAt_of_preserves hι ho x
  refine mem_of_superset (hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source)
    fun y hy => ⟨hloc.localInverse y, hloc.localInverse_right_inv hy⟩

/-- The inverse of a smooth injective orientation-preserving map of `ℝ³` is smooth on its
range. -/
theorem contMDiffOn_invFunOn_of_preserves (hι : ContMDiff (𝓡 3) I ∞ ι)
    (hinj : Function.Injective ι) (ho : (Manifold.Orientation.euclidean 3).Preserves o ι) :
    ContMDiffOn I (𝓡 3) ∞ (Function.invFunOn ι univ) (range ι) := by
  rintro _ ⟨x, rfl⟩
  have hloc := isLocalDiffeomorphAt_of_preserves hι ho x
  refine (hloc.localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source] with y hy
  have e : ι (hloc.localInverse y) = y := hloc.localInverse_right_inv hy
  have h : ι (Function.invFunOn ι univ y) = y := Function.invFunOn_eq ⟨_, mem_univ _, e⟩
  exact hinj (h.trans e.symm)

end Skein.CoreTube
