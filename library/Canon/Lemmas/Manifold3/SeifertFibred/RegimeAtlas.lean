/-
Orientable 3-manifolds as topological spaces: the atlas does not matter.
-/
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold3.SeifertFibred.Regime
import Canon.Lemmas.Manifold.OrientationAtlas
import Mathlib.Topology.Instances.Shrink

/-!
# Orientable 3-manifolds and the choice of an atlas

`Manifold3.IsOrientableManifold M` asks for some `C¹` atlas over the half-space of dimension 3
with an orientation.  Since orientability does not depend on the atlas
(`Manifold.isOrientable_of_isOrientable`), for a space that already carries a `C¹` structure
over the half-space, with or without boundary, it is the orientability of that structure.

* `Manifold3.IsOrientableManifold.isOrientable`: an orientable 3-manifold is orientable for
  every `C¹` structure over the half-space of dimension 3 that it carries.
* `Manifold3.isOrientableManifold_iff_isOrientable`: the resulting characterisation.
-/

open scoped Manifold Topology ContDiff

namespace Manifold3

/-- An orientable 3-manifold in the lowest universe is orientable for every `C¹` structure. -/
private theorem IsOrientableManifold.isOrientable_aux {M : Type} [TopologicalSpace M]
    [cs₂ : ChartedSpace (EuclideanHalfSpace 3) M] [hman₂ : IsManifold (𝓡∂ 3) 1 M]
    (h : IsOrientableManifold M) : Manifold.IsOrientableB (𝓡∂ 3) M := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨ht2, -, cs, hman, ho⟩ := h
  exact @Manifold.isOrientable_of_isOrientable M _ ht2
    (EuclideanSpace ℝ (Fin 3)) _ _ _ (EuclideanHalfSpace 3) _ (𝓡∂ 3) cs hman
    (EuclideanSpace ℝ (Fin 3)) _ _ _ (EuclideanHalfSpace 3) _ (𝓡∂ 3) cs₂ hman₂ hn rfl ho

variable {M : Type*} [TopologicalSpace M]

/-- An orientable 3-manifold is orientable for every `C¹` structure over the half-space of
dimension 3 that it carries: the atlas does not matter. -/
theorem IsOrientableManifold.isOrientable [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) 1 M] (h : IsOrientableManifold M) :
    Manifold.IsOrientableB (𝓡∂ 3) M := by
  have := h.t2Space
  have := h.secondCountableTopology
  obtain ⟨b, hc, -, hb⟩ := TopologicalSpace.exists_countable_basis M
  have := hc.to_subtype
  have : Small.{0} M := small_of_injective (f := fun x (i : b) => x ∈ (i : Set M)) fun x y h =>
    inseparable_iff_eq.1 (hb.inseparable_iff.2 fun U hU => iff_of_eq (congrFun h ⟨U, hU⟩))
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ := e.chartedSpacePullback (H := EuclideanHalfSpace 3)
  have := e.isManifold_pullback (𝓡∂ 3) 1
  let Φ := (e.diffeomorphPullback (𝓡∂ 3) 1).symm
  exact (h.of_homeomorph e.symm).isOrientable_aux.of_bijective_mfderiv Φ.contMDiff
    fun x => (Φ.isLocalDiffeomorph x).bijective_mfderiv one_ne_zero

/-- A Hausdorff, second countable space with a `C¹` structure over the half-space of dimension 3
is an orientable 3-manifold exactly when that structure is orientable. -/
theorem isOrientableManifold_iff_isOrientable [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M] :
    IsOrientableManifold M ↔ Manifold.IsOrientableB (𝓡∂ 3) M :=
  ⟨fun h => h.isOrientable, IsOrientableManifold.of_isOrientable⟩

end Manifold3
