import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Transport
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Orientable atlases along homeomorphisms and on open subsets

A topological space that is homeomorphic to an orientable `C¹` manifold over the half-space of
dimension 3 has itself an atlas of class `C¹` over that half-space for which it is orientable,
and so has every open subset of such a manifold. These are the facts behind the statement that
being an orientable 3-manifold is a property of the homeomorphism type, with the atlas written
out.
-/

open scoped Manifold Topology ContDiff

namespace Manifold

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- A space homeomorphic to an orientable `C¹` manifold over the half-space of dimension 3 has an
atlas of class `C¹` over that half-space for which it is orientable: the atlas carried over by
the homeomorphism. -/
theorem exists_isOrientable_of_homeomorph [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) 1 M] (h : M ≃ₜ M') (hM : IsOrientableB (𝓡∂ 3) M) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) M') (_ : IsManifold (𝓡∂ 3) 1 M'),
      IsOrientableB (𝓡∂ 3) M' := by
  obtain ⟨o⟩ := hM
  let cs' : ChartedSpace (EuclideanHalfSpace 3) M' :=
    h.isLocalHomeomorph.chartedSpace h.surjective
  have hman' : IsManifold (𝓡∂ 3) 1 M' :=
    isManifold_chartedSpace h.isLocalHomeomorph h.surjective
      (hasContMDiffTransitions_of_injective h.injective)
  have hld : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) 1 h :=
    isLocalDiffeomorph_chartedSpace h.isLocalHomeomorph h.surjective
      (hasContMDiffTransitions_of_injective h.injective)
  refine ⟨cs', hman', ?_⟩
  obtain ⟨o', -⟩ := (Orientation.existsUnique_preserves_of_isLocalDiffeomorph le_rfl o hld
    h.surjective fun x y hxy => ⟨id, h.injective hxy, Filter.Eventually.of_forall fun _ => rfl,
      mdifferentiableAt_id, o.preservesAt_id x⟩).exists
  exact ⟨o'⟩

/-- An open subset of an orientable `C¹` manifold over the half-space of dimension 3 is
orientable for the atlas of the restricted charts. -/
theorem exists_isOrientable_of_isOpen [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) 1 M] (hM : IsOrientableB (𝓡∂ 3) M) {U : Set M} (hU : IsOpen U) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) U) (_ : IsManifold (𝓡∂ 3) 1 U),
      IsOrientableB (𝓡∂ 3) U := by
  obtain ⟨o⟩ := hM
  exact ⟨inferInstanceAs (ChartedSpace (EuclideanHalfSpace 3) (⟨U, hU⟩ : TopologicalSpace.Opens M)),
    inferInstanceAs (IsManifold (𝓡∂ 3) 1 (⟨U, hU⟩ : TopologicalSpace.Opens M)),
    ⟨o.restrictOpens ⟨U, hU⟩⟩⟩

end Manifold
