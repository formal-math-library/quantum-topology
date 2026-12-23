import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.Smoothing
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel
import Canon.Other.Proofs.Manifold.FirstCohomology

/-!
# Smooth models of irreducible manifolds

A compact connected orientable irreducible 3-manifold, with or without boundary, is homeomorphic to
a smooth manifold over half-space; non-vanishing of first cohomology passes along homeomorphisms.

## Main results

* `Canon.IsIrreducible.exists_halfSpaceModel`
* `Canon.nontrivial_firstCohomology_of_homeomorph`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- A compact connected orientable irreducible 3-manifold is homeomorphic to a smooth manifold over
half-space. -/
theorem IsIrreducible.exists_halfSpaceModel {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hirr : IsIrreducible M) (hor : IsOrientableManifold 3 M) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X), Nonempty (M ≃ₜ X) := by
  rcases (manifoldBoundary 3 M).eq_empty_or_nonempty with hb | hb
  · obtain ⟨N, -, hN, -⟩ := hirr.exists_smoothModel hor hb
    let := spaceHalfCharts N.carrier
    exact ⟨N.carrier, inferInstance, inferInstance, isManifold_spaceHalfCharts _, hN⟩
  · obtain ⟨P, _, _, _, _, _, _, -, h, hh, -, -, -, -, e, -⟩ := hirr.exists_sideModel hor hb
    obtain ⟨cs, hX, -⟩ := hh.exists_sideManifold
    exact ⟨{x // 0 ≤ h x}, inferInstance, cs, hX, ⟨e⟩⟩

/-- A space homeomorphic to one with non-zero first cohomology has non-zero first cohomology. -/
theorem nontrivial_firstCohomology_of_homeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (h : Nontrivial (FirstCohomology X)) :
    Nontrivial (FirstCohomology Y) := by
  obtain ⟨φ, hφ⟩ := exists_ne (0 : FirstCohomology X)
  refine ⟨⟨φ.comp (singularHomologyMap 1 (e.symm : C(Y, X))), 0, fun h0 => hφ ?_⟩⟩
  ext a
  have ha := DFunLike.congr_fun h0 (singularHomologyMap 1 (e : C(X, Y)) a)
  rwa [AddMonoidHom.comp_apply, ← singularHomologyMap_comp, Homeomorph.symm_comp_toContinuousMap,
    singularHomologyMap_id] at ha

end Canon

end
