/-
Irreducible 3-manifolds and locally flat spheres.
-/
import Canon.Bridge.Proofs.Manifold3.FlatBicollar
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Lemmas.Manifold3.SliceSurface
import Canon.Lemmas.TopManifold.SpunDisc
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Manifold3.Hierarchy.Proofs.First.SimplyConnectedTwoSided
import Canon.Manifold3.Irreducible
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Irreducible 3-manifolds and locally flat spheres

A 3-manifold is irreducible if every sphere in it bounds a ball.  The definition speaks of spheres
with a product neighbourhood, which are the tame ones: every locally flat sphere has one, as it is
simply connected.

## Main results

* `Manifold3.isIrreducible_iff_isProperSubmanifold`
-/

open Metric Set TopManifold Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- A locally flat sphere in a 3-manifold is two-sided. -/
theorem isTwoSided_of_homeomorph_sphere (hM : IsTopologicalManifold 3 M) {S : Set M}
    (hS : IsProperSubmanifold 3 2 S) (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsTwoSided S := by
  have := hM.toOther.t2Space
  have := hM.toOther.secondCountable
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace S := e.toHomotopyEquiv.simplyConnectedSpace
  have hK : IsCompact S := isCompact_iff_compactSpace.2 e.symm.compactSpace
  have hb : boundary 2 S = ∅ := boundary_eq_empty_of_forall_exists_chart fun x =>
    ⟨e.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin 2)) (e x)), by simp⟩
  have h2 : Canon.IsLocallyBicollared S := isLocallyBicollared_of_hasFlatChartAt hS.2.1 fun x hx =>
    (hS.hasFlatChartAt_iff_notMem_boundary hx).2 fun h =>
      (hb.subset ((hS.mem_boundary_subtype_iff ⟨x, hx⟩).2 h)).elim
  have hS' := (hS.isTopologicalManifold hM).toOther
  exact (NormalSurfaces.Haken.Hierarchy.isTwoSided_of_simplyConnected hM.toOther hK
    ⟨hS.2.1, hS', h2.image_manifoldBoundary_eq hS', h2⟩).toManifold3

/-- **A 3-manifold is irreducible if and only if every locally flat 2-sphere in it bounds a
ball.** -/
theorem isIrreducible_iff_isProperSubmanifold (hM : IsTopologicalManifold 3 M) :
    IsIrreducible M ↔ ∀ S : Set M, IsProperSubmanifold 3 2 S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → BoundsBall S := by
  refine ⟨fun h S hS ⟨e⟩ => h.boundsBall_of_isTwoSided (isTwoSided_of_homeomorph_sphere hM hS e) e,
    fun h c hc => ?_⟩
  have := hM.toOther.t2Space
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : IsProperSubmanifold 3 2
      (univ ×ˢ {0} : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)) :=
    isProperSubmanifold_prod_singleton (k := 2) (m := 1)
      (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩)
      ⟨((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
        (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph).toOpenPartialHomeomorph, mem_univ _⟩
  have h2 : range (fun x => c (x, 0)) = c '' (univ ×ˢ {0}) := by
    ext y
    simp
  refine h _ (h2 ▸ h1.image_of_isOpenEmbedding_of_isCompact hc
    (isCompact_univ.prod isCompact_singleton)) ⟨?_⟩
  exact (hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)).toHomeomorph.symm

end Manifold3
