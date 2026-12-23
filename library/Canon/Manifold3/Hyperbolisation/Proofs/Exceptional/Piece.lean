/-
Manifolds bounded by incompressible tori as toral pieces.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Manifold3.Incompressible
import Canon.Manifold3.ToroidalBoundary
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Manifolds bounded by incompressible tori are toral pieces

* `Manifold3.isToralPiece_of_hasToroidalBoundary`.

This file contains auxiliary lemmas only.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Manifold3

/-- A compact connected orientable irreducible 3-manifold with non-empty π₁-injective boundary of
tori is a toral piece. -/
theorem isToralPiece_of_hasToroidalBoundary {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [ConnectedSpace M] (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) (htori : HasToroidalBoundary M)
    (hne : (TopManifold.boundary 3 M).Nonempty)
    (hinj : IsPi1Injective (TopManifold.boundary 3 M)) :
    NormalSurfaces.TorusUniqueness.IsToralPiece M := by
  have ho := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hor
  have hM := TopManifold.IsTopologicalManifold.ofOther ho.1
  have hbd := hM.boundary_eq_other
  refine ⟨inferInstance, inferInstance, ho, hirr.toOther hM, hbd ▸ hne, fun x hx => ?_,
    hbd ▸ hinj⟩
  rw [← hbd] at hx ⊢
  obtain ⟨k, ⟨h⟩⟩ := htori
  set z : TopManifold.boundary 3 M := ⟨x, hx⟩
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  -- a component of the disjoint union is one of its tori
  let S : Set (Fin k × (Circle × Circle)) := {(h z).1} ×ˢ univ
  have hS : connectedComponent (h z) = S := by
    refine Subset.antisymm (fun w hw => ⟨?_, mem_univ _⟩) ?_
    · exact (isPreconnected_connectedComponent.image Prod.fst
        continuous_fst.continuousOn).subsingleton (mem_image_of_mem _ hw) (mem_image_of_mem _ mem_connectedComponent)
    · exact (isPreconnected_singleton.prod isPreconnected_univ).subset_connectedComponent
        ⟨rfl, mem_univ _⟩
  have hz : h '' connectedComponent z = connectedComponent (h z) := by
    rw [← connectedComponentIn_univ, h.image_connectedComponentIn (mem_univ _),
      image_univ, h.range_coe, connectedComponentIn_univ]
  refine ⟨(((Homeomorph.setCongr (connectedComponentIn_eq_image hx)).trans
    (IsEmbedding.subtypeVal.homeomorphImage (connectedComponent z)).symm).trans
      ((h.image _).trans (Homeomorph.setCongr (hz.trans hS)))).trans ?_⟩
  exact ((Homeomorph.Set.prod _ _).trans (Homeomorph.uniqueProd _ _)).trans
    (Homeomorph.Set.univ _)

end Manifold3
