import Canon.Other.Proofs.Floer.Heegaard.OrientedDiagram
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.OrientedTorus

/-!
# The torus diagram of the oriented three-sphere

A longitude and a meridian on the Clifford torus are a diagram of genus one of the standard `S³`,
with the standard solid torus as the alpha side.
-/

noncomputable section

open Metric Set Function Module Filter Topology
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.Examples

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- The Clifford torus, with the standard solid torus as the alpha side, is an oriented embedding
of the torus diagram in `S³`, given that the two solid tori split it. -/
theorem isOrientedEmbedding_torusDiagram
    (h : IsHeegaardSplitting 1 (range standardTube) (range (planeSwap ∘ standardTube))) :
    torusDiagram.IsOrientedEmbedding standardSphereThree cliffordEmbedding (range standardTube)
      (range (planeSwap ∘ standardTube)) := by
  have hi : range standardTube ∩ range (planeSwap ∘ standardTube) =
      standardTube '' SolidTorus.boundary := by
    rw [← knotExterior_standardTube, inter_comm, isTube_standardTube.knotExterior_inter_range]
  have hi' : standardTube '' SolidTorus.boundary =
      (planeSwap ∘ standardTube) '' SolidTorus.boundary := by
    simp only [SolidTorus.boundary, ← range_comp]
    ext q
    constructor
    · rintro ⟨⟨z, w⟩, rfl⟩
      exact ⟨(w, z), planeSwap_standardTube_boundaryMap w z⟩
    · rintro ⟨⟨z, w⟩, rfl⟩
      exact ⟨(w, z), (planeSwap_standardTube_boundaryMap z w).symm⟩
  have hmem : ∀ q, (0 < tubeSide q → q ∈ range (planeSwap ∘ standardTube) \ range standardTube) ∧
      (tubeSide q < 0 → q ∈ range standardTube \ range (planeSwap ∘ standardTube)) := fun q => by
    have hu : q ∈ range standardTube ∪ range (planeSwap ∘ standardTube) := by
      rw [h.union_eq_univ]; trivial
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · have hno : q ∉ range standardTube := by
        rintro ⟨p, rfl⟩; exact (tubeSide_standardTube p).not_gt hq
      exact ⟨hu.resolve_left hno, hno⟩
    · have hno : q ∉ range (planeSwap ∘ standardTube) := by
        rintro ⟨p, rfl⟩
        rw [comp_apply, tubeSide_planeSwap] at hq
        linarith [tubeSide_standardTube p]
      exact ⟨hu.resolve_right hno, hno⟩
  refine ⟨isSmoothEmbedding_cliffordEmbedding, h, range_cliffordEmbedding.trans hi.symm,
    boundsDiscSystem_solidTorus isTube_standardTube.isEmbedding hi _ fun _ =>
      cliffordEmbedding_alpha,
    boundsDiscSystem_solidTorus (planeSwap.isEmbedding.comp isTube_standardTube.isEmbedding)
      (hi.trans hi') _ fun _ => cliffordEmbedding_beta, fun x => ?_⟩
  obtain ⟨ν, hpos, hneg, hν⟩ := exists_crossing_vector_cliffordEmbedding x
  exact ⟨ν, hpos.mono fun t ht => (hmem _).1 ht, hneg.mono fun t ht => (hmem _).2 ht, hν⟩

end Canon.Floer.Heegaard.Examples

end
