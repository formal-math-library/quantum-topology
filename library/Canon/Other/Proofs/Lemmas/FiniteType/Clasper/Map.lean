import Canon.Other.Proofs.FiniteType.Clasper.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local

/-!
# Carrying a graph clasper by an open embedding

An injective local diffeomorphism that preserves orientation carries the charts of a graph clasper
to those of a graph clasper with the same constituents and edges.

## Main definitions

* `Canon.GraphClasper.map`
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

namespace Canon

open Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] {J : ModelWithCorners ℝ E H}
  {J' : ModelWithCorners ℝ E H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J' ∞ N]
  {o : ManifoldOrientation J M} {o' : ManifoldOrientation J' N} {f : M → N}

/-- A positive embedding followed by an orientation-preserving smooth open embedding is one. -/
theorem Clasper.IsPositiveEmbeddingOn.comp {U : Set (EuclideanSpace ℝ (Fin 3))}
    {e : EuclideanSpace ℝ (Fin 3) → M} (he : IsPositiveEmbeddingOn o U e) (hU : IsOpen U)
    (hf : IsOpenEmbedding f) (hs : ContMDiff J J' ∞ f) (ho : IsOrientationPreserving o o' f) :
    IsPositiveEmbeddingOn o' U (f ∘ e) := by
  obtain ⟨h1, h2, h3, h4⟩ := he
  refine ⟨hf.comp h1, hs.comp_contMDiffOn h2, h3, fun p hp => ?_⟩
  obtain ⟨_, h⟩ := ho (e p)
  have hd : MDifferentiableAt (𝓡 3) J e p :=
    ((h2 p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  rw [differential_comp ((hs _).mdifferentiableAt (by simp)) hd]
  exact (h fun i => differential (𝓡 3) J e p
    (EuclideanSpace.single (Fin.cast h3 i) (1 : ℝ))).1 (h4 p hp)

/-- The domain of every chart of a constituent is open. -/
theorem Clasper.Constituent.isOpen_chartDomain (k : Constituent) : IsOpen k.domain := by
  cases k <;> try exact isOpen_univ
  exact (isOpen_ne.preimage (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p
      0)).union
    (isOpen_ne.preimage (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1))

/-- The image of a graph clasper under an orientation-preserving smooth open embedding. -/
def GraphClasper.map (G : GraphClasper o) (hf : IsOpenEmbedding f) (hs : ContMDiff J J' ∞ f)
    (ho : IsOrientationPreserving o o' f) : GraphClasper o' where
  numConstituents := G.numConstituents
  numEdges := G.numEdges
  kind := G.kind
  endEquiv := G.endEquiv
  constituentChart v := f ∘ G.constituentChart v
  edgeChart e := f ∘ G.edgeChart e
  constituentChart_isPositiveEmbeddingOn v :=
    (G.constituentChart_isPositiveEmbeddingOn v).comp (Constituent.isOpen_chartDomain _) hf hs ho
  edgeChart_isPositiveEmbeddingOn e :=
    (G.edgeChart_isPositiveEmbeddingOn e).comp isOpen_univ hf hs ho
  constituents_disjoint v w hvw := by
    show Disjoint _ _
    rw [image_comp, image_comp]
    exact (disjoint_image_iff hf.injective).2 (G.constituents_disjoint hvw)
  edges_disjoint e e' hee := by
    show Disjoint _ _
    rw [image_comp, image_comp]
    exact (disjoint_image_iff hf.injective).2 (G.edges_disjoint hee)
  joined x := (G.joined x).imp fun _ h p hp => congrArg f (h p hp)
  inter_subset v e := by
    rw [image_comp, image_comp, ← image_inter hf.injective]
    refine (image_mono (G.inter_subset v e)).trans (subset_of_eq ?_)
    simp only [image_iUnion, image_comp]

/-- The neighbourhood of the image clasper is the image of the neighbourhood. -/
theorem GraphClasper.region_map (G : GraphClasper o) (hf : IsOpenEmbedding f)
    (hs : ContMDiff J J' ∞ f) (ho : IsOrientationPreserving o o' f) :
    (G.map hf hs ho).region = f '' G.region := by
  simp only [GraphClasper.region, GraphClasper.map, image_union, image_iUnion, image_comp]

end Canon
