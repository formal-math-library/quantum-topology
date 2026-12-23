import Canon.Other.Proofs.FiniteType.Clasper.Surgery
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Charts
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Star
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DiscGluing

/-!
# A clasper in space carried into a disc

An oriented disc in a three-manifold, which may have boundary, carries a graph clasper in space to
one in the disc with the same constituents and edges, and a tame one to a tame one.

## Main definitions

* `Canon.GraphClasper.inDisc`

## Main results

* `Canon.GraphClasper.region_inDisc`
* `Canon.GraphClasper.IsTamingMap.exists_inDisc`
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] {o : ManifoldOrientation J M}
  {g : V → M}

/-- A positive embedding into space, followed by a disc, is a positive embedding. -/
theorem IsOrientedDisc.isPositiveEmbeddingOn_comp (hg : IsOrientedDisc o g) {D : Set V}
    {e : V → V} (hD : IsOpen D) (he : IsPositiveEmbeddingOn (standardOrientation 3) D e) :
    IsPositiveEmbeddingOn o D (g ∘ e) := by
  refine ⟨hg.isOpenEmbedding.comp he.1, fun p hp => ?_, finrank_euclideanSpace_fin, fun p hp => ?_⟩
  · exact ((hg.isLocalDiffeomorph _).contMDiffAt.comp p
      (he.contMDiffAt hD hp)).contMDiffWithinAt
  · obtain ⟨_, hv⟩ := (hg.preservesOrientationAt (e p)).comp (he.preservesOrientationAt hp)
      ((hg.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((he.contMDiffAt hD hp).mdifferentiableAt (by simp))
    exact (hv _).1 (PuncturedSum.isPositiveFrame_single 3 p)

namespace GraphClasper

/-- A graph clasper in space carried into a disc. -/
def inDisc (G : GraphClasper (standardOrientation 3)) (hg : IsOrientedDisc o g) :
    GraphClasper o where
  numConstituents := G.numConstituents
  numEdges := G.numEdges
  kind := G.kind
  endEquiv := G.endEquiv
  constituentChart v := g ∘ G.constituentChart v
  edgeChart e := g ∘ G.edgeChart e
  constituentChart_isPositiveEmbeddingOn v :=
    hg.isPositiveEmbeddingOn_comp (Clasper.Constituent.isOpen_chartDomain _)
      (G.constituentChart_isPositiveEmbeddingOn v)
  edgeChart_isPositiveEmbeddingOn e :=
    hg.isPositiveEmbeddingOn_comp isOpen_univ (G.edgeChart_isPositiveEmbeddingOn e)
  constituents_disjoint v w hvw := by
    simpa only [image_comp, disjoint_image_iff hg.isOpenEmbedding.injective] using
      G.constituents_disjoint hvw
  edges_disjoint e f hef := by
    simpa only [image_comp, disjoint_image_iff hg.isOpenEmbedding.injective] using
      G.edges_disjoint hef
  joined x := (G.joined x).imp fun _ h p hp => congrArg g (h p hp)
  inter_subset v e := by
    rintro _ ⟨⟨p, hp, rfl⟩, q, hq, hpq⟩
    have hm := G.inter_subset v e ⟨mem_image_of_mem _ hp,
      hg.isOpenEmbedding.injective hpq ▸ mem_image_of_mem _ hq⟩
    obtain ⟨j, hj, w, hw, hwp⟩ := mem_iUnion₂.1 hm
    exact mem_iUnion₂.2 ⟨j, hj, w, hw, congrArg g hwp⟩

variable (G : GraphClasper (standardOrientation 3)) (hg : IsOrientedDisc o g)

/-- The neighbourhood of the carried clasper. -/
theorem region_inDisc : (G.inDisc hg).region = g '' G.region := by
  show (⋃ v, (g ∘ G.constituentChart v) '' _) ∪ (⋃ e, (g ∘ G.edgeChart e) '' _) = _
  simp only [image_comp, ← image_iUnion, ← image_union]
  rfl

/-- A half of an edge of the carried clasper. -/
theorem halfEdgeImage_inDisc (i : Fin G.numEdges × Bool) (S : Set V) :
    (G.inDisc hg).halfEdgeImage i S = g '' G.halfEdgeImage i S := by
  show (g ∘ G.constituentChart _) '' _ ∪ (g ∘ G.edgeChart _) '' _ = _
  simp only [image_comp, ← image_union]
  rfl

/-- The carried clasper is admissible when the one in space is. -/
theorem IsAdmissible.inDisc {G : GraphClasper (standardOrientation 3)} (hG : G.IsAdmissible)
    (hg : IsOrientedDisc o g) : (G.inDisc hg).IsAdmissible := hG

variable [T2Space M] {G}

/-- A tame clasper is carried to a tame clasper. -/
theorem IsTamingMap.exists_inDisc {φ : V → V} (hφ : G.IsTamingMap φ) (hG : IsCompact G.region)
    (hg : IsOrientedDisc o g) : ∃ ψ, (G.inDisc hg).IsTamingMap ψ := by
  obtain ⟨τ, σ, hτ, h, hfix⟩ := hφ
  obtain ⟨ψ, hψ, -, hout⟩ := hg.exists_gluing h hG
    (fun i => (hτ.2 i).1.trans interior_subset) hfix
  refine ⟨ψ, _, _, ⟨hψ.link, show ∀ i : Fin G.numEdges × Bool, _ from fun i => ?_⟩, hψ,
    fun x hx => hout x (region_inDisc G hg ▸ hx)⟩
  refine ⟨?_, ?_, fun z t ht => ?_⟩
  · rw [range_comp, region_inDisc]
    exact (image_mono (hτ.2 i).1).trans (hg.isOpenEmbedding.isOpenMap.image_interior_subset _)
  · rw [halfEdgeImage_inDisc, ← (hτ.2 i).2.1]
    exact range_comp g fun z : Circle => τ i (z, 0)
  · rw [halfEdgeImage_inDisc]
    exact mem_image_of_mem g ((hτ.2 i).2.2 z t ht)

end GraphClasper

end Canon
