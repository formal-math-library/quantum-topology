import Canon.Other.Proofs.Floer.Heegaard.Diagram
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.DiscSystem
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type

/-!
# Diagrams on middle surfaces define the manifold

A diagram whose surface is a middle surface of a flow with one source and one sink, its alpha
circles the feet of the orbits coming from the saddles of index one and its beta circles those of
the reversed flow, defines the manifold.

## Main results

* `HeegaardFlow.MiddleSurface.boundsDiscSystem_sideBelow`: the feet of the saddles bound a system
  of discs in the closed side below;
* `Floer.Heegaard.PointedHeegaardDiagram.definesManifold_of_middleSurface`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.HeegaardFlow.MiddleSurface

open Floer.Heegaard

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface) {g : ℕ}

/-- The feet of the orbits coming from the saddles of index one bound a system of discs in the
closed side below the middle surface. -/
theorem boundsDiscSystem_sideBelow (e : Fin g ≃ H.zeros 1) :
    BoundsDiscSystem (m.sideBelow 0) (m.sideBelow 0 ∩ m.reverse.sideBelow 0)
      fun i => (fun p => m.collar (p, 0)) '' m.comingFrom (e i).1 := by
  have h := m.sideBelow_inter_reverse 0
  rw [neg_zero] at h
  obtain ⟨s, hs, hrim, hball⟩ := m.exists_slabs_sideBelow_zero e
  rw [h]
  exact ⟨s, fun i => ⟨hs.isEmbedding i, hs.range_subset i, hs.mem_iff i, hrim i⟩, hs.disjoint,
    hball⟩

/-- The feet of the orbits going to the saddles of index two bound a system of discs in the closed
side above the middle surface. -/
theorem boundsDiscSystem_sideBelow_reverse (e : Fin g ≃ H.reverse.zeros 1) :
    BoundsDiscSystem (m.reverse.sideBelow 0) (m.sideBelow 0 ∩ m.reverse.sideBelow 0)
      fun i => (fun p => m.collar (p, 0)) '' m.reverse.comingFrom (e i).1 := by
  have h := m.sideBelow_inter_reverse 0
  rw [neg_zero] at h
  obtain ⟨s, hs, hrim, hball⟩ := m.reverse.exists_slabs_sideBelow_zero e
  have hlev : m.reverse.collar '' (univ ×ˢ {0}) = m.collar '' (univ ×ˢ {0}) := by
    ext x
    constructor
    · rintro ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
      exact ⟨(p, 0), ⟨trivial, rfl⟩, congrArg m.collar (Prod.ext rfl neg_zero.symm)⟩
    · rintro ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
      exact ⟨(p, 0), ⟨trivial, rfl⟩, congrArg m.collar (Prod.ext rfl neg_zero)⟩
  rw [h, ← hlev]
  refine ⟨s, fun i => ⟨hs.isEmbedding i, hs.range_subset i, hs.mem_iff i, (hrim i).trans ?_⟩,
    hs.disjoint, hball⟩
  exact image_congr' fun x => congrArg m.collar (Prod.ext rfl neg_zero)

end Canon.HeegaardFlow.MiddleSurface

namespace Canon.Floer.Heegaard.PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable (P : PointedHeegaardDiagram) {M : ClosedOrientedManifold 3} {H : HeegaardFlow M}
  (m : H.MiddleSurface) (φ : P.surface ≃ₜ m.surface.carrier)

/-- A diagram on a middle surface cut by the feet of the saddles defines the manifold. -/
theorem definesManifold_of_middleSurface
    (eα : Fin (P.genus + P.numBasepoints - 1) ≃ H.zeros 1)
    (hα : ∀ i, φ '' P.curves.alpha i = m.comingFrom (eα i).1)
    (eβ : Fin (P.genus + P.numBasepoints - 1) ≃ H.reverse.zeros 1)
    (hβ : ∀ i, φ '' P.curves.beta i = m.reverse.comingFrom (eβ i).1) :
    P.DefinesManifold M.carrier := by
  have hg : P.genus = (H.zeros 1).card :=
    ((P.isSurfaceOfGenus.of_homeomorph φ).unique m.isSurfaceOfType).1
  have hι : Topology.IsEmbedding fun x => m.collar (φ x, (0 : ℝ)) :=
    ((m.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
      m.injective).isEmbedding.comp (isEmbedding_prodMkLeft 0)).comp φ.isEmbedding
  have hmid : m.sideBelow 0 ∩ m.reverse.sideBelow 0 = m.collar '' (univ ×ˢ {0}) := by
    have h := m.sideBelow_inter_reverse 0
    rwa [neg_zero] at h
  have hsplit : IsHeegaardSplitting P.genus (m.sideBelow 0) (m.reverse.sideBelow 0) := by
    have h := m.isHeegaardSplitting 0
    rw [neg_zero] at h
    exact hg ▸ h
  refine ⟨_, m.sideBelow 0, m.reverse.sideBelow 0, hι, hsplit, ?_, ?_, ?_⟩
  · rw [hmid, range_comp' (fun p => m.collar (p, (0 : ℝ))) φ, φ.range_coe, image_univ,
      prod_singleton, image_image, image_univ]
  · have h := m.boundsDiscSystem_sideBelow eα
    simp only [← hα, image_image] at h
    exact h
  · have h := m.boundsDiscSystem_sideBelow_reverse eβ
    simp only [← hβ, image_image] at h
    exact h

end Canon.Floer.Heegaard.PointedHeegaardDiagram
