import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.PuncturedTree

/-!
# Recentring disk-leaves

The motions that carry the centres of the discs of a clasper to the points where a set crosses
them may be absorbed into the charts. The clasper keeps its shape and region, the set then crosses
each disk-leaf at its centre, and surgery does the same to the set.

## Main definitions

* `Canon.GraphClasper.Shifts.recentred`

## Main results

* `Canon.GraphClasper.IsSimpleFor.exists_recentred`
-/

noncomputable section

open Set Topology Filter Function
open scoped Manifold ContDiff

namespace Canon.GraphClasper

open Clasper
open UnknotTube (V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {G : GraphClasper o}

namespace Shifts

variable (h : G.Shifts)

theorem image_region (v : Fin G.numConstituents) :
    (G.constituentChart v ∘ h.map v) '' (G.kind v).region =
      G.constituentChart v '' (G.kind v).region := by
  rw [image_comp]
  by_cases hv : G.kind v = .diskLeaf
  · rw [hv]
    exact congrArg (image _) ((h.isShift v).surjOn.image_eq_of_mapsTo (h.isShift v).mapsTo)
  · rw [h.eq_id v hv, image_id]

/-- The clasper with the motions of the discs absorbed into the charts. -/
def recentred : GraphClasper o where
  numConstituents := G.numConstituents
  numEdges := G.numEdges
  kind := G.kind
  endEquiv := G.endEquiv
  constituentChart v := G.constituentChart v ∘ h.map v
  edgeChart := G.edgeChart
  constituentChart_isPositiveEmbeddingOn v := by
    by_cases hv : G.kind v = .diskLeaf
    · have hg := G.constituentChart_isPositiveEmbeddingOn v
      rw [hv] at hg ⊢
      exact ((h.isShift v).positive univ isOpen_univ).comp_on isOpen_univ isOpen_univ
        (fun _ _ => mem_univ _) hg
    · rw [h.eq_id v hv, comp_id]
      exact G.constituentChart_isPositiveEmbeddingOn v
  edgeChart_isPositiveEmbeddingOn := G.edgeChart_isPositiveEmbeddingOn
  constituents_disjoint v w hvw := by
    show Disjoint _ _
    rw [h.image_region v, h.image_region w]
    exact G.constituents_disjoint hvw
  edges_disjoint := G.edges_disjoint
  joined x := by
    obtain ⟨s, hs⟩ := G.joined x
    exact ⟨s, fun p hp => (congrArg _ (h.map_turn x.2 (.inr hp))).trans (hs p hp)⟩
  inter_subset v e := by
    rw [h.image_region v]
    refine (G.inter_subset v e).trans (iUnion_mono fun j => iUnion_mono fun _ => ?_)
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨_, mem_image_of_mem _ hp, congrArg _ (h.map_turn j (.inr hp))⟩

/-- The region stays. -/
theorem region_recentred : h.recentred.region = G.region := by
  show (⋃ v, (G.constituentChart v ∘ h.map v) '' (G.kind v).region) ∪ _ = _
  simp only [h.image_region]
  rfl

/-- The clasper is for a set that crosses its disk-leaves at the centres only. -/
theorem isFor_recentred {γ : Set M} (hγ : G.IsFor γ)
    (hd : ∀ v, G.kind v = .diskLeaf → ∀ r ∈ slab,
      (G.constituentChart v (h.map v r) ∈ γ ↔ r 0 = 0 ∧ r 1 = 0)) :
    h.recentred.IsFor γ := by
  refine ⟨hγ.1, fun v => ⟨fun hv => ⟨{(0, 0)}, ?_, fun r hr => ?_⟩, fun hv => ?_⟩⟩
  · simp only [Finset.mem_singleton, forall_eq]
    norm_num
  · rw [Finset.mem_singleton, Prod.mk.injEq]
    exact hd v hv r hr
  · show Disjoint ((G.constituentChart v ∘ h.map v) '' (G.kind v).region) γ
    exact (h.image_region v).symm ▸ (hγ.2 v).2 hv

/-- The pierced halves of edges are halves of edges of the recentred clasper. -/
theorem halfEdgeImage_recentred (i : Fin G.numEdges × Bool) (S : Set V) :
    (G.puncture h).halfEdgeImage i S = h.recentred.halfEdgeImage i S := by
  show (G.constituentChart _ ∘ h.map _) '' _ ∪ _ = (G.constituentChart _ ∘ h.map _) '' _ ∪ _
  refine congrArg (· ∪ _) ?_
  show (G.constituentChart (G.endEquiv.symm i).1 ∘ h.map (G.endEquiv.symm i).1) ''
    ((G.kind (G.endEquiv.symm i).1).punctured.turn _ '' S) = _
  rw [image_image, image_image]
  exact image_congr fun p _ => puncture_chart_turn h _ (G.endEquiv.symm i).2 p

/-- A surgery link of the pierced clasper is one of the recentred clasper. -/
theorem isSurgeryLink_recentred {τ : Fin G.numEdges × Bool → Circle × ℂ → M}
    (hτ : (G.puncture h).IsSurgeryLink τ) : h.recentred.IsSurgeryLink τ :=
  ⟨hτ.1, fun i => ⟨(hτ.2 i).1.trans (interior_mono
      ((region_puncture_subset h).trans h.region_recentred.ge)),
    (hτ.2 i).2.1.trans (h.halfEdgeImage_recentred i _),
    fun z t ht => h.halfEdgeImage_recentred i _ ▸ (hτ.2 i).2.2 z t ht⟩⟩

end Shifts

variable [T2Space M]

/-- A simple clasper for a set has a recentred copy that the set crosses at the centres of the
disk-leaves only, surgery on which moves the set as the given taming map does. -/
theorem IsSimpleFor.exists_recentred {γ : Set M} (hγ : G.IsSimpleFor γ) {ψ : M → M}
    (hψ : G.IsTamingMap ψ) :
    ∃ (h : G.Shifts) (χ : M → M), h.recentred.IsFor γ ∧ h.recentred.IsTamingMap χ ∧
      EqOn χ ψ γ ∧ ∀ v, G.kind v = .diskLeaf → ∀ r ∈ slab,
        (G.constituentChart v (h.map v r) ∈ γ ↔ r 0 = 0 ∧ r 1 = 0) := by
  obtain ⟨h, hd⟩ := hγ.exists_shifts
  obtain ⟨κ, hκ, hχ⟩ := h.exists_puncturedGluing
  obtain ⟨σ, χ, g, hfix⟩ := hχ hψ
  obtain ⟨-, -, -, -, hout⟩ := hψ
  refine ⟨h, χ, h.isFor_recentred hγ.1 hd,
    ⟨κ, σ, h.isSurgeryLink_recentred hκ, g, fun x hx => ?_⟩,
    fun x hx => hfix x fun hm => disjoint_left.1 (h.disjoint_puncture hγ.1 hd) hm hx, hd⟩
  rw [h.region_recentred] at hx
  exact (hfix x fun hm => hx (region_puncture_subset h hm)).trans (hout x hx)

end Canon.GraphClasper

end
