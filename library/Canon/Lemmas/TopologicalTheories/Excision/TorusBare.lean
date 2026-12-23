/-
An excision that fails the non-integral condition.
-/
import Canon.Lemmas.TopologicalTheories.Excision.TorusAway

/-!
# A bare component away from the tori

The excision from three three-tori to two in which the third three-torus carries neither link nor
`ω`: no surface there meets either, so the non-integral condition fails.

## Main results

* `FarTopology.Excision.TorusModel.not_isNonIntegralAway_bareExample`: the condition fails.
-/

noncomputable section

namespace FarTopology.Excision.TorusModel

open scoped Manifold ContDiff Topology
open Set Topology

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'
attribute [local instance] isManifold_pair_one isManifold_pair
attribute [local instance] isManifold_triple_one isManifold_triple

/-- A curve without ends in the first summand is one in the sum. -/
theorem isLinkLocus_inl {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
    [IsManifold (𝓡 3) ∞ A] {C : Set A} (hC : InstantonFloer.IsLinkLocus ∅ C) :
    InstantonFloer.IsLinkLocus (∅ : Set (A ⊕ Torus)) (Sum.inl '' C) := by
  have h := isLinkLocus_sum hC (B := Torus) (C' := ∅)
    ⟨isClosed_empty, fun _ hx => absurd hx.1 (notMem_empty _),
      fun _ hx => absurd hx.1 (notMem_empty _)⟩
  simpa only [image_empty, union_empty] using h

/-- Two three-tori with their circles, and a bare third one. -/
abbrev tripleBare : TwistedLink where
  Y := Triple
  orientation := pairOrientation.sum orientation
  link := ∅
  curve := Sum.inl '' pairAxis
  isSmoothLink := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, iUnion_of_empty _⟩
  isLinkLocus := isLinkLocus_inl isLinkLocus_pairAxis

/-- The three-torus that results from the two, with its circle, and a bare one. -/
abbrev doubleBare : TwistedLink where
  Y := Pair
  orientation := orientation.sum orientation
  link := ∅
  curve := Sum.inl '' axis
  isSmoothLink := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, iUnion_of_empty _⟩
  isLinkLocus := isLinkLocus_inl isLinkLocus_axis

/-- The excision that carries the bare three-torus along. -/
def bareExample : TorusExcision tripleBare doubleBare where
  feet := {(1, 1)}
  collar := awayExample.collar
  collar' := awayExample.collar'
  cut := awayExample.cut
  uncut := awayExample.uncut
  odd_feet := by simp
  isCollarPair := isCollarPair_inl (X' := tripleBare) isCollarPair_collar Sum.inl
    IsOpenEmbedding.inl ContMDiff.inl (fun y => preservesAt_inl _ _ y)
    (fun y => iff_of_false (notMem_empty _) (notMem_empty _)) fun y => by simp
  isCollarPair' := isCollarPair_inl (X' := doubleBare) isCollarPair_collar' Sum.inl
    IsOpenEmbedding.inl ContMDiff.inl (fun y => preservesAt_inl _ _ y)
    (fun y => iff_of_false (notMem_empty _) (notMem_empty _)) fun y => by simp
  contMDiffOn_cut := awayExample.contMDiffOn_cut
  contMDiffOn_uncut := awayExample.contMDiffOn_uncut
  mapsTo_cut := awayExample.mapsTo_cut
  mapsTo_uncut := awayExample.mapsTo_uncut
  uncut_cut := awayExample.uncut_cut
  cut_uncut := awayExample.cut_uncut
  preserves_cut := awayExample.preserves_cut
  preserves_uncut := awayExample.preserves_uncut
  cut_neg := awayExample.cut_neg
  cut_pos := awayExample.cut_pos
  image_link := image_empty _
  cut_mem_curve_iff := by
    rintro (y | y) hy
    · have h : cut y ∈ axis ↔ y ∈ pairAxis :=
        torusExample.cut_mem_curve_iff y ((notMem_coreTori_inl_iff (Sum.inl y)).1 hy)
      show Sum.inl (cut y) ∈ Sum.inl '' axis ↔ Sum.inl y ∈ Sum.inl '' pairAxis
      simpa using h
    · show Sum.inr y ∈ Sum.inl '' axis ↔ Sum.inr y ∈ Sum.inl '' pairAxis
      simp

/-- The non-integral condition fails on the bare three-torus. -/
theorem not_isNonIntegralAway_bareExample : ¬ bareExample.IsNonIntegralAway := fun h => by
  obtain ⟨S, hS, ⟨F, hF, hodd⟩ | ⟨-, G, hG, hodd⟩⟩ :=
    h (Sum.inr (mk 1 1 1)) (disjoint_connectedComponent_inr _)
  · obtain ⟨x, hx⟩ := Finset.card_pos.1 hodd.pos
    exact notMem_empty _ ((hF.mem_iff x).1 hx)
  · obtain ⟨x, hx⟩ := Finset.card_pos.1 hodd.pos
    obtain ⟨p, hp⟩ := IsClopen.connectedComponent_subset (x := (Sum.inr (mk 1 1 1) : Triple))
      ⟨isClosed_range_inr, isOpen_range_inr⟩ ⟨_, rfl⟩ (hS x.2)
    obtain ⟨q, -, hq⟩ := (hG.mem_iff x).1 hx
    exact Sum.inl_ne_inr (hq.trans hp.symm)

end FarTopology.Excision.TorusModel

end
