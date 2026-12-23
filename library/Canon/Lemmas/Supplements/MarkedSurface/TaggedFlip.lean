/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.SemifieldSeed.ExchangeNeighbours
import Canon.Lemmas.FurtherTheory.MarkedSurface.TaggedNaming

/-!
# Flips at the labels of cluster variables

Each member of a tagged triangulation of a bordered surface has exactly one flip. So a labelling of
the cluster variables that makes every cluster a tagged triangulation turns mutations into flips: in
the place of the label of a variable only the label of its exchange partner fits.

## Main results

* `Supplements.existsUnique_taggedFlip`: the flip of a member of a tagged triangulation.
* `Supplements.isTaggedTriangulation_exchange_iff`: the flip at the label of a cluster variable.
-/

open Set Function Cluster ClusterAlgebra MarkedSurface
open FurtherTheory.MarkedSurface (image_cluster label_mutate)
open scoped Manifold ContDiff

namespace Supplements

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}

/-- **Unique flips.** A member of a tagged triangulation of a bordered surface can be exchanged for
exactly one other tagged arc. -/
theorem existsUnique_taggedFlip (hS : IsBordered o M) (R : Realisation o T)
    {Δ : Set (TaggedArc (𝓡∂ 2) M)} (hΔ : IsTaggedTriangulation Δ) {γ : TaggedArc (𝓡∂ 2) M}
    (hγ : γ ∈ Δ) : ∃! α, α ≠ γ ∧ IsTaggedTriangulation (insert α (Δ \ {γ})) := by
  classical
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, -, -, -⟩ := R.exists_isPositiveLift
  have := L.isFareyAction
  have hι := hS.hasEnoughEdges L
  have hb := taggedOrbit_bijective L hι
  let l : Δ → (L.arcSystem hι).Tagged := fun α => taggedOrbit L hι α
  have hl : Injective l := hb.1.comp Subtype.val_injective
  have hrange : range l = taggedOrbit L hι '' Δ := by rw [image_eq_range]
  obtain ⟨x, hx, huniq⟩ := (L.hasFlips_arcSystem hι).existsUnique_taggedFlip hl
    (hrange ▸ (isTaggedTriangulation_taggedOrbit_iff L hι _).2 hΔ) ⟨γ, hγ⟩
  have key : ∀ α, (taggedOrbit L hι α ≠ l ⟨γ, hγ⟩ ∧ (L.arcSystem hι).IsTaggedTriangulation
      (range (update l ⟨γ, hγ⟩ (taggedOrbit L hι α)))) ↔
        α ≠ γ ∧ IsTaggedTriangulation (insert α (Δ \ {γ})) := fun α => by
    rw [FlipSystem.range_update hl, hrange, ← isTaggedTriangulation_taggedOrbit_iff L hι,
      image_insert_eq, image_sdiff hb.1, image_singleton]
    exact and_congr_left' hb.1.ne_iff
  obtain ⟨α, rfl⟩ := hb.2 x
  exact ⟨α, (key α).1 hx, fun β hβ => hb.1 (huniq _ ((key β).2 hβ))⟩

variable {ι P F : Type*} [Fintype ι] [DecidableEq ι] [CoefficientSemifield P] [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {S₀ : SemifieldSeed P F ι}
  {φ : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M}

/-- **Mutations are flips of the labels.** Label the cluster variables by tagged arcs, different
ones by different ones, so that each cluster becomes a tagged triangulation, and let a mutation put
`z'` in the place of `z`. With the labels of the other variables only one tagged arc besides the
label of `z` is a tagged triangulation, the label of `z'`. -/
theorem isTaggedTriangulation_exchange_iff (hS : IsBordered o M) (R : Realisation o T)
    (hφ : Injective φ)
    (htri : ∀ U, S₀.Reachable U → IsTaggedTriangulation (φ '' {w | w.1 ∈ range U.x}))
    {U : SemifieldSeed P F ι} (hU : S₀.Reachable U) {k : ι}
    {z z' : {z : F // z ∈ S₀.clusterVariables}} (hz : z.1 = U.x k) (hz' : z'.1 = (U.mutate k).x k)
    (α : TaggedArc (𝓡∂ 2) M) :
    α ≠ φ z ∧ IsTaggedTriangulation (insert α (φ '' {w | w.1 ∈ range U.x ∧ w ≠ z})) ↔
      α = φ z' := by
  obtain rfl : z = ⟨U.x k, mem_biUnion hU ⟨k, rfl⟩⟩ := Subtype.ext hz
  obtain rfl : z' = ⟨(U.mutate k).x k, mem_biUnion (hU.tail ⟨k, rfl⟩) ⟨k, rfl⟩⟩ := Subtype.ext hz'
  have hrest : φ '' {w | w.1 ∈ range U.x ∧ w ≠ ⟨U.x k, mem_biUnion hU ⟨k, rfl⟩⟩} =
      φ '' {w | w.1 ∈ range U.x} \ {φ ⟨U.x k, mem_biUnion hU ⟨k, rfl⟩⟩} := by
    rw [← image_singleton, ← image_sdiff hφ]
    rfl
  have hnew := htri _ (hU.tail ⟨k, rfl⟩)
  rw [image_cluster (hU.tail ⟨k, rfl⟩), label_mutate hU, FlipSystem.range_update fun i j e =>
    U.algebraicIndependent.injective (congrArg Subtype.val (hφ e)), ← image_cluster hU] at hnew
  have hne : φ ⟨(U.mutate k).x k, mem_biUnion (hU.tail ⟨k, rfl⟩) ⟨k, rfl⟩⟩ ≠
      φ ⟨U.x k, mem_biUnion hU ⟨k, rfl⟩⟩ := fun e =>
    U.exchangeVariable_ne k ((update_self ..).symm.trans (congrArg Subtype.val (hφ e)))
  rw [hrest]
  exact ⟨fun h => (existsUnique_taggedFlip hS R (htri U hU) ⟨_, ⟨k, rfl⟩, rfl⟩).unique h
    ⟨hne, hnew⟩, fun h => h ▸ ⟨hne, hnew⟩⟩

end Supplements
