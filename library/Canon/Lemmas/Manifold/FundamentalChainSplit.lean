/-
Locally finite fundamental chains with a given boundary.
-/
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteSmall
import Canon.Lemmas.Manifold.FundamentalChainExistence
import Canon.Lemmas.Manifold.TransverseChains

/-!
# Fundamental chains with a given boundary

Every locally finite fundamental chain of the boundary of an oriented manifold is the boundary of a
fundamental chain of the manifold.  This chain may be taken as the sum of a chain near the boundary
and a chain off the boundary.

## Main results

* `Manifold.exists_isFundamentalChain_boundary_eq`: the chain with the given boundary.
* `Manifold.exists_isFundamentalChain_add`: the sum.
-/

open AlgebraicTopology Set Topology
open scoped ContDiff

noncomputable section

namespace AlgebraicTopology

universe u

variable {X : Type u} [TopologicalSpace X] {k : ℕ}

/-- **Near a closed set and off it**: let `O` be an open set that contains the closed set `Z`, and
let the boundary of a locally finite chain lie in `Z`.  Up to a boundary the chain is the sum of a
chain in `O` and a chain off `Z`. -/
theorem exists_eq_add_add_boundary {Z O : Set X} (hZ : IsClosed Z) (hO : IsOpen O) (hZO : Z ⊆ O)
    {c : locallyFiniteChains X (k + 1)}
    (hc : locallyFiniteBoundary k c ∈ locallyFiniteChainsIn Z k) :
    ∃ c₁ ∈ locallyFiniteChainsIn O (k + 1), ∃ c₂ ∈ locallyFiniteChainsIn Zᶜ (k + 1),
      ∃ D, c = c₁ + c₂ + locallyFiniteBoundary (k + 1) D := by
  obtain ⟨D, e, he, h⟩ := exists_small_locallyFinite_add (𝒰 := {O, Zᶜ}) (by
    rw [biUnion_pair, hO.interior_eq, hZ.isOpen_compl.interior_eq, eq_univ_iff_forall]
    exact fun x => (em (x ∈ Z)).imp_left (@hZO x)) c
  obtain ⟨a, b, hab, ha, hb⟩ := exists_eq_add_of_locallyFiniteChain
    (c - locallyFiniteBoundary (k + 1) D - e) fun s => range (SingularSimplex.toMap s) ⊆ O
  refine ⟨a + e, add_mem (fun s hs t => (ha s hs).2 (mem_range_self t)) fun s hs t =>
    hZO (he Z hc s hs t), b, fun s hs t => ?_, D, ?_⟩
  · obtain ⟨h1, h2⟩ := hb s hs
    obtain ⟨U, rfl | rfl, hU⟩ := h s h1
    · exact (h2 hU).elim
    · exact hU (mem_range_self t)
  · rw [add_right_comm a, ← hab]
    abel

end AlgebraicTopology

namespace Manifold

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {k : ℕ}

/-- Boundaries and chains in the boundary may be added to a fundamental chain. -/
theorem IsFundamentalChain.add_boundary_add {o : Orientation I M} {m : M → ℤ}
    {c : locallyFiniteChains M (k + 2)} (hc : IsFundamentalChain o m c)
    (D : locallyFiniteChains M (k + 3)) {e : locallyFiniteChains M (k + 2)}
    (he : e ∈ locallyFiniteChainsIn (I.boundary M) (k + 2)) :
    IsFundamentalChain o m (c + locallyFiniteBoundary (k + 2) D + e) := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [map_add, map_add, locallyFiniteBoundary_boundary, add_zero]
    exact add_mem hc.1 (locallyFiniteBoundary_mem he)
  · obtain ⟨z, hz, h⟩ := hc.2 x hx
    exact ⟨z, hz, h.add_boundary_add D fun s hs t ht =>
      (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx (ht ▸ he s hs t)⟩

end General

variable {d : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) N]
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (d + 1 + 1)) W]
  [IsManifold (𝓡 (d + 1)) ∞ N] [IsManifold (𝓡∂ (d + 1 + 1)) ∞ W] [T2Space W] [SigmaCompactSpace W]
  {oN : Orientation (𝓡 (d + 1)) N} {oW : Orientation (𝓡∂ (d + 1 + 1)) W} {j : C(N, W)}
  (hj : ContMDiff (𝓡 (d + 1)) (𝓡∂ (d + 1 + 1)) ∞ j) (hbd : oN.IsBoundary j oW)
  (hjp : IsProperMap j) (m : LocallyConstant W ℤ) {y : locallyFiniteChains N (d + 1)}
  (hy : IsFundamentalChain oN (m ∘ j) y)

include hj hbd hy in
/-- **Every fundamental chain of the oriented boundary is the boundary of a fundamental chain.** -/
theorem exists_isFundamentalChain_boundary_eq :
    ∃ c : locallyFiniteChains W (d + 1 + 1), IsFundamentalChain oW m c ∧
      locallyFiniteBoundary (d + 1) c = locallyFinitePush (d + 1) hjp y := by
  obtain ⟨-, hje, hjr, hjd, -⟩ := id hbd
  have hjc : IsClosedEmbedding j := ⟨hje, hjp.isClosedMap.isClosed_range⟩
  have : T2Space N := hje.t2Space
  have : SigmaCompactSpace N := hjc.sigmaCompactSpace
  obtain ⟨c, hc⟩ := exists_isFundamentalChain_of_boundary hj hje hjd hjr oW
  obtain ⟨y', hy', hy'N⟩ := (hc.weight m).exists_push_eq_boundary hj hbd hjp
  obtain ⟨D, hD⟩ := hy'N.exists_boundary_eq_sub finrank_euclideanSpace_fin hy
  refine ⟨_, (hc.weight m).add_boundary_add 0 (e := locallyFinitePush (d + 2) hjp D)
    (locallyFinitePush_mem hjp (S := univ) (fun x _ => hjr.le (mem_range_self x))
      fun s hs t => mem_univ _), ?_⟩
  rw [map_zero, add_zero, map_add, locallyFiniteBoundary_push, hD, ← hy', map_sub,
    add_sub_cancel]

include hj hbd hy in
/-- **The chain with the given boundary is the sum** of a chain in a given neighbourhood of the
boundary and a chain off the boundary. -/
theorem exists_isFundamentalChain_add {O : Set W} (hO : IsOpen O) (hjO : range j ⊆ O) :
    ∃ c₁ ∈ locallyFiniteChainsIn O (d + 1 + 1), ∃ c₂ ∈ locallyFiniteChainsIn (range j)ᶜ (d + 1 + 1),
      IsFundamentalChain oW m (c₁ + c₂) ∧
        locallyFiniteBoundary (d + 1) (c₁ + c₂) = locallyFinitePush (d + 1) hjp y := by
  obtain ⟨c, hc, hcy⟩ := exists_isFundamentalChain_boundary_eq hj hbd hjp m hy
  obtain ⟨c₁, h₁, c₂, h₂, D, hD⟩ := exists_eq_add_add_boundary hjp.isClosedMap.isClosed_range hO hjO
    (hbd.2.2.1 ▸ hc.1)
  have h : c₁ + c₂ = c + locallyFiniteBoundary (d + 1 + 1) (-D) + 0 := by
    rw [hD, map_neg, add_zero, add_neg_cancel_right]
  refine ⟨c₁, h₁, c₂, h₂, h ▸ hc.add_boundary_add (-D) (zero_mem _), ?_⟩
  rw [h, add_zero, map_add, locallyFiniteBoundary_boundary, add_zero, hcy]

end Manifold
