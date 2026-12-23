/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Pieces
import Canon.Lemmas.Skein.Cut.States
import Canon.Lemmas.Skein.Cut.WallCut
import Canon.Lemmas.Skein.SummandTransverse
import Canon.Lemmas.Skein.Wall.CutFamily

/-!
# The pieces of a tangle cut along several curves at once

Let `j : S₁ → S` cut the surface `S` along a wall `W` which is the union of finitely many
pairwise disjoint closed connected curves, and let the stated tangle `K` of `S` be vertically
transverse at once to the members of a family of curves which contains these.  The heights of
`K` are compared over each curve of the wall separately, so `K` need not be vertically
transverse to `W` as one set.  Every stated tangle of `S₁` whose bands are the preimage of the
bands of `K` is vertically transverse, at once, to the preimages of the curves of the family
that meet neither the wall nor the boundary; the same holds for its part in a summand of `S₁`.

## Main statements

* `Skein.IsCutMap.isJointlyVerticallyTransverse_of_eq_preimage_iUnion`: the pieces are
  transverse to the other curves.
* `Skein.IsCutMap.isJointlyVerticallyTransverse_comp_of_eq_preimage`: the part of the pieces in
  a summand of the cut surface is transverse to the other curves.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace IsCutMap

variable {S₁ S : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {j : S₁ → S} {W : Set S}

/-- **The pieces are transverse to the other curves**, for a wall with several components.  Let
`j : S₁ → S` cut the surface `S` along the wall `W`, and let the stated tangle `K` of `S` be
vertically transverse to the curves `c k` at once, the wall being the union of the finitely many
curves `c (A k)`, which are closed, connected and pairwise disjoint.  Every stated tangle of
`S₁` whose bands are the preimage of the bands of `K` is vertically transverse, at once, to the
preimages of the curves `c k` that meet neither the wall nor the boundary. -/
theorem isJointlyVerticallyTransverse_of_eq_preimage_iUnion [T2Space S₁] (hj : IsCutMap j W)
    {ι κ : Type*} [Finite κ] {c : ι → Set S} {A : κ → ι} (hW : ⋃ k, c (A k) = W)
    (hcl : ∀ k, IsClosed (c (A k)))
    (hdis : Pairwise (Function.onFun Disjoint fun k => c (A k)))
    (hconn : ∀ k, IsPreconnected (c (A k)))
    {K : StatedSurfaceTangle (𝓡∂ 2) S} (hK : K.IsJointlyVerticallyTransverse c)
    {K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁} (hB : K₁.1.1 = Prod.map j id ⁻¹' K.1.1) :
    K₁.IsJointlyVerticallyTransverse (fun k : {k : ι // Disjoint (c k) W ∧
      Disjoint (c k) ((𝓡∂ 2).boundary S)} => j ⁻¹' c k.1) := by
  obtain ⟨n, m, cl, a, σ, h, hK1, hcross⟩ := hK
  have hKb : K.1.1 = bandSystemSet cl a := congrArg Prod.fst hK1
  have hclW : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
      IsVerticalCrossing (𝓡∂ 2) W (cl i) p := by
    intro i p hp2 hU
    rw [← hW] at hU ⊢
    obtain ⟨k, hk⟩ := mem_iUnion.1 hU
    exact (isVerticalCrossing_iUnion_iff (c := fun k => c (A k)) hcl hdis hk).2
      ((hcross (A k)).1 i p hp2 hk)
  have haW : ∀ i, ∀ p ∈ bandRect, (a i p).1 ∈ W → IsVerticalCrossing (𝓡∂ 2) W (a i) p := by
    intro i p hpr hU
    rw [← hW] at hU ⊢
    obtain ⟨k, hk⟩ := mem_iUnion.1 hU
    exact (isVerticalCrossing_iUnion_iff (c := fun k => c (A k)) hcl hdis hk).2
      ((hcross (A k)).2.1 i p hpr hk)
  have hhW : ∀ p ∈ bandSystemSet cl a, ∀ q ∈ bandSystemSet cl a, p.1 ∈ W → q.1 ∈ W →
      connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q := by
    intro p hp q hq hpU hqU hcomp heq
    rw [← hW] at hpU hqU hcomp
    obtain ⟨k, hk⟩ := mem_iUnion.1 hpU
    obtain ⟨k', hk'⟩ := mem_iUnion.1 hqU
    rw [connectedComponentIn_iUnion_eq_of_isPreconnected (c := fun k => c (A k)) hcl hdis hconn
        hk,
      connectedComponentIn_iUnion_eq_of_isPreconnected (c := fun k => c (A k)) hcl hdis hconn
        hk'] at hcomp
    exact (hcross (A k)).2.2 p (hKb ▸ hp) q (hKb ▸ hq) hk (hcomp ▸ hk') heq
  obtain ⟨n₁, m₁, cl₁, a₁, h₁, hset₁, hcl₁, ha₁, -⟩ :=
    hj.exists_isTangleParam_preimage h hclW haW (hj.apply_eq_of_component_heights h hhW)
  have hB₁ : K₁.1.1 = bandSystemSet cl₁ a₁ := by rw [hB, hKb, hset₁]
  obtain ⟨σ₁, hσ₁⟩ := K₁.exists_labels_of_bands_eq h₁ hB₁
  exact hj.isJointlyVerticallyTransverse_preimage (fun k => k.2.1) (fun k => k.2.2) hB
    (fun k => hcross k.1) h₁ (Prod.ext hB₁ hσ₁) hcl₁ ha₁

end IsCutMap

universe u

/-- **The part of the pieces in a summand is transverse to the other curves.**  Let
`j : S₁ → S` cut the surface `S` along the wall `W`, the union of the finitely many closed,
connected and pairwise disjoint curves `c (A k)`, let `i : S₀ → S₁` be the inclusion of a
summand of the cut surface whose boundary points are exactly the points that go to boundary
points, and let the stated tangle `K` of `S` be vertically transverse to the curves `c k` at
once.  Every stated tangle of `S₀` whose bands are the preimage of the bands of `K` under
`j ∘ i` is vertically transverse, at once, to the preimages of the curves `c k` that meet
neither the wall nor the boundary. -/
theorem IsCutMap.isJointlyVerticallyTransverse_comp_of_eq_preimage {S₀ : Type*}
    [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀]
    {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
    [IsManifold (𝓡∂ 2) ∞ S₁] [T2Space S₁] [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {j : S₁ → S} {W : Set S}
    {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {i : S₀ → S₁}
    {r : S₁ → S₀} (hj : IsCutMap j W) (hi : IsSummand o₀ o₁ i r)
    (hb : i ⁻¹' (𝓡∂ 2).boundary S₁ = (𝓡∂ 2).boundary S₀)
    {ι κ : Type*} [Finite κ] {c : ι → Set S} {A : κ → ι} (hW : ⋃ k, c (A k) = W)
    (hcl : ∀ k, IsClosed (c (A k)))
    (hdis : Pairwise (Function.onFun Disjoint fun k => c (A k)))
    (hconn : ∀ k, IsPreconnected (c (A k)))
    {K : StatedSurfaceTangle (𝓡∂ 2) S} (hK : K.IsJointlyVerticallyTransverse c)
    {K₀ : StatedSurfaceTangle (𝓡∂ 2) S₀} (hB : K₀.1.1 = Prod.map (j ∘ i) id ⁻¹' K.1.1) :
    K₀.IsJointlyVerticallyTransverse (fun k : {k : ι // Disjoint (c k) W ∧
      Disjoint (c k) ((𝓡∂ 2).boundary S)} => (j ∘ i) ⁻¹' c k.1) := by
  have : T2Space S₀ := T2Space.of_injective_continuous hi.injective hi.contMDiff.continuous
  have hKW : K.IsWallTransverse W := by
    rw [← hW]
    exact (StatedTangle.isWallTransverse_iUnion_iff (c := fun k => c (A k)) hcl hdis hconn K).2
      (hK.comp A)
  obtain ⟨K₁, hK₁⟩ := hj.lifts_nonempty hKW
  have hK₁tr := hj.isJointlyVerticallyTransverse_of_eq_preimage_iUnion hW hcl hdis hconn hK
    (hK₁.1 ())
  refine hi.isJointlyVerticallyTransverse_of_eq_preimage hb (fun k => ?_) hK₁tr ?_
  · rw [Set.disjoint_left]
    intro x hx hxb
    rcases (hj.mem_boundary_iff x).1 hxb with h1 | h1
    · exact Set.disjoint_left.1 k.2.2 hx h1
    · exact Set.disjoint_left.1 k.2.1 hx h1
  · rw [hB, hK₁.1 ()]
    rfl

end Skein
