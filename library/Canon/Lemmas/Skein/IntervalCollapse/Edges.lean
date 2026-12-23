/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.IntervalCollapse.Implant
import Canon.Skein.BoundaryEdgeSurface

/-!
# The boundary edges of a marked surface collapse to points

The boundary edges of a marked surface with boundary edges are segments of oriented charts, so
there is a collapse of their union to a finite set with one point in each edge.

## Main results

* `Skein.BoundaryEdgeSurface.exists_isIntervalCollapse`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.BoundaryEdgeSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}

/-- **The boundary edges collapse to points.**  There are a finite set `P₀` with exactly one
point on each boundary edge and a collapse of the union of the edges to `P₀`. -/
theorem exists_isIntervalCollapse (MS : BoundaryEdgeSurface S A) :
    ∃ (P₀ : Finset S) (Φ : ℝ → S → S),
      IsIntervalCollapse MS.orientation (⋃₀ A) (P₀ : Set S) Φ ∧
        (∀ a ∈ A, ∃! p, p ∈ P₀ ∧ p ∈ a) := by
  classical
  choose ψ hψ hpar using MS.isOrientedEmbedding_param
  have := MS.finite.to_subtype
  have := Fintype.ofFinite A
  have himg : ∀ a : A, ψ a '' IntervalCollapse.boundarySegment = a := fun a => by
    refine Eq.trans ?_ (MS.range_param a)
    ext x
    constructor
    · rintro ⟨z, ⟨h0, h1⟩, rfl⟩
      have h := abs_le.1 (abs_le_of_sq_le_sq (b := (1 / 2 : ℝ)) (h1.trans_eq (by norm_num))
        (by norm_num))
      simp only [IntervalCollapse.segmentCoord] at h
      refine ⟨⟨-z.1 1, by linarith, by linarith⟩, ?_⟩
      rw [hpar]
      refine congrArg (ψ a) (IntervalCollapse.halfPlane_eq_of_coord (by simp [h0]) ?_)
      simp [IntervalCollapse.segmentCoord]
    · rintro ⟨t, rfl⟩
      rw [hpar]
      refine mem_image_of_mem _ ⟨by simp, ?_⟩
      simp only [IntervalCollapse.segmentCoord]
      have := t.2.1
      have := t.2.2
      simp
      nlinarith
  have hdisj : Pairwise fun a b : A => Disjoint (ψ a '' IntervalCollapse.boundarySegment)
      (ψ b '' IntervalCollapse.boundarySegment) := fun a b hab => by
    simp only [himg]
    exact MS.pairwiseDisjoint a.2 b.2 fun e => hab (Subtype.ext e)
  obtain ⟨δ, hδ⟩ :=
    IntervalCollapse.exists_isSeparating (fun a => (hψ a).1.continuous) hdisj
  have hP : IntervalCollapse.segments ψ = ⋃₀ A := by
    rw [sUnion_eq_iUnion]
    exact iUnion_congr himg
  refine ⟨Finset.univ.image fun a : A => ψ a IntervalCollapse.segmentMidpoint,
    IntervalCollapse.collapse ψ δ, ?_, fun a ha => ?_⟩
  · rw [Finset.coe_image, Finset.coe_univ, image_univ, ← hP]
    exact IntervalCollapse.isIntervalCollapse_collapse hψ hδ
  · have hmem : ∀ b : A, ψ b IntervalCollapse.segmentMidpoint ∈ (b : Set S) := fun b =>
      himg b ▸ mem_image_of_mem _ IntervalCollapse.segmentMidpoint_mem
    refine ⟨ψ ⟨a, ha⟩ IntervalCollapse.segmentMidpoint,
      ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, hmem ⟨a, ha⟩⟩, ?_⟩
    rintro p ⟨hp, hpa⟩
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hp
    obtain rfl : b = ⟨a, ha⟩ := Subtype.ext (by
      by_contra hne
      exact (MS.pairwiseDisjoint b.2 ha hne).le_bot ⟨hmem b, hpa⟩)
    rfl

end Skein.BoundaryEdgeSurface
