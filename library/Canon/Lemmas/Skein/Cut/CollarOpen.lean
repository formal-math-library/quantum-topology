/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CollarSides

/-!
# The part of a rectangle at an end is open in the tangle downstairs

Let a tangle of the cut surface sweep out the preimage of a set `B` of the thickened glued
surface.  The image in `B` of the part of a rectangle at an end, read in the parameters of the
part, is open into `B` at the points off its two ends: the other bands and the rest of the
rectangle are compact and miss the point, and off the boundary the thickened cut map is
injective.

## Main results

* `Skein.IsCutMap.exists_nhds_prodMap_endPart`: the statement.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein

universe u

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {j : S₁ → S} {W : Set S}

/-- **The part of a rectangle at an end is open into the tangle downstairs.**  Let the tangle
`(c₁, a₁)` of the cut surface sweep out the preimage of the set `B`, and let `p` be a point of
the rectangle with `0 < p.1 < 1`.  Every point of `B` near the image of the point
`a₁ k (endPart e c p)` is the image of a point `a₁ k (endPart e c p')` with `p'` in the
rectangle, as near to `p` as we please. -/
theorem IsCutMap.exists_nhds_prodMap_endPart [T2Space S₁] (hj : IsCutMap j W) {n₁ m₁ : ℕ}
    {c₁ : Fin n₁ → ℝ × ℝ → S₁ × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S₁ × ℝ}
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁) {B : Set (S × ℝ)}
    (hset : bandSystemSet c₁ a₁ = Prod.map j id ⁻¹' B) (k : Fin m₁) (e : Bool) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) {p : ℝ × ℝ} (hp : p ∈ bandRect) (hp0 : 0 < p.1)
    (hp1 : p.1 < 1) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 p) :
    ∃ O ∈ 𝓝 (Prod.map j id (a₁ k (endPart e c p))),
      O ∩ B ⊆ (fun p => Prod.map j id (a₁ k (endPart e c p))) '' (U ∩ bandRect) := by
  have hT2 : T2Space S := hj.t2Space
  -- the parameters of the part, as a function of the parameters of the rectangle
  set inv : ℝ × ℝ → ℝ × ℝ := fun q => (KRel.fromEnd e q.1 / c, q.2) with hinv
  have hinvc : Continuous inv :=
    (((KRel.continuous_fromEnd e).comp continuous_fst).div_const c).prodMk continuous_snd
  have hinv1 : ∀ q, endPart e c (inv q) = q := fun q => by
    simp only [endPart, hinv]
    rw [mul_div_cancel₀ _ hc0.ne', KRel.fromEnd_fromEnd]
  have hinv2 : ∀ q, inv (endPart e c q) = q := fun q => by
    simp only [endPart, hinv]
    rw [KRel.fromEnd_fromEnd, mul_div_cancel_left₀ _ hc0.ne']
  set U' : Set (ℝ × ℝ) := interior U ∩ {q | 0 < q.1 ∧ q.1 < 1} with hU'
  have hU'o : IsOpen U' := isOpen_interior.inter
    ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const))
  have hpU' : p ∈ U' := ⟨mem_interior_iff_mem_nhds.2 hU, hp0, hp1⟩
  -- the rest of the tangle upstairs
  set R : Fin m₁ → Set (ℝ × ℝ) := fun k' => {q | q ∈ bandRect ∧ (k' = k → inv q ∉ U')} with hR
  have hRc : ∀ k', IsCompact (R k') := by
    intro k'
    have hcl : IsClosed {q : ℝ × ℝ | k' = k → inv q ∉ U'} := by
      by_cases hk : k' = k
      · simp only [hk, forall_const]
        exact (hU'o.preimage hinvc).isClosed_compl
      · simp [hk]
    exact (isCompact_Icc.prod isCompact_Icc : IsCompact bandRect).inter_right hcl
  set C : Set (S₁ × ℝ) := bandSet c₁ ∪ ⋃ k', a₁ k' '' R k' with hC
  have hCc : IsCompact C := by
    refine IsCompact.union ?_ (isCompact_iUnion fun k' => ?_)
    · rw [bandSet_eq_iUnion]
      exact isCompact_iUnion fun i => h₁.1.1.isCompact_band i
    · exact (hRc k').image_of_continuousOn ((h₁.1.continuousOn_arc k').mono fun q hq => hq.1)
  have hjc : Continuous (Prod.map j (id : ℝ → ℝ)) := hj.continuous.prodMap continuous_id
  have hq : endPart e c p ∈ bandRect := endPart_mem_bandRect e hc0.le hc1.le hp
  have hnb : a₁ k (endPart e c p) ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) := fun hb =>
    hp0.ne' ((h₁.endPart_mem_boundary_iff k e hc0 hc1 hp).1 hb)
  refine ⟨(Prod.map j id '' C)ᶜ, (hCc.image hjc).isClosed.isOpen_compl.mem_nhds ?_, ?_⟩
  · -- the point is not in the image of the rest
    rintro ⟨y, hyC, hy⟩
    have hxy : a₁ k (endPart e c p) = y := hj.prodMap_eq_of_notMem_boundary hy.symm hnb
    subst hxy
    rcases hyC with hb | ha
    · exact Set.disjoint_left.1 h₁.1.2.2.2.2.2 hb (mem_iUnion.2 ⟨k, _, hq, rfl⟩)
    · obtain ⟨k', q', hq', hqq⟩ := mem_iUnion.1 ha
      obtain ⟨hk, hpp⟩ := h₁.1.2.2.2.1 k' k q' hq'.1 _ hq hqq
      refine hq'.2 hk ?_
      rw [hpp, hinv2]
      exact hpU'
  · rintro q₀ ⟨hqN, hqB⟩
    obtain ⟨y, hy⟩ := hj.surjective q₀.1
    have hq₀ : Prod.map j id (y, q₀.2) = q₀ := Prod.ext hy rfl
    have hmem : (y, q₀.2) ∈ bandSystemSet c₁ a₁ := by
      rw [hset]
      change Prod.map j id (y, q₀.2) ∈ B
      rwa [hq₀]
    have hnC : (y, q₀.2) ∉ C := fun hC' => hqN ⟨_, hC', hq₀⟩
    rcases hmem with hb | ha
    · exact absurd (Or.inl hb) hnC
    · obtain ⟨k', q', hq', hqq⟩ := mem_iUnion.1 ha
      have hnR : q' ∉ R k' := fun hR' => hnC (Or.inr (mem_iUnion.2 ⟨k', q', hR', hqq⟩))
      have hcase : k' = k ∧ inv q' ∈ U' := by
        by_contra hcon
        exact hnR ⟨hq', fun hk hin => hcon ⟨hk, hin⟩⟩
      obtain ⟨rfl, hin⟩ := hcase
      refine ⟨inv q', ⟨interior_subset hin.1, ⟨hin.2.1.le, hin.2.2.le⟩, hq'.2⟩, ?_⟩
      change Prod.map j id (a₁ k' (endPart e c (inv q'))) = q₀
      rw [hinv1, hqq, hq₀]
