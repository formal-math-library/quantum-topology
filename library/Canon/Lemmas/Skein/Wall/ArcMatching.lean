/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.TangleComponents

/-!
# Two parametrisations of one boundary tangle have the same annuli and the same rectangles

Let two parametrisations of boundary tangles sweep out the same set.  The rectangles of a
parametrisation are connected components of this set, and they are the components which contain
a boundary point of the thickened surface, because the annuli lie in its interior.  Hence the
two parametrisations sweep out the same union of annuli, and their rectangles are the same sets
up to a bijection of the indices.

## Main results

* `Skein.IsTangleParam.exists_arc_eq`: every rectangle of the first parametrisation is a
  rectangle of the second one.
* `Skein.IsTangleParam.exists_arcEquiv`: the same annuli, and a bijection between the
  rectangles.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- A boundary point of the thickened surface does not lie on an annulus of a boundary
tangle. -/
theorem IsTangleParam.notMem_bandSet_of_mem_boundary (h : IsTangleParam I X c a) {y : S × ℝ}
    (hy : y ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) : y ∉ bandSet c := by
  rintro ⟨i, s, t, ht, rfl⟩
  exact ((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1
    (h.1.1.2.2.2.2 i s t ht) hy

variable [T2Space S]

/-- Every rectangle of a parametrisation of a boundary tangle is a rectangle of every other
parametrisation which sweeps out the same set. -/
theorem IsTangleParam.exists_arc_eq (h : IsTangleParam I X c a) (h' : IsTangleParam I X c' a')
    (hset : bandSystemSet c a = bandSystemSet c' a') (j : Fin m) :
    ∃ j', a j '' bandRect = a' j' '' bandRect := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩
  have hy : a j (0, 0) ∈ a j '' bandRect := mem_image_of_mem _ h0
  have hbd : a j (0, 0) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
    (h.1.2.2.2.2.1 j _ h0).2 (Or.inl rfl)
  have hmem : a j (0, 0) ∈ bandSystemSet c' a' := by
    rw [← hset]
    exact Or.inr (mem_iUnion.2 ⟨j, hy⟩)
  rcases hmem with hc | ha
  · exact absurd hc (h'.notMem_bandSet_of_mem_boundary hbd)
  · obtain ⟨j', hj'⟩ := mem_iUnion.1 ha
    refine ⟨j', Subset.antisymm (fun y hy' => ?_) fun y hy' => ?_⟩
    · refine h'.mem_arc_of_joined hj' ?_
      rw [← hset]
      exact h.joined_of_mem_arc hy hy'
    · refine h.mem_arc_of_joined hy ?_
      rw [hset]
      exact h'.joined_of_mem_arc hj' hy'

omit [T2Space S] in
/-- The rectangles of a parametrisation of a boundary tangle are different sets. -/
theorem IsTangleParam.eq_of_arc_eq (h : IsTangleParam I X c a) {j₁ j₂ : Fin m}
    (heq : a j₁ '' bandRect = a j₂ '' bandRect) : j₁ = j₂ := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨p, hp, hpe⟩ : a j₁ (0, 0) ∈ a j₂ '' bandRect := heq ▸ mem_image_of_mem _ h0
  exact (h.1.2.2.2.1 j₂ j₁ p hp (0, 0) h0 hpe).1.symm

/-- The annuli of a parametrisation of a boundary tangle lie on the annuli of every other
parametrisation which sweeps out the same set. -/
theorem IsTangleParam.bandSet_subset_of_bandSystemSet_eq (h : IsTangleParam I X c a)
    (h' : IsTangleParam I X c' a') (hset : bandSystemSet c a = bandSystemSet c' a') :
    bandSet c ⊆ bandSet c' := by
  intro x hx
  have hmem : x ∈ bandSystemSet c' a' := by
    rw [← hset]
    exact Or.inl hx
  rcases hmem with hc | ha
  · exact hc
  · obtain ⟨j', hj'⟩ := mem_iUnion.1 ha
    obtain ⟨j, hj⟩ := h'.exists_arc_eq h hset.symm j'
    rw [hj] at hj'
    exact absurd (mem_iUnion.2 ⟨j, hj'⟩) (Set.disjoint_left.1 h.1.2.2.2.2.2 hx)

/-- **Two parametrisations of one boundary tangle have the same annuli and the same
rectangles**: they sweep out the same union of annuli, and there is a bijection between their
rectangles under which corresponding rectangles are the same sets. -/
theorem IsTangleParam.exists_arcEquiv (h : IsTangleParam I X c a)
    (h' : IsTangleParam I X c' a') (hset : bandSystemSet c a = bandSystemSet c' a') :
    bandSet c = bandSet c' ∧
      ∃ τ : Fin m ≃ Fin m', ∀ j, a j '' bandRect = a' (τ j) '' bandRect := by
  choose τ hτ using h.exists_arc_eq h' hset
  choose τ' hτ' using h'.exists_arc_eq h hset.symm
  exact ⟨Subset.antisymm (h.bandSet_subset_of_bandSystemSet_eq h' hset)
      (h'.bandSet_subset_of_bandSystemSet_eq h hset.symm),
    ⟨τ, τ', fun j => h.eq_of_arc_eq ((hτ' (τ j)).symm.trans (hτ j).symm),
      fun j' => h'.eq_of_arc_eq ((hτ (τ' j')).symm.trans (hτ' j').symm)⟩, hτ⟩

end Skein
