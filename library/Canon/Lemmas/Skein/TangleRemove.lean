/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.TangleUnstack

/-!
# Removing a closed and open part of a stated tangle

A part of a stated boundary tangle which is closed and whose complement in the tangle is closed
consists of whole bands, since a band is connected.  The remaining bands, with their ends and
the labels of their ends, form a stated boundary tangle
(`Skein.StatedTangle.exists_diff`).

## Main results

* `IsPreconnected.subset_or_disjoint_of_isClosed`: a connected subset of a set which is cut into
  two closed parts lies in one of them.
* `Skein.StatedTangle.exists_diff`: the stated tangle of the bands which do not meet a closed set
  `C`, when the part of the tangle outside `C` is closed.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- A connected subset of a set `B` whose parts inside and outside a closed set `C` are both
closed lies in `C` or does not meet `C`. -/
theorem _root_.IsPreconnected.subset_or_disjoint_of_isClosed {M : Type*} [TopologicalSpace M]
    {A B C : Set M} (hA : IsPreconnected A) (hAB : A ⊆ B) (hC : IsClosed C)
    (hC' : IsClosed (B \ C)) : A ⊆ C ∨ Disjoint A C := by
  by_contra hcon
  rw [not_or, not_subset, not_disjoint_iff] at hcon
  obtain ⟨⟨x, hx, hxC⟩, y, hy, hyC⟩ := hcon
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hA C (B \ C) hC hC'
    (fun w hw => (em (w ∈ C)).imp id fun h => ⟨hAB hw, h⟩) ⟨y, hy, hyC⟩ ⟨x, hx, hAB hx, hxC⟩
  exact hz'.2 hz

/-- **A closed and open part of a stated tangle can be removed.**  If `C` is closed and the part
of a stated boundary tangle outside `C` is closed, then this part, with the ends of the tangle
outside `C` and their labels, is a stated boundary tangle. -/
theorem StatedTangle.exists_diff (T : StatedTangle I X L) {C : Set (S × ℝ)} (hC : IsClosed C)
    (hC' : IsClosed (T.1.1 \ C)) :
    ∃ Z : StatedTangle I X L, Z.1.1 = T.1.1 \ C ∧ ∀ l, Z.1.2 l = T.1.2 l \ C := by
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := T.2
  have hcT : ∀ i s t, |t| ≤ 1 → c i (s, t) ∈ T.1.1 := fun i s t ht => by
    rw [hB]
    exact Or.inl ⟨i, s, t, ht, rfl⟩
  have haT : ∀ j, ∀ p ∈ bandRect, a j p ∈ T.1.1 := fun j p hp => by
    rw [hB]
    exact Or.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
  -- every band lies in `C` or does not meet it
  have hcd : ∀ i, (∀ s t, |t| ≤ 1 → c i (s, t) ∉ C) ∨ ∀ s t, |t| ≤ 1 → c i (s, t) ∈ C := by
    intro i
    have hpre : IsPreconnected (c i '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
      (isPreconnected_univ.prod isPreconnected_Icc).image _
        (hpar.1.1.1 i).continuous.continuousOn
    have hmem : ∀ s t, |t| ≤ 1 → c i (s, t) ∈ c i '' (univ ×ˢ Icc (-1 : ℝ) 1) :=
      fun s t ht => ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩
    have hsub : c i '' (univ ×ˢ Icc (-1 : ℝ) 1) ⊆ T.1.1 := by
      rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact hcT i s t (abs_le.2 ht)
    rcases hpre.subset_or_disjoint_of_isClosed hsub hC hC' with h | h
    · exact Or.inr fun s t ht => h (hmem s t ht)
    · exact Or.inl fun s t ht => disjoint_left.1 h (hmem s t ht)
  have had : ∀ j, (∀ p ∈ bandRect, a j p ∉ C) ∨ ∀ p ∈ bandRect, a j p ∈ C := by
    intro j
    have hpre : IsPreconnected (a j '' bandRect) :=
      (isPreconnected_Icc.prod isPreconnected_Icc).image _ (hpar.1.2.1 j).continuousOn
    have hsub : a j '' bandRect ⊆ T.1.1 := by
      rintro _ ⟨p, hp, rfl⟩
      exact haT j p hp
    rcases hpre.subset_or_disjoint_of_isClosed hsub hC hC' with h | h
    · exact Or.inr fun p hp => h ⟨p, hp, rfl⟩
    · exact Or.inl fun p hp => disjoint_left.1 h ⟨p, hp, rfl⟩
  -- the bands which do not meet `C`
  obtain ⟨k, e, hinj, hout, hsurj⟩ :=
    exists_enumeration_of_pred fun i => ∀ s t, |t| ≤ 1 → c i (s, t) ∉ C
  obtain ⟨k', e', hinj', hout', hsurj'⟩ :=
    exists_enumeration_of_pred fun j => ∀ p ∈ bandRect, a j p ∉ C
  have hset : T.1.1 \ C = bandSystemSet (fun l => c (e l)) fun l => a (e' l) := by
    ext x
    constructor
    · rintro ⟨hx, hxC⟩
      rw [hB] at hx
      rcases hx with ⟨i, s, t, ht, rfl⟩ | hx
      · rcases hcd i with h | h
        · obtain ⟨l, rfl⟩ := hsurj i h
          exact Or.inl ⟨l, s, t, ht, rfl⟩
        · exact absurd (h s t ht) hxC
      · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
        rcases had j with h | h
        · obtain ⟨l, rfl⟩ := hsurj' j h
          exact Or.inr (mem_iUnion.2 ⟨l, p, hp, rfl⟩)
        · exact absurd (h p hp) hxC
    · rintro (⟨l, s, t, ht, rfl⟩ | hx)
      · exact ⟨hcT _ s t ht, hout l s t ht⟩
      · obtain ⟨l, p, hp, rfl⟩ := mem_iUnion.1 hx
        exact ⟨haT _ p hp, hout' l p hp⟩
  have h0 : ∀ s ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), s) ∈ bandRect := fun s hs =>
    ⟨⟨le_rfl, zero_le_one⟩, hs⟩
  have h1 : ∀ s ∈ Icc (-1 : ℝ) 1, ((1 : ℝ), s) ∈ bandRect := fun s hs =>
    ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  have hends : (fun l => T.1.2 l \ C) = bandEnds (fun l => a (e' l)) fun l => σ (e' l) := by
    funext l
    rw [he]
    ext x
    constructor
    · rintro ⟨⟨j, s, hs, ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩⟩, hxC⟩
      · rcases had j with h | h
        · obtain ⟨j', rfl⟩ := hsurj' j h
          exact ⟨j', s, hs, Or.inl ⟨hσ, rfl⟩⟩
        · exact absurd (h _ (h0 s hs)) hxC
      · rcases had j with h | h
        · obtain ⟨j', rfl⟩ := hsurj' j h
          exact ⟨j', s, hs, Or.inr ⟨hσ, rfl⟩⟩
        · exact absurd (h _ (h1 s hs)) hxC
    · rintro ⟨j, s, hs, ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩⟩
      · exact ⟨⟨e' j, s, hs, Or.inl ⟨hσ, rfl⟩⟩, hout' j _ (h0 s hs)⟩
      · exact ⟨⟨e' j, s, hs, Or.inr ⟨hσ, rfl⟩⟩, hout' j _ (h1 s hs)⟩
  exact ⟨⟨(T.1.1 \ C, fun l => T.1.2 l \ C), k, k', _, _, fun l => σ (e' l),
    hpar.reindex hinj hinj', hset, hends⟩, rfl, fun _ => rfl⟩

end Skein
