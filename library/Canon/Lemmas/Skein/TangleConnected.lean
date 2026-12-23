/-
A connected boundary tangle is a single band: with an end point it is one rectangle.
-/
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.ComponentCount
import Mathlib.Topology.Connected.Clopen

/-!
# Connected boundary tangles

The bands of a boundary tangle are finitely many pairwise disjoint compact sets.  Hence a
boundary tangle whose set of points is connected and which has a rectangle is that rectangle
alone, and its end points lie over at most two points of the surface.  This is how the
embeddedness of a tangle is seen on its set of points: a connected set with end points over
three different points, such as the union of two bands that cross, is not a tangle.

## Main results

* `Skein.IsTangleParam.bandSystemSet_eq_image_of_isPreconnected`: if the set of points of the
  bands is connected, each rectangle sweeps out all of it.
* `Skein.StatedTangle.fst_eq_or_of_isPreconnected`: of any three boundary points of a connected
  stated boundary tangle, two lie over the same point of the surface.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S]
  {X : Set S} {L : Type*} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- If the set of points of the bands of a boundary tangle is connected, it is swept out by
each of its rectangles: a connected tangle with a rectangle is that rectangle alone. -/
theorem IsTangleParam.bandSystemSet_eq_image_of_isPreconnected (h : IsTangleParam I X c a)
    (hconn : IsPreconnected (bandSystemSet c a)) (j : Fin m) :
    bandSystemSet c a = a j '' bandRect := by
  have hK : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  have hA : ∀ k, IsClosed (a k '' bandRect) := fun k =>
    (hK.image_of_continuousOn (h.1.2.1 k).continuousOn).isClosed
  have hC : IsClosed (bandSet c) := by
    rw [bandSet_eq_iUnion]
    exact (isCompact_iUnion fun i => h.1.1.isCompact_band i).isClosed
  have hRc : IsClosed (bandSet c ∪ ⋃ k : {k : Fin m // k ≠ j}, a k '' bandRect) :=
    hC.union (isClosed_iUnion_of_finite fun k => hA k)
  have hcover : bandSystemSet c a ⊆
      a j '' bandRect ∪ (bandSet c ∪ ⋃ k : {k : Fin m // k ≠ j}, a k '' bandRect) := by
    rintro x (hx | hx)
    · exact Or.inr (Or.inl hx)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      by_cases hkj : k = j
      · exact Or.inl (hkj ▸ hk)
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨k, hkj⟩, hk⟩))
  have hdisj : a j '' bandRect ∩
      (bandSet c ∪ ⋃ k : {k : Fin m // k ≠ j}, a k '' bandRect) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨⟨p, hp, rfl⟩, hx | hx⟩
    · exact Set.disjoint_left.1 h.1.2.2.2.2.2 hx (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
    · obtain ⟨⟨k, hkj⟩, p', hp', e⟩ := mem_iUnion.1 hx
      exact hkj (h.1.2.2.2.1 k j p' hp' p hp e).1
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect :=
    ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
  have hmem : a j (0, 0) ∈ bandSystemSet c a := Or.inr (mem_iUnion.2 ⟨j, _, h0, rfl⟩)
  refine Subset.antisymm ?_ fun x hx => Or.inr (mem_iUnion.2 ⟨j, hx⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hconn _ _ (hA j) hRc hcover
      (by rw [hdisj, inter_empty]) with h1 | h1
  · exact h1
  · have h2 : a j (0, 0) ∈ a j '' bandRect ∩
        (bandSet c ∪ ⋃ k : {k : Fin m // k ≠ j}, a k '' bandRect) :=
      ⟨mem_image_of_mem _ h0, h1 hmem⟩
    rw [hdisj] at h2
    exact absurd h2 (notMem_empty _)

/-- The end points of a connected stated boundary tangle lie over at most two points of the
surface: of any three boundary points of its bands, two lie over the same point.  A connected
tangle with an end point is a single rectangle, which has two ends. -/
theorem StatedTangle.fst_eq_or_of_isPreconnected (T : StatedTangle I X L)
    (hT : IsPreconnected T.1.1) {p₁ p₂ p₃ : S × ℝ}
    (h₁ : p₁ ∈ T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ))
    (h₂ : p₂ ∈ T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ))
    (h₃ : p₃ ∈ T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) :
    p₁.1 = p₂.1 ∨ p₁.1 = p₃.1 ∨ p₂.1 = p₃.1 := by
  obtain ⟨n, m, c, a, σ, h, hB, -⟩ := T.2
  rw [hB] at hT h₁ h₂ h₃
  obtain ⟨j, -⟩ := h.exists_end_of_mem_boundary h₁.1 h₁.2
  have hB' := h.bandSystemSet_eq_image_of_isPreconnected hT j
  have key : ∀ p ∈ bandSystemSet c a ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ),
      p.1 = (a j (0, 0)).1 ∨ p.1 = (a j (1, 0)).1 := by
    rintro p ⟨hp, hpb⟩
    rw [hB'] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    rcases (h.1.2.2.2.2.1 j r hr).1 hpb with e | e
    · have hr0 : r = (0, r.2) := Prod.ext e rfl
      rw [hr0]
      exact Or.inl (h.2.1 j 0 (Or.inl rfl) r.2 hr.2).2
    · have hr1 : r = (1, r.2) := Prod.ext e rfl
      rw [hr1]
      exact Or.inr (h.2.1 j 1 (Or.inr rfl) r.2 hr.2).2
  rcases key p₁ h₁ with e₁ | e₁ <;> rcases key p₂ h₂ with e₂ | e₂ <;>
    rcases key p₃ h₃ with e₃ | e₃
  · exact Or.inl (e₁.trans e₂.symm)
  · exact Or.inl (e₁.trans e₂.symm)
  · exact Or.inr (Or.inl (e₁.trans e₃.symm))
  · exact Or.inr (Or.inr (e₂.trans e₃.symm))
  · exact Or.inr (Or.inr (e₂.trans e₃.symm))
  · exact Or.inr (Or.inl (e₁.trans e₃.symm))
  · exact Or.inl (e₁.trans e₂.symm)
  · exact Or.inl (e₁.trans e₂.symm)

end Skein
