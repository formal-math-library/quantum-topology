import Canon.Lemmas.Skein.Relative.FramedEnds
import Canon.Lemmas.Skein.Relative.Intervals

/-!
# The framed points of a relative framed link are its points in the boundary

A relative framed link in a manifold with boundary is a link with the framed points `x₁, …, x_k`, as
in Definition 3.8 of Przytycki, exactly when it meets the boundary in them.

## Main results

* `Skein.isRelLink_iff_inter_regionBoundary`
-/

open scoped Manifold ContDiff
open Set Function

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {N : Set W} {k k' : ℕ} {ξ : Fin k → ℝ → W} {ξ' : Fin k' → ℝ → W} {L : Set W}

/-- The bands of a link meet the boundary in the intervals in which they end. -/
theorem IsRelLinkParam.inter_regionBoundary (hξ : IsFramedPoints I N ξ) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a) :
    (bandSet b ∪ arcSet a) ∩ regionBoundary I N = ⋃ i, ξ i '' Icc (-1) 1 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hneg : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → -t ∈ Icc (-1 : ℝ) 1 := fun ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  obtain ⟨hb, hbN, -, -, -, -, haN, hends, hall⟩ := h
  refine Subset.antisymm ?_ (iUnion_subset fun i => image_subset_iff.2 fun t ht => ⟨Or.inr ?_,
    hξ.2.2.2 i t ht⟩)
  · rintro _ ⟨⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩, hx⟩
    · exact absurd hx (mem_diff_regionBoundary_iff.2 ⟨hbN i s t ht, hb.2.2.2.2 i s t ht⟩).2
    · have ht := abs_le.1 ht
      obtain ⟨i, i', hi⟩ := hends j
      rcases (haN j (s, t) ⟨⟨hs0, hs1⟩, ht⟩).2.1 hx with rfl | rfl
      · exact mem_iUnion.2 ⟨i, -t, hneg ht, (hi t ht).1.symm⟩
      · exact mem_iUnion.2 ⟨i', t, ht, (hi t ht).2.symm⟩
  · obtain ⟨j, hj⟩ := hall i
    obtain ⟨i₀, i₁, hi⟩ := hends j
    rcases hj with hj | hj
    · obtain rfl := (hξ.2.2.1 i₀ i 0 h0 0 h0 (by simpa [hj] using (hi 0 h0).1.symm)).1
      exact ⟨j, 0, -t, le_rfl, zero_le_one, abs_le.2 (hneg ht), by simpa using (hi _ (hneg ht)).1⟩
    · obtain rfl := (hξ.2.2.1 i₁ i 0 h0 0 h0 ((hi 0 h0).2.symm.trans hj)).1
      exact ⟨j, 1, t, zero_le_one, le_rfl, abs_le.2 ht, (hi t ht).2⟩

/-- A relative framed link meets the boundary exactly in its framed points. -/
theorem IsRelLink.inter_regionBoundary_eq (hξ : IsFramedPoints I N ξ) (h : IsRelLink I N ξ L) :
    L ∩ regionBoundary I N = ⋃ i, ξ i '' Icc (-1) 1 := by
  obtain ⟨n, m, b, a, ⟨⟨δ, hδ, hp⟩, -⟩, rfl⟩ := h
  rw [hp.inter_regionBoundary (FurtherNotions.TransverseEnds.isFramedPoints_turn hξ hδ)]
  refine iUnion_congr fun i => ?_
  rw [← image_image (ξ i) (δ i * ·)]
  rcases eq_or_eq_neg_of_abs_eq (hδ i) with e | e <;> simp [e]

omit [T2Space W] in
/-- A disjoint union of finitely many closed sets contains a connected set that meets one of them in
this one. -/
private theorem subset_of_isPreconnected {A : Set W} (hA : IsPreconnected A) (hA' : IsClosed A)
    {B : Fin k → Set W} (hB : ∀ i, IsClosed (B i)) (hd : Pairwise (Disjoint on B))
    (h : A ⊆ ⋃ i, B i) {i : Fin k} (hi : (A ∩ B i).Nonempty) : A ⊆ B i := by
  have hu : Disjoint (B i) (⋃ j ≠ i, B j) :=
    disjoint_iUnion₂_right.2 fun j hj => hd hj.symm
  refine ((isPreconnected_iff_subset_of_fully_disjoint_closed hA').1 hA _ _ (hB i)
    ((toFinite {j | j ≠ i}).isClosed_biUnion fun j _ => hB j) (fun x hx => ?_) hu).resolve_right
    fun h' => ?_
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (h hx)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)
  · obtain ⟨x, hx, hxi⟩ := hi
    exact disjoint_left.1 hu hxi (h' hx)

/-- Framed points are the connected components of their union. -/
private theorem range_image_subset (hξ : IsFramedPoints I N ξ) (hξ' : IsFramedPoints I N ξ')
    (h : ⋃ i, ξ i '' Icc (-1) 1 = ⋃ i, ξ' i '' Icc (-1) 1) :
    (range fun i => ξ i '' Icc (-1) 1) ⊆ range fun i => ξ' i '' Icc (-1) 1 := by
  have hc : ∀ {k : ℕ} {ζ : Fin k → ℝ → W}, IsFramedPoints I N ζ →
      ∀ i, IsPreconnected (ζ i '' Icc (-1) 1) ∧ IsClosed (ζ i '' Icc (-1) 1) := fun hζ i =>
    ⟨isPreconnected_Icc.image _ (hζ.1 i).continuousOn,
      (isCompact_Icc.image_of_continuousOn (hζ.1 i).continuousOn).isClosed⟩
  have hd : ∀ {k : ℕ} {ζ : Fin k → ℝ → W}, IsFramedPoints I N ζ →
      Pairwise (Disjoint on fun i => ζ i '' Icc (-1) 1) := fun hζ =>
    (exists_isFramedPoints_iff.1 ⟨_, hζ, fun _ => rfl⟩).2
  rintro _ ⟨i, rfl⟩
  have hx : ξ i 0 ∈ ξ i '' Icc (-1) 1 := mem_image_of_mem _ (by norm_num)
  obtain ⟨i', hx'⟩ := mem_iUnion.1 (h.subset (mem_iUnion.2 ⟨i, hx⟩))
  exact ⟨i', Subset.antisymm
    (subset_of_isPreconnected (hc hξ' i').1 (hc hξ' i').2 (fun j => (hc hξ j).2) (hd hξ)
      ((subset_iUnion _ i').trans h.superset) ⟨_, hx', hx⟩)
    (subset_of_isPreconnected (hc hξ i).1 (hc hξ i).2 (fun j => (hc hξ' j).2) (hd hξ')
      ((subset_iUnion _ i).trans h.subset) ⟨_, hx, hx'⟩)⟩

/-- **The framed points of a relative framed link are its intersection with the boundary.**  A
relative framed link of the region `N`, with any framed points, is one with the framed points `ξ`
exactly if it meets the boundary in them. -/
theorem isRelLink_iff_inter_regionBoundary [FiniteDimensional ℝ E] (hξ : IsFramedPoints I N ξ) :
    IsRelLink I N ξ L ↔
      (∃ (k' : ℕ) (ξ' : Fin k' → ℝ → W), IsFramedPoints I N ξ' ∧ IsRelLink I N ξ' L) ∧
        L ∩ regionBoundary I N = ⋃ i, ξ i '' Icc (-1) 1 := by
  refine ⟨fun h => ⟨⟨k, ξ, hξ, h⟩, h.inter_regionBoundary_eq hξ⟩, ?_⟩
  rintro ⟨⟨k', ξ', hξ', h⟩, hL⟩
  have h1 := (h.inter_regionBoundary_eq hξ').symm.trans hL
  exact (isRelLink_congr hξ' hξ (Subset.antisymm (range_image_subset hξ' hξ h1)
    (range_image_subset hξ hξ' h1.symm))).1 h

end Skein
