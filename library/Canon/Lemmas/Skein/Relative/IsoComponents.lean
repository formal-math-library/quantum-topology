/-
The bands of two parametrisations of one relative framed link.
-/
import Canon.Skein.Relative
import Canon.Lemmas.Skein.ComponentCount

/-!
# The bands of two parametrisations of one relative framed link

A relative framed link is a subset, and it has many parametrisations
(`Skein.IsRelLinkParam`).  The closed bands and the rectangles of a parametrisation are
connected, closed and pairwise disjoint, so they are the connected components of the link.
Hence two parametrisations of one link have the same closed bands and the same rectangles, up
to bijections of the indices: a rectangle corresponds to a rectangle because it contains a
framed point, and every framed point lies on a rectangle of each parametrisation.

## Main results

* `Skein.IsRelLinkParam.exists_equiv_of_set_eq`: the matching of the closed bands and of the
  rectangles of two parametrisations of one relative framed link.
-/

open Set Function
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {n m n' m' : ℕ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {b' : Fin n' → ℝ × ℝ → W}
  {a' : Fin m' → ℝ × ℝ → W}

/-- The pieces of a parametrised relative framed link: its closed bands and its rectangles. -/
private def relPiece (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) : Fin n ⊕ Fin m → Set W :=
  Sum.elim (fun i => b i '' (univ ×ˢ Icc (-1 : ℝ) 1))
    fun j => a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] in
/-- A parametrised relative framed link is the union of its pieces. -/
private theorem iUnion_relPiece (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) :
    ⋃ x, relPiece b a x = bandSet b ∪ arcSet a := by
  rw [iUnion_sum]
  congr 1
  · rw [bandSet_eq_iUnion]
    rfl
  · ext x
    simp only [relPiece, Sum.elim_inr, mem_iUnion, mem_image, mem_prod, mem_Icc, Prod.exists,
      arcSet, mem_ofPred_eq]
    constructor
    · rintro ⟨j, s, t, ⟨⟨hs0, hs1⟩, ht⟩, rfl⟩
      exact ⟨j, s, t, hs0, hs1, abs_le.2 ht, rfl⟩
    · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
      exact ⟨j, s, t, ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, rfl⟩

/-- The pieces of a parametrised relative framed link are connected. -/
private theorem IsRelLinkParam.isConnected_relPiece (h : IsRelLinkParam I N ξ b a)
    (x : Fin n ⊕ Fin m) : IsConnected (relPiece b a x) := by
  rcases x with i | j
  · exact h.1.isConnected_band i
  · exact ((isConnected_Icc zero_le_one).prod (isConnected_Icc (by norm_num))).image _
      (h.2.2.1 j).continuousOn

/-- The pieces of a parametrised relative framed link are closed. -/
private theorem IsRelLinkParam.isClosed_relPiece (h : IsRelLinkParam I N ξ b a)
    (x : Fin n ⊕ Fin m) : IsClosed (relPiece b a x) := by
  rcases x with i | j
  · exact (h.1.isCompact_band i).isClosed
  · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (h.2.2.1 j).continuousOn).isClosed

/-- The pieces of a parametrised relative framed link are pairwise disjoint. -/
private theorem IsRelLinkParam.pairwise_disjoint_relPiece (h : IsRelLinkParam I N ξ b a) :
    Pairwise (Disjoint on relPiece b a) := by
  have hba : ∀ i j, Disjoint (relPiece b a (Sum.inl i)) (relPiece b a (Sum.inr j)) := by
    intro i j
    rw [Set.disjoint_left]
    rintro x ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ ⟨p, hp, hpx⟩
    exact h.2.2.2.2.2.1 i j s t (abs_le.2 ht) p hp hpx.symm
  rintro (i | j) (i' | j') hne
  · exact h.1.pairwise_disjoint_band fun hii => hne (congrArg Sum.inl hii)
  · exact hba i j'
  · exact (hba i' j).symm
  · rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨p, hp, rfl⟩ ⟨p', hp', hpx⟩
    exact hne (congrArg Sum.inr (h.2.2.2.2.1 j' j p' hp' p hp hpx).1.symm)

/-- **The bands of two parametrisations of one relative framed link.**  Two parametrisations of
one relative framed link have the same closed bands and the same rectangles, up to bijections of
the indices. -/
theorem IsRelLinkParam.exists_equiv_of_set_eq (h : IsRelLinkParam I N ξ b a)
    (h' : IsRelLinkParam I N ξ b' a')
    (hL : bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a') :
    ∃ (σ : Fin n' ≃ Fin n) (τ : Fin m' ≃ Fin m),
      (∀ i, b' i '' (univ ×ˢ Icc (-1 : ℝ) 1) = b (σ i) '' (univ ×ˢ Icc (-1 : ℝ) 1)) ∧
      ∀ j, a' j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
        a (τ j) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv h'.isConnected_relPiece h'.isClosed_relPiece
    h'.pairwise_disjoint_relPiece h.isConnected_relPiece h.isClosed_relPiece
    h.pairwise_disjoint_relPiece (by rw [iUnion_relPiece, iUnion_relPiece, hL])
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp0 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨left_mem_Icc.2 zero_le_one, hz⟩
  have hp1 : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨right_mem_Icc.2 zero_le_one, hz⟩
  -- a rectangle of one parametrisation and a rectangle of the other share a framed point
  have key : ∀ {n₁ m₁ n₂ m₂ : ℕ} {b₁ : Fin n₁ → ℝ × ℝ → W} {a₁ : Fin m₁ → ℝ × ℝ → W}
      {b₂ : Fin n₂ → ℝ × ℝ → W} {a₂ : Fin m₂ → ℝ × ℝ → W}, IsRelLinkParam I N ξ b₁ a₁ →
      IsRelLinkParam I N ξ b₂ a₂ → ∀ j₁ : Fin m₁, ∃ j₂ : Fin m₂,
        (relPiece b₁ a₁ (Sum.inr j₁) ∩ relPiece b₂ a₂ (Sum.inr j₂)).Nonempty := by
    intro n₁ m₁ n₂ m₂ b₁ a₁ b₂ a₂ h₁ h₂ j₁
    obtain ⟨i, i', hi⟩ := h₁.2.2.2.2.2.2.2.1 j₁
    have hi0 : a₁ j₁ (0, 0) = ξ i 0 := by
      have := (hi 0 hz).1
      rwa [neg_zero] at this
    obtain ⟨j₂, hj₂⟩ := h₂.2.2.2.2.2.2.2.2 i
    refine ⟨j₂, ξ i 0, ⟨(0, 0), hp0, hi0⟩, ?_⟩
    rcases hj₂ with hj₂ | hj₂
    · exact ⟨(0, 0), hp0, hj₂⟩
    · exact ⟨(1, 0), hp1, hj₂⟩
  -- the bijection maps rectangles to rectangles, in both directions
  have hr : ∀ j' : Fin m', ∃ j : Fin m, e (Sum.inr j') = Sum.inr j := by
    intro j'
    obtain ⟨j, x, hx', hx⟩ := key h' h j'
    refine ⟨j, ?_⟩
    by_contra hne
    rw [he] at hx'
    exact (h.pairwise_disjoint_relPiece hne).le_bot ⟨hx', hx⟩
  have hr' : ∀ j : Fin m, ∃ j' : Fin m', e.symm (Sum.inr j) = Sum.inr j' := by
    intro j
    obtain ⟨j', x, hx, hx'⟩ := key h h' j
    refine ⟨j', ?_⟩
    by_contra hne
    have hx2 : x ∈ relPiece b' a' (e.symm (Sum.inr j)) := by
      rw [he, e.apply_symm_apply]
      exact hx
    exact (h'.pairwise_disjoint_relPiece hne).le_bot ⟨hx2, hx'⟩
  -- hence closed bands to closed bands
  have hl : ∀ i' : Fin n', ∃ i : Fin n, e (Sum.inl i') = Sum.inl i := by
    intro i'
    rcases hei : e (Sum.inl i') with i | j
    · exact ⟨i, rfl⟩
    · obtain ⟨j', hj'⟩ := hr' j
      rw [← hei, e.symm_apply_apply] at hj'
      exact absurd hj' (by simp)
  have hl' : ∀ i : Fin n, ∃ i' : Fin n', e.symm (Sum.inl i) = Sum.inl i' := by
    intro i
    rcases hei : e.symm (Sum.inl i) with i' | j'
    · exact ⟨i', rfl⟩
    · obtain ⟨j, hj⟩ := hr j'
      rw [← hei, e.apply_symm_apply] at hj
      exact absurd hj (by simp)
  choose fl hfl using hl
  choose gl hgl using hl'
  choose fr hfr using hr
  choose gr hgr using hr'
  refine ⟨⟨fl, gl, fun i' => ?_, fun i => ?_⟩, ⟨fr, gr, fun j' => ?_, fun j => ?_⟩,
    fun i' => ?_, fun j' => ?_⟩
  · have := hgl (fl i')
    rw [← hfl, e.symm_apply_apply] at this
    exact (Sum.inl_injective this).symm
  · have := hfl (gl i)
    rw [← hgl, e.apply_symm_apply] at this
    exact (Sum.inl_injective this).symm
  · have := hgr (fr j')
    rw [← hfr, e.symm_apply_apply] at this
    exact (Sum.inr_injective this).symm
  · have := hfr (gr j)
    rw [← hgr, e.apply_symm_apply] at this
    exact (Sum.inr_injective this).symm
  · have := he (Sum.inl i')
    rwa [hfl] at this
  · have := he (Sum.inr j')
    rwa [hfr] at this

end Skein
