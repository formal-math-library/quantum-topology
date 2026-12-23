/-
The closed block of a band: the part between two levels, both level circles included.
-/
import Canon.Lemmas.Skein.FiniteGeneration.Blocks

/-!
# The closed block of a band

The part `c ([lo, hi] × N)` of a band between two of its levels, the two level circles included,
is cut into the two level pieces and the half block between them.

## Main results

* `Skein.IsBand.apply_mem_image_prod_iff`: a point of a band lies over a set of levels and a
  set of the circle exactly when its level and its point of the circle do.
* `Skein.IsBand.exists_closedBlock`: the piece which covers `c ([lo, hi] × N)`; the points of
  the two level circles over the feet are vertices.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

namespace IsBand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
  {c : ℝ × N → F} {J : Set ℝ} {Q : Set N}

/-- A point of a band, at a level of the band, lies in the image of a product of a set of
levels of the band with a set of the circle exactly when its level and its point of the circle
lie in the two sets. -/
theorem apply_mem_image_prod_iff (hc : IsBand I c J) {S : Set ℝ} (hS : S ⊆ J) {T : Set N}
    {s : ℝ} (hs : s ∈ J) {y : N} : c (s, y) ∈ c '' (S ×ˢ T) ↔ s ∈ S ∧ y ∈ T := by
  constructor
  · rintro ⟨⟨s', y'⟩, ⟨hs', hy'⟩, h⟩
    obtain ⟨rfl, rfl⟩ := hc.eq_of_eq (hS hs') hs h
    exact ⟨hs', hy'⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(s, y), ⟨h1, h2⟩, rfl⟩

/-- **The closed block.**  The part of a band between two levels `lo < hi`, the two level
circles included, is covered by a piece without rays whose cells lie strictly between the two
levels, and of which the points of the two level circles over the feet are vertices. -/
theorem exists_closedBlock (hc : IsBand I c J) {lo hi : ℝ} (hlh : lo < hi) (hJ : Icc lo hi ⊆ J)
    (A : ArcSystem N Q) :
    ∃ P : CutPiece I F, (∀ a, P.ray a = false) ∧
      (∀ j, range (P.cell j) ⊆ c '' (Ioo lo hi ×ˢ univ)) ∧
      P.carrier = c '' (Icc lo hi ×ˢ univ) ∧
      (∀ q ∈ Q, P.IsVertex (c (lo, q))) ∧ ∀ q ∈ Q, P.IsVertex (c (hi, q)) := by
  have hlo : lo ∈ J := hJ ⟨le_rfl, hlh.le⟩
  have hhi : hi ∈ J := hJ ⟨hlh.le, le_rfl⟩
  have hIoo : Ioo lo hi ⊆ J := Ioo_subset_Icc_self.trans hJ
  have hpair : ({lo, hi} : Set ℝ) ⊆ J := by
    rintro s (rfl | rfl)
    · exact hlo
    · exact hhi
  obtain ⟨P₁, hcell₁, hray₁, hcar₁, hv₁⟩ := hc.exists_levelPiece hlo A
  obtain ⟨P₂, hray₂, hcell₂, hcar₂, hvlo, hvhi⟩ := hc.exists_halfBlock hlh hJ A
  obtain ⟨P₃, hcell₃, hray₃, hcar₃, hv₃⟩ := hc.exists_levelPiece hhi A
  -- the lower level circle fits the half block
  have h12 : P₁.Fits P₂ := by
    rintro z ⟨hz, hz'⟩
    rw [hcar₁] at hz
    obtain ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩ := hz
    obtain rfl : s = lo := hs
    refine ⟨fun j => (hcell₁.false j).elim, fun j hj => ?_, ?_, hvlo y⟩
    · exact lt_irrefl _ ((hc.apply_mem_image_prod_iff hIoo hlo).1 (hcell₂ j hj)).1.1
    · rw [hcar₂] at hz'
      rcases hz' with h | h
      · exact absurd ((hc.apply_mem_image_prod_iff hIoo hlo).1 h).1.1 (lt_irrefl _)
      · exact hv₁ y ((hc.apply_mem_image_prod_iff hpair hlo).1 h).2
  -- the upper level circle fits the two
  have h123 : (P₁.union P₂ h12).Fits P₃ := by
    rintro z ⟨hz, hz'⟩
    rw [hcar₃] at hz'
    obtain ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩ := hz'
    obtain rfl : s = hi := hs
    have hnot₁ : c (s, y) ∉ P₁.carrier := by
      rw [hcar₁]
      intro h
      have h' := ((hc.apply_mem_image_prod_iff (singleton_subset_iff.2 hlo) hhi).1 h).1
      exact hlh.ne' h'
    rw [CutPiece.carrier_union, mem_union] at hz
    have hz₂ : c (s, y) ∈ P₂.carrier := hz.resolve_left hnot₁
    have hyQ : y ∈ Q := by
      rw [hcar₂] at hz₂
      rcases hz₂ with h | h
      · exact absurd ((hc.apply_mem_image_prod_iff hIoo hhi).1 h).1.2 (lt_irrefl _)
      · exact ((hc.apply_mem_image_prod_iff hpair hhi).1 h).2
    refine ⟨?_, fun j => (hcell₃.false j).elim, ?_, hv₃ y hyQ⟩
    · rintro (j | j) hj
      · exact (hcell₁.false j).elim
      · exact lt_irrefl _ ((hc.apply_mem_image_prod_iff hIoo hhi).1 (hcell₂ j hj)).1.2
    · exact (CutPiece.isVertex_union_iff h12 _).2
        ⟨CutPiece.isVertex_of_notMem_carrier hnot₁, hvhi y⟩
  refine ⟨(P₁.union P₂ h12).union P₃ h123, ?_, ?_, ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rintro ((a | a) | a)
    · exact hray₁ a
    · exact hray₂ a
    · exact hray₃ a
  · rintro ((j | j) | j)
    · exact (hcell₁.false j).elim
    · exact hcell₂ j
    · exact (hcell₃.false j).elim
  · rw [CutPiece.carrier_union, CutPiece.carrier_union, hcar₁, hcar₂, hcar₃]
    ext z
    constructor
    · rintro ((h | h | h) | h)
      · exact image_mono (prod_mono (singleton_subset_iff.2 (left_mem_Icc.2 hlh.le)) subset_rfl) h
      · exact image_mono (prod_mono Ioo_subset_Icc_self subset_rfl) h
      · refine image_mono (prod_mono ?_ (subset_univ _)) h
        rintro s (rfl | rfl)
        · exact ⟨le_rfl, hlh.le⟩
        · exact ⟨hlh.le, le_rfl⟩
      · exact image_mono (prod_mono (singleton_subset_iff.2 (right_mem_Icc.2 hlh.le)) subset_rfl) h
    · rintro ⟨⟨s, y⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      rcases h1.eq_or_lt with rfl | h1
      · exact Or.inl (Or.inl ⟨(lo, y), ⟨rfl, mem_univ _⟩, rfl⟩)
      · rcases h2.eq_or_lt with rfl | h2
        · exact Or.inr ⟨(s, y), ⟨rfl, mem_univ _⟩, rfl⟩
        · exact Or.inl (Or.inr (Or.inl ⟨(s, y), ⟨⟨h1, h2⟩, mem_univ _⟩, rfl⟩))
  · refine (CutPiece.isVertex_union_iff h123 _).2
      ⟨(CutPiece.isVertex_union_iff h12 _).2 ⟨hv₁ q hq, hvlo q⟩, ?_⟩
    refine CutPiece.isVertex_of_notMem_carrier ?_
    rw [hcar₃]
    intro h
    exact hlh.ne ((hc.apply_mem_image_prod_iff (singleton_subset_iff.2 hhi) hlo).1 h).1
  · refine (CutPiece.isVertex_union_iff h123 _).2
      ⟨(CutPiece.isVertex_union_iff h12 _).2 ⟨?_, hvhi q⟩, hv₃ q hq⟩
    refine CutPiece.isVertex_of_notMem_carrier ?_
    rw [hcar₁]
    intro h
    exact hlh.ne' ((hc.apply_mem_image_prod_iff (singleton_subset_iff.2 hlo) hhi).1 h).1

end IsBand

end Skein
