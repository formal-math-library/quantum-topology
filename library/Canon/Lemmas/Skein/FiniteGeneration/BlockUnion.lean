/-
Adding the product blocks of a band to a piece of a cut system.
-/
import Canon.Lemmas.Skein.FiniteGeneration.Blocks
import Canon.Lemmas.Skein.FiniteGeneration.PlaneChart

/-!
# Adding product blocks to a piece of a cut system

A piece of a cut system which reaches a band `c : ℝ × N → F` of the surface only along level
circles is extended into the band by the product blocks of `Skein.IsBand.exists_halfBlock`,
`Skein.IsBand.exists_levelPiece` and `Skein.IsBand.exists_endBlock`.  The hypotheses are stated
through the parts of the surface which the piece covers; that the blocks fit the piece follows,
because the cells of a piece are open.

## Main results

* `Skein.IsBand.exists_union_halfBlock`: a piece which meets the band between two levels only in
  these two levels, with vertices over the feet, is extended by the half block between them.
* `Skein.IsBand.exists_union_levelPiece`: a piece which meets a level circle only over the feet,
  in vertices, is extended by the level circle.
* `Skein.IsBand.exists_union_endBlock`: a piece which meets the band below a level only in this
  level, with vertices over the feet, is extended by the end block, whose edges are rays.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
  {c : ℝ × N → F} {J : Set ℝ} {Q : Set N}

namespace IsBand

/-- A band is continuous at the points of its levels. -/
theorem continuousAt (hc : IsBand I c J) {s : ℝ} (hs : s ∈ J) (y : N) : ContinuousAt c (s, y) :=
  (hc.isLocalDiffeomorphAt (s, y) hs).contMDiffAt.continuousAt

/-- An open set which contains a point of the band over a level in the closure of an interval
of levels contains a point over the same point of the circle at a level of the interval. -/
theorem exists_mem_of_mem_closure (hc : IsBand I c J) {s : ℝ} (hs : s ∈ J) (y : N) {S : Set ℝ}
    (hsS : s ∈ closure S) {U : Set F} (hU : IsOpen U) (hz : c (s, y) ∈ U) :
    ∃ t ∈ S, c (t, y) ∈ U := by
  have hf : ContinuousAt (fun t : ℝ => c (t, y)) s :=
    (hc.continuousAt hs y).comp (f := fun t : ℝ => (t, y))
      (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨t, ht, htS⟩ := mem_closure_iff_nhds.1 hsS _ (hf.preimage_mem_nhds (hU.mem_nhds hz))
  exact ⟨t, htS, ht⟩

variable (hc : IsBand I c J) (A : ArcSystem N Q) (P : CutPiece I F)

include hc A in
/-- **Adding a half block.**  Let a piece meet the part of a band between two levels `lo < hi`
only in points of these two levels, and let the points of the two levels over the feet be
vertices of the piece.  Then there is a piece which covers in addition the band strictly between
the two levels and the points of the two levels over the feet; the vertices of the given piece
outside the open band remain vertices. -/
theorem exists_union_halfBlock {lo hi : ℝ} (hlh : lo < hi) (hJ : Icc lo hi ⊆ J)
    (hP : P.carrier ∩ c '' (Icc lo hi ×ˢ univ) ⊆ c '' ({lo, hi} ×ˢ univ))
    (hV : ∀ q ∈ Q, P.IsVertex (c (lo, q)) ∧ P.IsVertex (c (hi, q))) :
    ∃ P' : CutPiece I F, ((∀ a, P.ray a = false) → ∀ a, P'.ray a = false) ∧
      P'.carrier = P.carrier ∪ c '' (Ioo lo hi ×ˢ univ) ∪ c '' ({lo, hi} ×ˢ Q) ∧
      ∀ z, P.IsVertex z → z ∉ c '' (Ioo lo hi ×ˢ univ) → P'.IsVertex z := by
  obtain ⟨B, hBray, hBcell, hBcar, hBlo, hBhi⟩ := hc.exists_halfBlock hlh hJ A
  have hlo : lo ∈ J := hJ ⟨le_rfl, hlh.le⟩
  have hhi : hi ∈ J := hJ ⟨hlh.le, le_rfl⟩
  have hIoo : Ioo lo hi ⊆ J := Ioo_subset_Icc_self.trans hJ
  -- a point of one of the two levels lies in no cell of the block
  have hBnot : ∀ s ∈ ({lo, hi} : Set ℝ), ∀ y j, c (s, y) ∉ range (B.cell j) := by
    intro s hs y j hmem
    obtain ⟨⟨t, y'⟩, ⟨ht, -⟩, heq⟩ := hBcell j hmem
    have hsJ : s ∈ J := by
      rcases hs with rfl | rfl
      · exact hlo
      · exact hhi
    obtain ⟨h1, -⟩ := hc.eq_of_eq (hIoo ht) hsJ heq
    rcases hs with rfl | rfl
    · exact absurd h1 ht.1.ne'
    · exact absurd h1 ht.2.ne
  -- a point of one of the two levels lies in no cell of the piece
  have hPnot : ∀ s ∈ ({lo, hi} : Set ℝ), ∀ y j, c (s, y) ∉ range (P.cell j) := by
    intro s hs y j hmem
    have hsJ : s ∈ J := by
      rcases hs with rfl | rfl
      · exact hlo
      · exact hhi
    have hcl : s ∈ closure (Ioo lo hi) := by
      rw [closure_Ioo hlh.ne]
      rcases hs with rfl | rfl
      · exact ⟨le_rfl, hlh.le⟩
      · exact ⟨hlh.le, le_rfl⟩
    obtain ⟨t, ht, htU⟩ := hc.exists_mem_of_mem_closure hsJ y hcl
      (P.isPlaneChart_cell j).isOpen_range hmem
    obtain ⟨⟨s', y'⟩, ⟨hs', -⟩, heq⟩ := hP ⟨CutPiece.mem_carrier_of_mem_cell htU,
      ⟨(t, y), ⟨Ioo_subset_Icc_self ht, mem_univ _⟩, rfl⟩⟩
    have hs'J : s' ∈ J := by
      rcases hs' with rfl | rfl
      · exact hlo
      · exact hhi
    obtain ⟨h1, -⟩ := hc.eq_of_eq hs'J (hIoo ht) heq
    rcases hs' with rfl | rfl
    · exact absurd h1 ht.1.ne
    · exact absurd h1 ht.2.ne'
  have hfit : P.Fits B := by
    rintro z ⟨hzP, hzB⟩
    rw [hBcar] at hzB
    -- the point lies on one of the two levels, over a foot
    have hz : ∃ s ∈ ({lo, hi} : Set ℝ), ∃ q ∈ Q, c (s, q) = z := by
      rcases hzB with ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩ | ⟨⟨s, q⟩, ⟨hs, hq⟩, rfl⟩
      · exfalso
        obtain ⟨⟨s', y'⟩, ⟨hs', -⟩, heq⟩ := hP ⟨hzP,
          ⟨(t, y), ⟨Ioo_subset_Icc_self ht, mem_univ _⟩, rfl⟩⟩
        have hs'J : s' ∈ J := by
          rcases hs' with rfl | rfl
          · exact hlo
          · exact hhi
        obtain ⟨h1, -⟩ := hc.eq_of_eq hs'J (hIoo ht) heq
        rcases hs' with rfl | rfl
        · exact absurd h1 ht.1.ne
        · exact absurd h1 ht.2.ne'
      · exact ⟨s, hs, q, hq, rfl⟩
    obtain ⟨s, hs, q, hq, rfl⟩ := hz
    refine ⟨hPnot s hs q, hBnot s hs q, ?_, ?_⟩
    · rcases hs with rfl | rfl
      · exact (hV q hq).1
      · exact (hV q hq).2
    · rcases hs with rfl | rfl
      · exact hBlo q
      · exact hBhi q
  refine ⟨P.union B hfit, fun h a => ?_, ?_, fun z hz hnot => ?_⟩
  · rcases a with a | a
    · exact h a
    · exact hBray a
  · rw [CutPiece.carrier_union, hBcar, union_assoc]
  · rw [CutPiece.isVertex_union_iff]
    refine ⟨hz, ?_⟩
    by_cases hzB : z ∈ B.carrier
    · rw [hBcar] at hzB
      rcases hzB with h | ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩
      · exact absurd h hnot
      · rcases hs with rfl | rfl
        · exact hBlo y
        · exact hBhi y
    · exact CutPiece.isVertex_of_notMem_carrier hzB

include hc A in
/-- **Adding a level circle.**  Let a piece meet a level circle of a band only in points over
the feet, and let the points of the circle over the feet be vertices of the piece.  Then there
is a piece which covers in addition the level circle; the points of the circle over the feet are
vertices of it, and the vertices of the given piece outside the circle remain vertices. -/
theorem exists_union_levelPiece {m : ℝ} (hm : m ∈ J)
    (hP : P.carrier ∩ c '' ({m} ×ˢ univ) ⊆ c '' ({m} ×ˢ Q))
    (hV : ∀ q ∈ Q, P.IsVertex (c (m, q))) :
    ∃ P' : CutPiece I F, ((∀ a, P.ray a = false) → ∀ a, P'.ray a = false) ∧
      P'.carrier = P.carrier ∪ c '' ({m} ×ˢ univ) ∧ (∀ q ∈ Q, P'.IsVertex (c (m, q))) ∧
      ∀ z, P.IsVertex z → z ∉ c '' ({m} ×ˢ univ) → P'.IsVertex z := by
  obtain ⟨L, hLcell, hLray, hLcar, hLv⟩ := hc.exists_levelPiece hm A
  -- a point of the level circle over a foot lies in no cell of the piece
  have hPnot : ∀ q ∈ Q, ∀ j, c (m, q) ∉ range (P.cell j) := by
    intro q hq j hmem
    obtain ⟨a, rfl, -⟩ := A.existsUnique_arc_one q hq
    have hf : ContinuousAt (fun t : ℝ => c (m, A.arc a t)) 1 :=
      (hc.continuousAt hm (A.arc a 1)).comp (f := fun t : ℝ => (m, A.arc a t))
        (continuousAt_const.prodMk (A.isLocalDiffeomorph_arc a).contMDiff.continuous.continuousAt)
    have hcl : (1 : ℝ) ∈ closure (Ioo (-1 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num)]
      exact ⟨by norm_num, le_rfl⟩
    obtain ⟨t, htU, ht⟩ := mem_closure_iff_nhds.1 hcl _
      (hf.preimage_mem_nhds ((P.isPlaneChart_cell j).isOpen_range.mem_nhds hmem))
    obtain ⟨⟨s', q'⟩, ⟨hs', hq'⟩, heq⟩ := hP ⟨CutPiece.mem_carrier_of_mem_cell htU,
      ⟨(m, A.arc a t), ⟨rfl, mem_univ _⟩, rfl⟩⟩
    rw [mem_singleton_iff] at hs'
    subst hs'
    obtain ⟨-, h2⟩ := hc.eq_of_eq hm hm heq
    exact A.arc_notMem ht (h2 ▸ hq')
  have hfit : P.Fits L := by
    rintro z ⟨hzP, hzL⟩
    rw [hLcar] at hzL
    obtain ⟨⟨s, q⟩, ⟨hs, hq⟩, rfl⟩ := hP ⟨hzP, hzL⟩
    rw [mem_singleton_iff] at hs
    subst hs
    exact ⟨hPnot q hq, fun j => (hLcell.false j).elim, hV q hq, hLv q hq⟩
  refine ⟨P.union L hfit, fun h a => ?_, ?_, fun q hq => ?_, fun z hz hnot => ?_⟩
  · rcases a with a | a
    · exact h a
    · exact hLray a
  · rw [CutPiece.carrier_union, hLcar]
  · exact (CutPiece.isVertex_union_iff hfit _).2 ⟨hV q hq, hLv q hq⟩
  · refine (CutPiece.isVertex_union_iff hfit _).2 ⟨hz, CutPiece.isVertex_of_notMem_carrier ?_⟩
    rw [hLcar]
    exact hnot

include hc A in
/-- **Adding an end block.**  Let a piece meet the part of a band between the level `0`, which
need not be a level of the band, and a level `hi > 0` only in points of the level `hi`, and let
the points of this level over the feet be vertices of the piece.  Then there is a piece which
covers in addition the band strictly between the two levels and the points of the level `hi`
over the feet.  The vertices of the given piece outside the open band remain vertices, and every
edge of the new piece is an edge of the given piece or a ray, which consists of the points of
the levels in `(0, hi]` over one point of the circle. -/
theorem exists_union_endBlock {hi : ℝ} (hhi : 0 < hi) (hJ : Ioc 0 hi ⊆ J)
    (hP : P.carrier ∩ c '' (Ioc 0 hi ×ˢ univ) ⊆ c '' ({hi} ×ˢ univ))
    (hV : ∀ q ∈ Q, P.IsVertex (c (hi, q))) :
    ∃ P' : CutPiece I F,
      P'.carrier = P.carrier ∪ c '' (Ioo 0 hi ×ˢ univ) ∪ c '' ({hi} ×ˢ Q) ∧
      (∀ z, P.IsVertex z → z ∉ c '' (Ioo 0 hi ×ˢ univ) → P'.IsVertex z) ∧
      ∀ a : P'.Edge, (∃ b : P.Edge, P'.edgeSet a = P.edgeSet b) ∨
        ∃ q, P'.edgeSet a = c '' (Ioc 0 hi ×ˢ {q}) := by
  obtain ⟨B, -, hBcell, hBcar, hBhi, hBedge⟩ := hc.exists_endBlock hhi hJ A
  have hhiJ : hi ∈ J := hJ ⟨hhi, le_rfl⟩
  have hIoo : Ioo 0 hi ⊆ J := Ioo_subset_Ioc_self.trans hJ
  have hBnot : ∀ y j, c (hi, y) ∉ range (B.cell j) := by
    intro y j hmem
    obtain ⟨⟨t, y'⟩, ⟨ht, -⟩, heq⟩ := hBcell j hmem
    obtain ⟨h1, -⟩ := hc.eq_of_eq (hIoo ht) hhiJ heq
    exact absurd h1 ht.2.ne
  have hPnot : ∀ y j, c (hi, y) ∉ range (P.cell j) := by
    intro y j hmem
    have hcl : hi ∈ closure (Ioo 0 hi) := by
      rw [closure_Ioo hhi.ne]
      exact ⟨hhi.le, le_rfl⟩
    obtain ⟨t, ht, htU⟩ := hc.exists_mem_of_mem_closure hhiJ y hcl
      (P.isPlaneChart_cell j).isOpen_range hmem
    obtain ⟨⟨s', y'⟩, ⟨hs', -⟩, heq⟩ := hP ⟨CutPiece.mem_carrier_of_mem_cell htU,
      ⟨(t, y), ⟨Ioo_subset_Ioc_self ht, mem_univ _⟩, rfl⟩⟩
    rw [mem_singleton_iff] at hs'
    subst hs'
    obtain ⟨h1, -⟩ := hc.eq_of_eq hhiJ (hIoo ht) heq
    exact absurd h1 ht.2.ne'
  have hfit : P.Fits B := by
    rintro z ⟨hzP, hzB⟩
    rw [hBcar] at hzB
    have hz : ∃ q ∈ Q, c (hi, q) = z := by
      rcases hzB with ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩ | ⟨⟨s, q⟩, ⟨hs, hq⟩, rfl⟩
      · exfalso
        obtain ⟨⟨s', y'⟩, ⟨hs', -⟩, heq⟩ := hP ⟨hzP,
          ⟨(t, y), ⟨Ioo_subset_Ioc_self ht, mem_univ _⟩, rfl⟩⟩
        rw [mem_singleton_iff] at hs'
        subst hs'
        obtain ⟨h1, -⟩ := hc.eq_of_eq hhiJ (hIoo ht) heq
        exact absurd h1 ht.2.ne'
      · rw [mem_singleton_iff] at hs
        subst hs
        exact ⟨q, hq, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hz
    exact ⟨hPnot q, hBnot q, hV q hq, hBhi q⟩
  refine ⟨P.union B hfit, ?_, fun z hz hnot => ?_, fun a => ?_⟩
  · rw [CutPiece.carrier_union, hBcar, union_assoc]
  · rw [CutPiece.isVertex_union_iff]
    refine ⟨hz, ?_⟩
    by_cases hzB : z ∈ B.carrier
    · rw [hBcar] at hzB
      rcases hzB with h | ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩
      · exact absurd h hnot
      · rw [mem_singleton_iff] at hs
        subst hs
        exact hBhi y
    · exact CutPiece.isVertex_of_notMem_carrier hzB
  · rcases a with a | a
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr (hBedge a)

end IsBand

end Skein
