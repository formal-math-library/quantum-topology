/-
Points and staircases off a locally finite family of leaves.
-/
import Canon.Lemmas.Surface.FlatCover.Parity.Chain
import Canon.Lemmas.Surface.FlatCover.Parity.Side
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Staircases off leaves

Proper leaves with locally finite ranges are cut into unit pieces; so a connected open set has
regular points off them, and two such points are joined in it by staircases with all vertices off
them.

* `Surface.FlatCover.exists_regular_notMem_leaves`, `exists_chain_notMem_leaves`.
-/

open Filter Topology Set

namespace Surface.FlatCover

variable {G X κ : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {l : κ → ℝ → X}

/-- The unit pieces of a family of leaves. -/
def unitPieces (l : κ → ℝ → X) : κ × ℤ → ℝ → X :=
  fun p r => l p.1 (r + p.2)

omit [TopologicalSpace X] in
/-- The unit pieces fill the leaves. -/
theorem pieceSet_unitPieces (l : κ → ℝ → X) :
    pieceSet (unitPieces l) (fun _ => 1) = ⋃ k, range (l k) := by
  refine Subset.antisymm (iUnion_subset fun p => ?_) (iUnion_subset fun k => ?_)
  · rintro _ ⟨r, -, rfl⟩
    exact mem_iUnion.2 ⟨p.1, mem_range_self _⟩
  · rintro _ ⟨t, rfl⟩
    refine mem_iUnion.2 ⟨(k, ⌊t⌋), t - ⌊t⌋, ⟨?_, ?_⟩, by simp [unitPieces]⟩
    · linarith [Int.floor_le t]
    · linarith [Int.lt_floor_add_one t]

/-- The unit pieces of proper leaves with locally finite ranges are a family of pieces. -/
theorem isPieces_unitPieces [LocallyCompactSpace X] (hl : ∀ k, D.IsHSeg (l k) univ)
    (hprop : ∀ k, ∀ C : Set X, IsCompact C → IsCompact (l k ⁻¹' C))
    (hlf : LocallyFinite fun k => range (l k)) :
    D.IsPieces (unitPieces l) (fun _ => 1) where
  length_pos _ := one_pos
  isSeg p := Or.inl (((hl p.1).comp_add_const (p.2 : ℝ) (mapsTo_univ _ _)).mono (subset_univ _))
  locallyFinite x := by
    obtain ⟨V, hV, hfin⟩ := hlf x
    obtain ⟨C, hC, hxC⟩ := exists_compact_mem_nhds x
    refine ⟨V ∩ C, inter_mem hV hxC, ?_⟩
    refine (hfin.biUnion (t := fun k => {k} ×ˢ {n : ℤ | ∃ r ∈ Icc (0 : ℝ) 1,
      r + n ∈ l k ⁻¹' C}) fun k _ => (finite_singleton k).prod ?_).subset ?_
    · obtain ⟨lo, hlo⟩ := (hprop k C hC).bddBelow
      obtain ⟨hi, hhi⟩ := (hprop k C hC).bddAbove
      refine (finite_Icc ⌈lo - 1⌉ ⌊hi⌋).subset fun n ⟨r, hr, hn⟩ => ⟨?_, ?_⟩
      · exact Int.ceil_le.2 (by linarith [hlo hn, hr.2])
      · exact Int.le_floor.2 (by linarith [hhi hn, hr.1])
    · rintro ⟨k, n⟩ ⟨y, ⟨r, hr, rfl⟩, hyV, hyC⟩
      exact mem_biUnion (show k ∈ {k | (range (l k) ∩ V).Nonempty} from
        ⟨_, mem_range_self _, hyV⟩) ⟨rfl, r, hr, hyC⟩

/-- A nonempty open set has a regular point off proper leaves with locally finite ranges. -/
theorem exists_regular_notMem_leaves [T2Space X] [LocallyCompactSpace X] {W : Set X}
    (hW : IsOpen W) (hne : W.Nonempty) (hl : ∀ k, D.IsHSeg (l k) univ)
    (hprop : ∀ k, ∀ C : Set X, IsCompact C → IsCompact (l k ⁻¹' C))
    (hlf : LocallyFinite fun k => range (l k)) :
    ∃ y ∈ W, (∃ e ∈ D.charts, y ∈ e.source) ∧ ∀ k, y ∉ range (l k) := by
  have hP := isPieces_unitPieces hl hprop hlf
  have hset := pieceSet_unitPieces l
  obtain ⟨x, hxW, hx⟩ := hP.dense_compl.inter_open_nonempty W hW hne
  obtain ⟨y, ⟨hyW, hy⟩, hyr⟩ := D.exists_regular_mem
    ((hW.inter hP.isClosed_pieceSet.isOpen_compl).mem_nhds ⟨hxW, hx⟩)
  exact ⟨y, hyW, hyr, fun k hk => hy (hset.symm ▸ mem_iUnion.2 ⟨k, hk⟩)⟩

/-- In a connected open set two regular points off proper leaves with locally finite ranges are
joined by pieces beginning off them. -/
theorem exists_chain_notMem_leaves [T2Space X] [LocallyCompactSpace X] {W : Set X}
    (hW : IsOpen W) (hWc : IsPreconnected W) (hl : ∀ k, D.IsHSeg (l k) univ)
    (hprop : ∀ k, ∀ C : Set X, IsCompact C → IsCompact (l k ⁻¹' C))
    (hlf : LocallyFinite fun k => range (l k)) {y z : X} (hy : y ∈ W) (hz : z ∈ W)
    (hyr : ∃ e ∈ D.charts, y ∈ e.source) (hzr : ∃ e ∈ D.charts, z ∈ e.source)
    (hyl : ∀ k, y ∉ range (l k)) (hzl : ∀ k, z ∉ range (l k)) :
    ∃ (m : ℕ) (g : Fin (m + 1) → ℝ → X) (a : Fin (m + 1) → ℝ), D.IsPieces g a ∧
      g 0 0 = y ∧ g (Fin.last m) (a (Fin.last m)) = z ∧
      (∀ i : Fin m, g i.castSucc (a i.castSucc) = g i.succ 0) ∧ pieceSet g a ⊆ W ∧
      ∀ i k, g i 0 ∉ range (l k) := by
  have hP := isPieces_unitPieces hl hprop hlf
  have hset := pieceSet_unitPieces l
  obtain ⟨m, g, a, hg, h0, h1, hj, hsub, hoff⟩ := hP.exists_chain hW hWc hy hz hyr hzr
    (hset ▸ by simpa using hyl) (hset ▸ by simpa using hzl)
  exact ⟨m, g, a, hg, h0, h1, hj, hsub, fun i k hk => hoff i (hset.symm ▸ mem_iUnion.2 ⟨k, hk⟩)⟩

end Surface.FlatCover
