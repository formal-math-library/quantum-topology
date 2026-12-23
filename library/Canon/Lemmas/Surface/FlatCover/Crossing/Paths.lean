/-
Bands along chains of pieces.
-/
import Canon.Lemmas.Surface.FlatCover.CompleteLeaves
import Canon.Lemmas.Surface.FlatCover.Crossing.Bounded
import Canon.Lemmas.Surface.FlatCover.Parity.Chain
import Mathlib.Data.Fin.SuccPredOrder

/-!
# Bands along chains

A chain of pieces is connected. One from a regular point to its translate is a band: the vertical
leaves through its vertical pieces are countably many, the others meet its horizontal pieces.

* `Surface.FlatCover.exists_band`.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}

/-- The deck group keeps the regular points. -/
theorem exists_chart_smul (γ : G) {y : X} (h : ∃ e ∈ D.charts, y ∈ e.source) :
    ∃ e ∈ D.charts, γ • y ∈ e.source := by
  obtain ⟨e, he, hy⟩ := h
  obtain ⟨e', he', -, -, h', -⟩ :=
    D.natural_smul (D.isNatural_symm he) γ (e y) (e.map_source hy)
  exact ⟨e', he', by simpa [e.left_inv hy] using h'⟩

/-- The pieces of a chain form a connected set. -/
theorem IsPieces.isPreconnected_chain {m : ℕ} {k : Fin (m + 1) → ℝ → X} {b : Fin (m + 1) → ℝ}
    (hP : D.IsPieces k b) (hch : ∀ i : Fin m, k i.castSucc (b i.castSucc) = k i.succ 0) :
    IsPreconnected (pieceSet k b) := by
  refine IsPreconnected.iUnion_of_chain (fun i => isPreconnected_Icc.image _ (hP.continuousOn i))
    fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    rw [Order.succ_eq_iff_isMax.2 fun j _ => Fin.le_last j, inter_self]
    exact ⟨_, 0, ⟨le_rfl, (hP.length_pos _).le⟩, rfl⟩
  | cast j =>
    rw [Fin.orderSucc_castSucc]
    exact ⟨_, ⟨_, ⟨(hP.length_pos _).le, le_rfl⟩, rfl⟩, 0, ⟨le_rfl, (hP.length_pos _).le⟩,
      (hch j).symm⟩

/-- The empty family of pieces. -/
theorem isPieces_empty : D.IsPieces (Fin.elim0 (α := ℝ → X)) (Fin.elim0 (α := ℝ)) :=
  ⟨fun i => i.elim0, fun i => i.elim0, locallyFinite_of_finite _⟩

/-- **A band.** A chain from a regular point to its translate is a band: off its horizontal
pieces it meets only the leaves through its vertical ones. -/
theorem exists_band [T2Space X] [PreconnectedSpace X] [Nonempty X] (γ : G) :
    Nonempty (D.Band γ) := by
  classical
  obtain ⟨y, -, hyr⟩ := D.exists_regular_mem (univ_mem (f := 𝓝 (Classical.arbitrary X)))
  obtain ⟨m, k, b, hk, hk0, hk1, hch, -, -⟩ := (isPieces_empty (D := D)).exists_chain isOpen_univ
    isPreconnected_univ (mem_univ y) (mem_univ (γ • y)) hyr (exists_chart_smul γ hyr)
    (by simp [pieceSet]) (by simp [pieceSet])
  let len : Fin (m + 1) → ℝ := fun i => if D.IsHSeg (k i) (Icc 0 (b i)) then b i else -1
  refine ⟨⟨pieceSet k b, y, m + 1, k, len,
    ⋃ i, {L | k i 0 ∈ L ∧ ∃ m', D.IsVSeg m' univ ∧ L = range m'}, countable_iUnion fun i => ?_,
    isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (hk.continuousOn i),
    hk.isPreconnected_chain hch, mem_iUnion.2 ⟨0, 0, ⟨le_rfl, (hk.length_pos 0).le⟩, hk0⟩,
    mem_iUnion.2 ⟨Fin.last m, _, ⟨(hk.length_pos _).le, le_rfl⟩, hk1⟩, fun i => ?_,
    fun m' hm' hmeet => ?_⟩⟩
  · refine Set.Subsingleton.countable ?_
    rintro _ ⟨h, m₁, hm₁, rfl⟩ _ ⟨h', m₂, hm₂, rfl⟩
    exact hm₁.range_eq hm₂ ⟨_, h, h'⟩
  · by_cases h : D.IsHSeg (k i) (Icc 0 (b i))
    · simp [len, h]
    · simp only [len, if_neg h]
      rw [Icc_eq_empty (by norm_num)]
      exact fun z hz => absurd hz (by simp)
  · obtain ⟨x, hxm, hx⟩ := hmeet
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
    by_cases h : D.IsHSeg (k i) (Icc 0 (b i))
    · exact .inr ⟨i, t, by simpa [len, h] using ht, hxm⟩
    · refine .inl (mem_iUnion.2 ⟨i, ?_, m', hm', rfl⟩)
      exact hm'.image_subset_range ((hk.isSeg i).resolve_left h) isPreconnected_Icc ht hxm
        ⟨0, ⟨le_rfl, (hk.length_pos i).le⟩, rfl⟩

end Surface.FlatCover
