import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Subdivision.Cells
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.CoveringCycles
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SubcomplexChains
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ChainsWithin

/-!
# The new cells in one old cell

The new cells carried by one old cell of dimension `n`, with their incidences among each other,
form a complex of free abelian groups with homology in degree `n` alone, generated there by the
coefficients of the old cell.
-/

noncomputable section

open Metric Set Topology

namespace Canon.CellularSubdivision

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- The subcomplex of the cells of dimension less than `n` and one cell of dimension `n`. -/
def cellWithSkeleton {n : ℕ} (a : Cell X n) : RelCWComplex.Subcomplex (univ : Set X) :=
  CWComplex.Subcomplex.mk' (univ : Set X)
    ((RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X) ∪ RelCWComplex.openCell n a)
    (fun l ↦ {c | l < n ∨ (⟨l, c⟩ : Σ m, Cell X m) = ⟨n, a⟩})
    (by
      rintro l ⟨c, hc | hc⟩
      · exact ((RelCWComplex.closedCell_subset_skeletonLT l c).trans
          (RelCWComplex.skeletonLT_mono (by exact_mod_cast hc))).trans subset_union_left
      · cases hc
        rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell]
        exact union_subset_union_left _ (RelCWComplex.cellFrontier_subset_skeletonLT n a))
    (by
      ext p
      simp only [mem_iUnion, mem_union, SetLike.mem_coe, CWComplex.mem_skeletonLT_iff]
      constructor
      · rintro ⟨l, ⟨c, hc | hc⟩, hp⟩
        · exact Or.inl ⟨l, by exact_mod_cast hc, c, hp⟩
        · cases hc
          exact Or.inr hp
      · rintro (⟨l, hl, c, hp⟩ | hp)
        · exact ⟨l, ⟨c, Or.inl (by exact_mod_cast hl)⟩, hp⟩
        · exact ⟨n, ⟨a, Or.inr rfl⟩, hp⟩)

/-- The lower skeleton lies in the subcomplex of a cell over it. -/
theorem skeletonLT_subset_cellWithSkeleton {n : ℕ} (a : Cell X n) :
    (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X) ⊆ cellWithSkeleton a :=
  subset_union_left

/-- The subcomplex of a cell over the lower skeleton lies in the skeleton of its dimension. -/
theorem cellWithSkeleton_subset {n : ℕ} (a : Cell X n) :
    (cellWithSkeleton a : Set X) ⊆ (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) :=
  union_subset (RelCWComplex.skeletonLT_mono (by exact_mod_cast n.le_succ))
    (RelCWComplex.openCell_subset_skeletonLT n a)

variable (X' : CellularSubdivision X) {n k : ℕ} (a : Cell X n)

/-- The new cells carried by an old cell or by the cells of lower dimension. -/
def carried : RelCWComplex.Subcomplex (univ : Set X'.Space) :=
  X'.restrict (cellWithSkeleton a)

/-- The new cells carried by the old cells of dimension less than that of a given one. -/
def below (n : ℕ) : RelCWComplex.Subcomplex (univ : Set X'.Space) :=
  X'.restrict (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ))

/-- The cells below an old cell are among those carried by it or below. -/
theorem below_subset_carried : (X'.below n : Set X'.Space) ⊆ (X'.carried a : Set X'.Space) :=
  skeletonLT_subset_cellWithSkeleton a

/-- The new cells in an old cell and below have at most its dimension. -/
theorem carried_subset :
    (X'.carried a : Set X'.Space) ⊆
      (RelCWComplex.skeletonLT (univ : Set X'.Space) (n + 1 : ℕ) : Set X'.Space) :=
  (cellWithSkeleton_subset a).trans (X'.skeleton_subset (n + 1))

/-- The new cells below have lower dimension. -/
theorem below_subset :
    (X'.below n : Set X'.Space) ⊆
      (RelCWComplex.skeletonLT (univ : Set X'.Space) (n : ℕ) : Set X'.Space) :=
  X'.skeleton_subset n

/-- The carrier of a cell below has lower dimension. -/
theorem mem_below_iff {b : Cell X'.Space k} :
    b ∈ (X'.below n).I k ↔ (X'.carrier ⟨k, b⟩).1 < n := by
  show _ ∈ (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ)).I _ ↔ _
  rw [RelCWComplex.skeletonLT_I]
  exact Nat.cast_lt (α := ℕ∞)

/-- A cell of the subcomplex of an old cell is carried by it or by a cell of lower dimension. -/
theorem mem_carried_iff {b : Cell X'.Space k} :
    b ∈ (X'.carried a).I k ↔ (X'.carrier ⟨k, b⟩).1 < n ∨ X'.carrier ⟨k, b⟩ = ⟨n, a⟩ :=
  Iff.rfl

/-- A cell of the subcomplex of an old cell with another carrier lies below. -/
theorem mem_below_of_mem_carried {b : Cell X'.Space k} (hb : b ∈ (X'.carried a).I k)
    (hnb : X'.carrier ⟨k, b⟩ ≠ ⟨n, a⟩) : b ∈ (X'.below n).I k :=
  X'.mem_below_iff.2 (((X'.mem_carried_iff a).1 hb).resolve_right hnb)

/-- A new cell is incident to a cell of the same or a lower carrier alone. -/
theorem cellIncidence_eq_zero_of_below {b : Cell X'.Space (k + 1)}
    (hb : b ∈ (X'.below n).I (k + 1)) {c : Cell X'.Space k} (hc : X'.carrier ⟨k, c⟩ = ⟨n, a⟩) :
    cellIncidence b c = 0 :=
  cellIncidence_eq_zero _ hb fun h ↦ by
    have := X'.mem_below_iff.1 h
    rw [hc] at this
    exact lt_irrefl _ this

/-- The singular simplex of the old cell, as a chain of the subdivision. -/
def oldCellChain : singularChains X'.Space n :=
  SingularSimplex.toChain (X := X) ((cellMap n a).comp (simplexToCube n))

/-- The simplex of an old cell lies in its subcomplex. -/
theorem oldCellChain_mem : X'.oldCellChain a ∈ chainsWithin (X'.carried a : Set X'.Space) n := by
  refine toChain_mem_chainsOf (X := X) ?_
  rintro _ ⟨t, rfl⟩
  exact RelCWComplex.Subcomplex.closedCell_subset_of_mem (cellWithSkeleton a) (Or.inr rfl)
    ⟨_, (simplexToCube n t).2, rfl⟩

/-- The boundary of the simplex of an old cell lies below. -/
theorem d_oldCellChain_mem :
    (singularChainComplex X'.Space).d n (n - 1) (X'.oldCellChain a) ∈
      chainsWithin (X'.below n : Set X'.Space) (n - 1) := by
  cases n with
  | zero => simp
  | succ n => exact singularBoundary_cell_mem (X := X) a

/-- An old cell is congruent, within its subcomplex, to a combination of new cells. -/
theorem exists_coeff :
    ∃ v : Cell X'.Space n → ℤ, (∀ b, b ∉ (X'.carried a).I n → v b = 0) ∧
      ∃ w ∈ chainsWithin (RelCWComplex.skeletonLT (X'.carried a : Set X'.Space) (n + 1 : ℕ) :
          Set X'.Space) (n + 1),
        X'.oldCellChain a - cellSum v - singularBoundary X'.Space n w ∈
          chainsWithin (RelCWComplex.skeletonLT (X'.carried a : Set X'.Space) (n : ℕ) :
            Set X'.Space) n :=
  exists_cellCongr_subcomplex _
    (mem_chainsWithin_skeletonLT _ (X'.oldCellChain_mem a)
      (chainsWithin_mono (X'.carried_subset a) (X'.oldCellChain_mem a)))
    (mem_chainsWithin_skeletonLT _
      (chainsWithin_mono (X'.below_subset_carried a) (X'.d_oldCellChain_mem a))
      (chainsWithin_mono X'.below_subset (X'.d_oldCellChain_mem a)))

/-- The coefficients of an old cell among the new cells of its dimension. -/
def coeff : Cell X'.Space n → ℤ :=
  (X'.exists_coeff a).choose

/-- The coefficients of an old cell vanish outside its closure. -/
theorem coeff_eq_zero {b : Cell X'.Space n} (hb : b ∉ (X'.carried a).I n) :
    X'.coeff a b = 0 :=
  (X'.exists_coeff a).choose_spec.1 b hb

/-- An old cell is congruent to the combination of its coefficients. -/
theorem cellCongr_coeff : CellCongr (X'.oldCellChain a) (cellSum (X'.coeff a)) := by
  obtain ⟨-, w, hw, h⟩ := (X'.exists_coeff a).choose_spec
  exact ⟨w, chainsWithin_skeletonLT_le _ _ hw, chainsWithin_skeletonLT_le _ _ h⟩

/-- A chain of new cells whose combination has a boundary in the cells below up to congruence can
be corrected to have its boundary there. -/
theorem exists_correction [Fintype (Cell X'.Space (k + 1))] {v : Cell X'.Space (k + 1) → ℤ}
    (hv : ∀ b, b ∉ (X'.carried a).I (k + 1) → v b = 0)
    (hd : ∀ c, X'.carrier ⟨k, c⟩ = ⟨n, a⟩ → (∑ b, v b • cellIncidence b) c = 0) :
    ∃ c' ∈ chainsWithin (RelCWComplex.skeletonLT (X'.carried a : Set X'.Space) (k + 2 : ℕ) :
        Set X'.Space) (k + 1),
      CellCongr c' (cellSum v) ∧
        singularBoundary X'.Space k c' ∈ chainsWithin (X'.below n : Set X'.Space) k ∧
        singularBoundary X'.Space k c' ∈
          chainsWithin (RelCWComplex.skeletonLT (univ : Set X'.Space) (k + 1 : ℕ) : Set X'.Space) k := by
  have hc := cellSum_mem hv
  have hcA := chainsWithin_mono (RelCWComplex.skeletonLT _ _).subset_complex hc
  obtain ⟨w₀, hw₀, hbd⟩ := cellCongr_boundary_cellSum v
  have hY : singularBoundary X'.Space k (cellSum v) ∈
      chainsWithin (RelCWComplex.skeletonLT (univ : Set X'.Space) (k + 1 : ℕ) : Set X'.Space) k := by
    rw [cellSum, finsum_eq_sum_of_fintype, map_sum]
    exact sum_mem fun b _ ↦ by rw [map_zsmul]; exact zsmul_mem (singularBoundary_cell_mem b) _
  obtain ⟨u, hu, w, hw, hr⟩ := exists_cellCongr_subcomplex (X'.carried a)
    (mem_chainsWithin_skeletonLT _ (singularBoundary_mem_chainsWithin hcA) hY) (by
      cases k with
      | zero => simp
      | succ k =>
        show singularBoundary _ k _ ∈ _
        rw [singularBoundary_boundary]
        exact zero_mem _)
  have heq : ∑ b, v b • cellIncidence b = u := CellCongr.eq <| CellCongr.trans
    (CellCongr.symm ⟨w₀, hw₀, hbd⟩)
    ⟨w, chainsWithin_skeletonLT_le _ _ hw, chainsWithin_skeletonLT_le _ _ hr⟩
  have huB : ∀ c, c ∉ (X'.below n).I k → u c = 0 := fun c hc ↦ by
    by_cases hcA : c ∈ (X'.carried a).I k
    · rw [← heq]
      exact hd c (by
        by_contra hne
        exact hc (X'.mem_below_of_mem_carried a hcA hne))
    · exact hu c hcA
  set r := singularBoundary X'.Space k (cellSum v) - cellSum u - singularBoundary X'.Space k w
    with hrdef
  have hr' := chainsWithin_skeletonLT_le _ _ hr
  have hrA := chainsWithin_mono (RelCWComplex.skeletonLT _ _).subset_complex hr
  have huB' := chainsWithin_mono (RelCWComplex.skeletonLT _ _).subset_complex (cellSum_mem huB)
  obtain ⟨β, hβ, hβe⟩ : ∃ β ∈ chainsWithin
      (RelCWComplex.skeletonLT (X'.below n : Set X'.Space) (k : ℕ) : Set X'.Space) k,
      (singularChainComplex X'.Space).d k (k - 1) β =
        (singularChainComplex X'.Space).d k (k - 1) r := by
    cases k with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ j =>
      refine exists_boundary_eq_in_subcomplex _ hr' ?_
      rw [hrdef, map_sub, map_sub, singularBoundary_boundary, singularBoundary_boundary, sub_zero,
        zero_sub]
      exact neg_mem (singularBoundary_mem_chainsWithin huB')
  obtain ⟨s, hs, hse⟩ : ∃ s ∈ chainsWithin
      (RelCWComplex.skeletonLT (X'.carried a : Set X'.Space) (k : ℕ) : Set X'.Space) (k + 1),
      singularBoundary X'.Space k s = r - β := by
    have hβA := mem_chainsWithin_skeletonLT (X'.carried a)
      (chainsWithin_mono (X'.below_subset_carried a)
        (chainsWithin_mono (RelCWComplex.skeletonLT _ _).subset_complex hβ))
      (chainsWithin_skeletonLT_le _ _ hβ)
    cases k with
    | zero =>
      have h0 : r - β = 0 := by
        have := sub_mem hr hβA
        rwa [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty, chainsWithin_empty,
          AddSubgroup.mem_bot] at this
      exact ⟨0, zero_mem _, by rw [map_zero, h0]⟩
    | succ j =>
      exact exists_boundary_eq_of_mem_skeletonLT_within le_rfl (sub_mem hr hβA)
        (by rw [map_sub]; exact sub_eq_zero.2 hβe.symm)
  have hs' : s ∈ chainsWithin
      (RelCWComplex.skeletonLT (X'.carried a : Set X'.Space) (k + 1 : ℕ) : Set X'.Space) (k + 1) :=
    chainsWithin_mono (RelCWComplex.skeletonLT_mono (Nat.cast_le.2 k.le_succ)) hs
  refine ⟨cellSum v - w - s, sub_mem (sub_mem hc (chainsWithin_mono
    (RelCWComplex.skeletonLT_mono (Nat.cast_le.2 (k + 1).le_succ)) hw))
    (chainsWithin_mono (RelCWComplex.skeletonLT_mono (Nat.cast_le.2 (k + 1).le_succ)) hs'),
    ?_, ?_, ?_⟩
  · refine ⟨0, zero_mem _, ?_⟩
    have := neg_mem (add_mem (chainsWithin_skeletonLT_le _ _ hw)
      (chainsWithin_skeletonLT_le _ _ hs'))
    convert this using 1
    rw [map_zero]
    abel
  · have e : singularBoundary X'.Space k (cellSum v - w - s) = cellSum u + β := by
      rw [map_sub, map_sub, hse, hrdef]
      abel
    rw [e]
    exact add_mem huB' (chainsWithin_mono (RelCWComplex.skeletonLT _ _).subset_complex hβ)
  · rw [map_sub, map_sub]
    refine sub_mem (sub_mem hY ?_) ?_
    · exact singularBoundary_mem_chainsWithin (chainsWithin_skeletonLT_le _ _ hw)
    · exact singularBoundary_mem_chainsWithin (chainsWithin_skeletonLT_le _ _ hs')

/-- A chain in the new skeleton of its degree that is, in the cells of the old cell, a boundary up
to a chain below has coefficients that are incidences up to cells below. -/
theorem exists_of_sub_boundary_mem [Fintype (Cell X'.Space (k + 1))] {e : singularChains X'.Space k}
    {W : singularChains X'.Space (k + 1)}
    (he : e ∈ chainsWithin
      (RelCWComplex.skeletonLT (univ : Set X'.Space) (k + 1 : ℕ) : Set X'.Space) k)
    (hd : (singularChainComplex X'.Space).d k (k - 1) e ∈
      chainsWithin (RelCWComplex.skeletonLT (univ : Set X'.Space) (k : ℕ) : Set X'.Space) (k - 1))
    (hW : W ∈ chainsWithin (X'.carried a : Set X'.Space) (k + 1))
    (heA : e ∈ chainsWithin (X'.carried a : Set X'.Space) k)
    (h : e - singularBoundary X'.Space k W ∈ chainsWithin (X'.below n : Set X'.Space) k) :
    ∃ (q : Cell X'.Space k → ℤ) (u : Cell X'.Space (k + 1) → ℤ),
      (∀ b, b ∉ (X'.below n).I k → q b = 0) ∧
      (∀ b, b ∉ (X'.carried a).I (k + 1) → u b = 0) ∧
      CellCongr e (cellSum (q + ∑ b, u b • cellIncidence b)) := by
  have hdβ : (singularChainComplex X'.Space).d k (k - 1) (e - singularBoundary X'.Space k W) =
      (singularChainComplex X'.Space).d k (k - 1) e := by
    cases k with
    | zero => simp
    | succ k =>
      show singularBoundary _ k _ = singularBoundary _ k e
      rw [map_sub, singularBoundary_boundary, sub_zero]
  have hdB := hdβ ▸ chainComplex_d_mem_chainsWithin h
  obtain ⟨γ, hγ, hβ'⟩ := exists_sub_boundary_mem_skeletonLT_of_lt (C := (X'.below n : Set X'.Space))
    k.lt_succ_self h (by
      rw [hdβ]
      exact mem_chainsWithin_skeletonLT _ hdB (chainsWithin_mono
        (RelCWComplex.skeletonLT_mono (Nat.cast_le.2 k.le_succ)) hd))
  set β' := e - singularBoundary X'.Space k W - singularBoundary X'.Space k γ with hβ'def
  have hβ'A := chainsWithin_mono (X'.below_subset_carried a)
    (chainsWithin_mono (RelCWComplex.skeletonLT _ _).subset_complex hβ')
  have hWd : singularBoundary X'.Space k (W + γ) = e - β' := by
    rw [map_add, hβ'def]
    abel
  obtain ⟨ξ, hξ, hW'⟩ := exists_sub_boundary_mem_skeletonLT_of_lt
    (C := (X'.carried a : Set X'.Space)) (k + 1).lt_succ_self
    (add_mem hW (chainsWithin_mono (X'.below_subset_carried a) hγ))
    (show singularBoundary X'.Space k (W + γ) ∈ _ by
      rw [hWd]
      exact chainsWithin_mono (RelCWComplex.skeletonLT_mono (Nat.cast_le.2 (k + 1).le_succ))
        (sub_mem (mem_chainsWithin_skeletonLT _ heA he)
          (mem_chainsWithin_skeletonLT _ hβ'A (chainsWithin_skeletonLT_le _ _ hβ'))))
  set W' := W + γ - singularBoundary X'.Space (k + 1) ξ with hW'def
  have hW'd : singularBoundary X'.Space k W' = e - β' := by
    rw [hW'def, map_sub, singularBoundary_boundary, sub_zero, hWd]
  obtain ⟨u, hu, w₁, hw₁, hr₁⟩ := exists_cellCongr_subcomplex (X'.carried a) hW' (by
    show singularBoundary X'.Space k W' ∈ _
    rw [hW'd]
    exact sub_mem (mem_chainsWithin_skeletonLT _ heA he)
      (mem_chainsWithin_skeletonLT _ hβ'A (chainsWithin_skeletonLT_le _ _ hβ')))
  obtain ⟨q, hq, hqc⟩ : ∃ q : Cell X'.Space k → ℤ, (∀ b, b ∉ (X'.below n).I k → q b = 0) ∧
      CellCongr β' (cellSum q) := by
    obtain ⟨q, hq, w, hw, hr⟩ := exists_cellCongr_subcomplex (X'.below n) hβ' (by
      have hd' : (singularChainComplex X'.Space).d k (k - 1) β' =
          (singularChainComplex X'.Space).d k (k - 1) e := by
        rw [hβ'def, map_sub, hdβ]
        cases k with
        | zero => simp
        | succ k =>
          show _ - singularBoundary _ k (singularBoundary _ (k + 1) γ) = _
          rw [singularBoundary_boundary, sub_zero]
      rw [hd']
      exact mem_chainsWithin_skeletonLT _ hdB hd)
    exact ⟨q, hq, w, chainsWithin_skeletonLT_le _ _ hw, chainsWithin_skeletonLT_le _ _ hr⟩
  refine ⟨q, u, hq, hu, ?_⟩
  rw [cellSum_add]
  have h1 : CellCongr (singularBoundary X'.Space k W')
      (singularBoundary X'.Space k (cellSum u)) := by
    refine ⟨W' - cellSum u - singularBoundary X'.Space (k + 1) w₁,
      chainsWithin_skeletonLT_le _ _ hr₁, ?_⟩
    simp only [hW'def, map_sub, singularBoundary_boundary, sub_zero, sub_self]
    exact zero_mem _
  have h2 := hqc.add (h1.trans (cellCongr_boundary_cellSum u))
  rw [hW'd, add_sub_cancel] at h2
  exact h2

/-- The incidences of cells below contribute nothing to the cells of the old cell. -/
theorem sum_apply_of_below [Fintype (Cell X'.Space (k + 1))] {u : Cell X'.Space (k + 1) → ℤ}
    {c : Cell X'.Space k} (hc : X'.carrier ⟨k, c⟩ = ⟨n, a⟩) {q : Cell X'.Space k → ℤ}
    (hq : ∀ b, b ∉ (X'.below n).I k → q b = 0) :
    (q + ∑ b, u b • cellIncidence b) c = (∑ b, u b • cellIncidence b) c := by
  rw [Pi.add_apply, hq c fun h ↦ ?_, zero_add]
  have := X'.mem_below_iff.1 h
  rw [hc] at this
  exact lt_irrefl _ this

variable [RelCWComplex.Finite (univ : Set X)]

/-- A corrected chain of a degree other than that of the old cell has coefficients on that cell
given by incidences. -/
theorem exists_incidence_of_correction [Fintype (Cell X'.Space (k + 1))] (hkn : k ≠ n)
    {v : Cell X'.Space k → ℤ} {c' : singularChains X'.Space k}
    (hc : c' ∈ chainsWithin (RelCWComplex.skeletonLT (X'.carried a : Set X'.Space) (k + 1 : ℕ) :
      Set X'.Space) k)
    (hcv : CellCongr c' (cellSum v))
    (hB : (singularChainComplex X'.Space).d k (k - 1) c' ∈
      chainsWithin (X'.below n : Set X'.Space) (k - 1))
    (hY : (singularChainComplex X'.Space).d k (k - 1) c' ∈
      chainsWithin (RelCWComplex.skeletonLT (univ : Set X'.Space) (k : ℕ) : Set X'.Space) (k - 1)) :
    ∃ u : Cell X'.Space (k + 1) → ℤ, (∀ b, b ∉ (X'.carried a).I (k + 1) → u b = 0) ∧
      ∀ c, X'.carrier ⟨k, c⟩ = ⟨n, a⟩ → v c = (∑ b, u b • cellIncidence b) c := by
  have hcA : c' ∈ chainsWithin (X'.carried a : Set X'.Space) k :=
    chainsWithin_mono (RelCWComplex.skeletonLT _ _).subset_complex hc
  let c₀ : singularChains X k := c'
  have hcE : c₀ ∈ chainsWithin (cellWithSkeleton a : Set X) k := hcA
  obtain ⟨W, hW, hWd⟩ : ∃ W ∈ chainsWithin (cellWithSkeleton a : Set X) (k + 1),
      c₀ - singularBoundary X k W ∈
        chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X) k := by
    rcases hkn.lt_or_gt with h | h
    · obtain ⟨W, hW, hWd⟩ := exists_sub_boundary_mem_skeletonLT_of_lt (X := X)
        (C := (cellWithSkeleton a : Set X)) h hcE
        (mem_chainsWithin_skeletonLT (X := X) (cellWithSkeleton a)
          (chainsWithin_mono (skeletonLT_subset_cellWithSkeleton a) hB) hB)
      exact ⟨W, hW, chainsWithin_skeletonLT_le (X := X) _ _ hWd⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨t, ht, htd⟩ := exists_boundary_eq_of_mem_preimage_skeletonLT (X := X) (p := id)
        (k := n) (n := j) isCoveringMap_id (by omega) hB (by
          cases j with
          | zero =>
            rw [(singularChainComplex X).shape _ _ (by simp)]
            rfl
          | succ j => exact singularBoundary_boundary _)
      have htE : t ∈ chainsWithin (cellWithSkeleton a : Set X) (j + 1) :=
        chainsWithin_mono (skeletonLT_subset_cellWithSkeleton a) ht
      obtain ⟨W, hW, hWd⟩ := exists_boundary_eq_of_mem_skeletonLT_within (X := X)
        (C := (cellWithSkeleton a : Set X)) (k := n + 1) (n := j) (z := c₀ - t) (by omega)
        (mem_chainsWithin_skeletonLT (X := X) _ (sub_mem hcE htE)
          (chainsWithin_mono (cellWithSkeleton_subset a) (sub_mem hcE htE)))
        (by rw [map_sub, htd]; exact sub_self _)
      refine ⟨W, chainsWithin_mono (RelCWComplex.skeletonLT _ _).subset_complex hW, ?_⟩
      rw [hWd, sub_sub_cancel]
      exact ht
  obtain ⟨q, u, hq, hu, hcong⟩ := X'.exists_of_sub_boundary_mem a
    (chainsWithin_skeletonLT_le _ _ hc) hY hW hcE hWd
  refine ⟨u, hu, fun c hca ↦ ?_⟩
  rw [(hcv.symm.trans hcong).eq]
  exact X'.sum_apply_of_below a hca hq

/-- In degree zero the new points in an old cell of positive dimension are incidences of new
edges there. -/
theorem exists_incidence_zero [Fintype (Cell X'.Space 1)] (hn : n ≠ 0) {v : Cell X'.Space 0 → ℤ}
    (hv : ∀ b, b ∉ (X'.carried a).I 0 → v b = 0) :
    ∃ u : Cell X'.Space 1 → ℤ, (∀ b, b ∉ (X'.carried a).I 1 → u b = 0) ∧
      ∀ c, X'.carrier ⟨0, c⟩ = ⟨n, a⟩ → v c = (∑ b, u b • cellIncidence b) c :=
  X'.exists_incidence_of_correction a hn.symm (cellSum_mem hv) (CellCongr.refl _)
    (by simp) (by simp)

/-- A local cycle of a degree other than that of the old cell is given by incidences. -/
theorem exists_incidence_succ [Fintype (Cell X'.Space (k + 1))]
    [Fintype (Cell X'.Space (k + 1 + 1))] (hkn : k + 1 ≠ n) {v : Cell X'.Space (k + 1) → ℤ}
    (hv : ∀ b, b ∉ (X'.carried a).I (k + 1) → v b = 0)
    (hd : ∀ c, X'.carrier ⟨k, c⟩ = ⟨n, a⟩ → (∑ b, v b • cellIncidence b) c = 0) :
    ∃ u : Cell X'.Space (k + 1 + 1) → ℤ, (∀ b, b ∉ (X'.carried a).I (k + 1 + 1) → u b = 0) ∧
      ∀ c, X'.carrier ⟨k + 1, c⟩ = ⟨n, a⟩ → v c = (∑ b, u b • cellIncidence b) c := by
  obtain ⟨c', hc, hcv, hB, hY⟩ := X'.exists_correction a hv hd
  exact X'.exists_incidence_of_correction a hkn hc hcv hB hY

/-- A corrected chain of the degree of the old cell is a multiple of the old cell on it. -/
theorem exists_coeff_of_correction {v : Cell X'.Space n → ℤ} {c' : singularChains X'.Space n}
    (hc : c' ∈ chainsWithin (RelCWComplex.skeletonLT (X'.carried a : Set X'.Space) (n + 1 : ℕ) :
      Set X'.Space) n)
    (hcv : CellCongr c' (cellSum v))
    (hB : (singularChainComplex X'.Space).d n (n - 1) c' ∈
      chainsWithin (X'.below n : Set X'.Space) (n - 1)) :
    ∃ m : ℤ, ∀ c, X'.carrier ⟨n, c⟩ = ⟨n, a⟩ → v c = m * X'.coeff a c := by
  classical
  have := finite_cell (X := X'.Space) (n + 1)
  have := Fintype.ofFinite (Cell X'.Space (n + 1))
  have hcA : c' ∈ chainsWithin (X'.carried a : Set X'.Space) n :=
    chainsWithin_mono (RelCWComplex.skeletonLT _ _).subset_complex hc
  have hcE : c' ∈ chainsWithin (X := X) (cellWithSkeleton a : Set X) n := hcA
  obtain ⟨m, hm, w, hw, h⟩ := exists_cellCongr_subcomplex (X := X) (cellWithSkeleton a)
    (mem_chainsWithin_skeletonLT (X := X) _ hcE (chainsWithin_mono (cellWithSkeleton_subset a) hcE))
    (mem_chainsWithin_skeletonLT (X := X) (cellWithSkeleton a)
      (chainsWithin_mono (skeletonLT_subset_cellWithSkeleton a) hB) hB)
  rw [cellSum_eq_single a fun b hb ↦ hm b fun hbE ↦ hbE.elim (lt_irrefl n)
    fun e ↦ hb (eq_of_heq (Sigma.mk.inj_iff.1 e).2)] at h
  have hold := X'.oldCellChain_mem a
  obtain ⟨q, u, hq, hu, hcong⟩ := X'.exists_of_sub_boundary_mem a
    (e := c' - m a • X'.oldCellChain a) (W := w)
    (chainsWithin_mono (X'.carried_subset a) (sub_mem hcA (zsmul_mem hold _)))
    (by
      rw [map_sub, map_zsmul]
      exact sub_mem (chainsWithin_mono X'.below_subset hB)
        (zsmul_mem (chainsWithin_mono X'.below_subset (X'.d_oldCellChain_mem a)) _))
    (chainsWithin_mono (X := X)
      (A := (RelCWComplex.skeletonLT (cellWithSkeleton a : Set X) (n + 1 : ℕ) : Set X))
      (RelCWComplex.skeletonLT (cellWithSkeleton a : Set X) (n + 1 : ℕ)).subset_complex hw)
    (sub_mem hcA (zsmul_mem hold _))
    (chainsWithin_skeletonLT_le (X := X) _ _ h)
  have hu0 : u = 0 := funext fun b ↦ hu b fun hb ↦ by
    have hb' := X'.dim_le_carrier ⟨n + 1, b⟩
    rcases (X'.mem_carried_iff a).1 hb with hlt | heq
    · exact absurd (hb'.trans_lt hlt) (Nat.not_lt.2 n.le_succ)
    · rw [heq] at hb'
      exact Nat.not_succ_le_self n hb'
  refine ⟨m a, fun c hca ↦ ?_⟩
  have := hcong.add ((X'.cellCongr_coeff a).zsmul (m a))
  rw [sub_add_cancel, ← cellSum_smul, ← cellSum_add] at this
  rw [(hcv.symm.trans this).eq, Pi.add_apply, X'.sum_apply_of_below a hca hq, hu0]
  simp

/-- In degree zero the new point in an old point is a multiple of it. -/
theorem exists_coeff_zero {a : Cell X 0} {v : Cell X'.Space 0 → ℤ}
    (hv : ∀ b, b ∉ (X'.carried a).I 0 → v b = 0) :
    ∃ m : ℤ, ∀ c, X'.carrier ⟨0, c⟩ = ⟨0, a⟩ → v c = m * X'.coeff a c :=
  X'.exists_coeff_of_correction a (cellSum_mem hv) (CellCongr.refl _) (by simp)

/-- A local cycle of the degree of the old cell is a multiple of the old cell on it. -/
theorem exists_coeff_succ {a : Cell X (k + 1)} [Fintype (Cell X'.Space (k + 1))]
    {v : Cell X'.Space (k + 1) → ℤ} (hv : ∀ b, b ∉ (X'.carried a).I (k + 1) → v b = 0)
    (hd : ∀ c, X'.carrier ⟨k, c⟩ = ⟨k + 1, a⟩ → (∑ b, v b • cellIncidence b) c = 0) :
    ∃ m : ℤ, ∀ c, X'.carrier ⟨k + 1, c⟩ = ⟨k + 1, a⟩ → v c = m * X'.coeff a c := by
  obtain ⟨c', hc, hcv, hB, -⟩ := X'.exists_correction a hv hd
  exact X'.exists_coeff_of_correction a hc hcv hB

/-- The coefficients of an old cell on itself do not all vanish, even up to a multiple. -/
theorem eq_zero_of_mul_coeff {m : ℤ}
    (h : ∀ c, X'.carrier ⟨n, c⟩ = ⟨n, a⟩ → m * X'.coeff a c = 0) : m = 0 := by
  classical
  have hq : ∀ c, c ∉ (X'.below n).I n → (m • X'.coeff a) c = 0 := fun c hc ↦ by
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hcA : c ∈ (X'.carried a).I n
    · exact h c (by
        by_contra hne
        exact hc (X'.mem_below_of_mem_carried a hcA hne))
    · rw [X'.coeff_eq_zero a hcA, mul_zero]
  obtain ⟨-, w, hw, hr⟩ := (X'.exists_coeff a).choose_spec
  have hq' := chainsWithin_mono (RelCWComplex.skeletonLT _ _).subset_complex (cellSum_mem hq)
  set r := m • (X'.oldCellChain a) - cellSum (m • X'.coeff a) - singularBoundary X'.Space n (m • w)
    with hrdef
  have hrA : r ∈ chainsWithin
      (RelCWComplex.skeletonLT (X'.carried a : Set X'.Space) (n : ℕ) : Set X'.Space) n := by
    rw [hrdef, cellSum_smul, map_zsmul, ← zsmul_sub, ← zsmul_sub]
    exact zsmul_mem hr m
  obtain ⟨β, hβ, hβe⟩ : ∃ β ∈ chainsWithin
      (RelCWComplex.skeletonLT (X'.below n : Set X'.Space) (n : ℕ) : Set X'.Space) n,
      (singularChainComplex X'.Space).d n (n - 1) β =
        (singularChainComplex X'.Space).d n (n - 1) r := by
    cases n with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ j =>
      refine exists_boundary_eq_in_subcomplex _ (chainsWithin_skeletonLT_le _ _ hrA) ?_
      rw [hrdef, map_sub, map_sub, map_zsmul, singularBoundary_boundary, sub_zero]
      exact sub_mem (zsmul_mem (X'.d_oldCellChain_mem a) m) (singularBoundary_mem_chainsWithin hq')
  have hβA := mem_chainsWithin_skeletonLT (X'.carried a)
    (chainsWithin_mono (X'.below_subset_carried a)
      (chainsWithin_mono (RelCWComplex.skeletonLT _ _).subset_complex hβ))
    (chainsWithin_skeletonLT_le _ _ hβ)
  obtain ⟨t, ht, htd⟩ : ∃ t ∈ chainsWithin
      (RelCWComplex.skeletonLT (X'.carried a : Set X'.Space) (n : ℕ) : Set X'.Space) (n + 1),
      singularBoundary X'.Space n t = r - β := by
    cases n with
    | zero =>
      have h0 : r - β = 0 := by
        have := sub_mem hrA hβA
        rwa [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty, chainsWithin_empty,
          AddSubgroup.mem_bot] at this
      exact ⟨0, zero_mem _, by rw [map_zero, h0]⟩
    | succ j =>
      exact exists_boundary_eq_of_mem_skeletonLT_within le_rfl (sub_mem hrA hβA)
        (by rw [map_sub]; exact sub_eq_zero.2 hβe.symm)
  have := finite_cell (X := X) n
  have := Fintype.ofFinite (Cell X n)
  have hwtA : m • w + t ∈ chainsWithin (X'.carried a : Set X'.Space) (n + 1) :=
    add_mem (zsmul_mem (chainsWithin_mono (RelCWComplex.skeletonLT _ _).subset_complex hw) m)
      (chainsWithin_mono (RelCWComplex.skeletonLT _ _).subset_complex ht)
  have hwt : m • w + t ∈ chainsWithin (X := X)
      (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) (n + 1) :=
    chainsWithin_mono (X := X) (cellWithSkeleton_subset a) hwtA
  have key := eq_zero_of_sum_cells_mem (X := X) (Pi.single a m) hwt (by
    have e : (∑ b, (Pi.single a m : Cell X n → ℤ) b •
        SingularSimplex.toChain ((cellMap n b).comp (simplexToCube n))) = m • X'.oldCellChain a := by
      rw [Finset.sum_eq_single a (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, zero_zsmul])
        (fun ha ↦ absurd (Finset.mem_univ a) ha), Pi.single_eq_same]
      rfl
    rw [e]
    have e' : m • X'.oldCellChain a - singularBoundary X'.Space n (m • w + t) =
        cellSum (m • X'.coeff a) + β := by
      rw [map_add, htd, hrdef]
      abel
    have hfin : m • X'.oldCellChain a - singularBoundary X'.Space n (m • w + t) ∈
        chainsWithin (X'.below n : Set X'.Space) n :=
      e' ▸ add_mem hq' (chainsWithin_mono (RelCWComplex.skeletonLT _ _).subset_complex hβ)
    exact hfin)
  simpa using congrFun key a

end Canon.CellularSubdivision
