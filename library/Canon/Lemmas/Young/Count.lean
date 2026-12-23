/-
Counting standard Young tableaux: the branching bijection and the identity `∑ (f^λ)² = m!`.
-/
import Canon.Lemmas.Young.Standard
import Canon.Lemmas.Young.SumSquares
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The number of pairs of standard tableaux of the same shape

A standard tableau with `m + 1` cells is a standard tableau with `m` cells together with a
Young diagram that covers its shape: the shape of the larger tableau, whose last cell is the
cell added.  So the number of standard tableaux of a given
shape satisfies the recursion of `YoungDiagram.numStandard`, and the pairs of standard tableaux
with `m` cells and equal shapes are `m!` in number.

* `YoungDiagram.newCell`: the cell by which a diagram exceeds a diagram that it covers.
* `YoungDiagram.Std.snoc`: the tableau with one more cell, placed at the end.
* `YoungDiagram.Std.shape_trunc_covBy`: the shape of a tableau covers the shape of its
  truncation.
* `YoungDiagram.Std.card_shape_eq`: the standard tableaux of shape `ν` are `numStandard ν` in
  number.
-/

open Finset

namespace YoungDiagram

/-- A diagram `ν` that covers `μ` is `μ` with one cell added. -/
theorem exists_cell_of_covBy {μ ν : YoungDiagram} (h : μ ⋖ ν) :
    ∃ c : ℕ × ℕ, c ∉ μ ∧ ν.cells = insert c μ.cells :=
  let ⟨c, hc, hins, _, _⟩ := exists_cell_of_le_of_card (covBy_iff.mp h).1 (covBy_iff.mp h).2
  ⟨c, hc, hins⟩

/-- The cell by which a diagram `ν` exceeds a diagram `μ` that it covers. -/
noncomputable def newCell {μ ν : YoungDiagram} (h : μ ⋖ ν) : ℕ × ℕ :=
  (exists_cell_of_covBy h).choose

/-- The new cell of a cover does not lie in the smaller diagram. -/
theorem newCell_notMem {μ ν : YoungDiagram} (h : μ ⋖ ν) : newCell h ∉ μ :=
  (exists_cell_of_covBy h).choose_spec.1

/-- The cells of a cover are the cells of the smaller diagram and the new cell. -/
theorem cells_eq_insert_newCell {μ ν : YoungDiagram} (h : μ ⋖ ν) :
    ν.cells = insert (newCell h) μ.cells :=
  (exists_cell_of_covBy h).choose_spec.2

/-- The new cell of a cover lies in the larger diagram. -/
theorem newCell_mem {μ ν : YoungDiagram} (h : μ ⋖ ν) : newCell h ∈ ν := by
  rw [← mem_cells, cells_eq_insert_newCell h]
  exact Finset.mem_insert_self _ _

/-- A cell of the larger diagram of a cover that is not in the smaller one is the new cell. -/
theorem eq_newCell {μ ν : YoungDiagram} (h : μ ⋖ ν) {c : ℕ × ℕ} (hc : c ∈ ν) (hcμ : c ∉ μ) :
    c = newCell h := by
  rw [← mem_cells, cells_eq_insert_newCell h, Finset.mem_insert] at hc
  exact hc.resolve_right fun hm => hcμ ((mem_cells _).mp hm)

namespace Std

variable {m : ℕ}

/-- The tableau without cells has the empty shape. -/
theorem shape_eq_bot (T : Std 0) : T.shape = ⊥ :=
  eq_bot_of_card_eq_zero T.card_shape

/-- There is exactly one standard tableau without cells. -/
instance : Unique (Std 0) where
  default := ⟨Fin.elim0, ⟨fun i => i.elim0, fun j => j.elim0, fun j => j.elim0⟩⟩
  uniq _ := Std.ext fun j => j.elim0

/-- The shape of a standard tableau with `m + 1` cells is the shape of its truncation together
with its last cell. -/
theorem cells_shape_eq_insert (T : Std (m + 1)) :
    T.shape.cells = insert (T.box (Fin.last m)) T.trunc.shape.cells := by
  ext x
  rw [Finset.mem_insert, mem_cells, mem_cells, mem_shape, mem_shape]
  constructor
  · rintro ⟨j, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- The last cell of a standard tableau is not a cell of its truncation. -/
theorem box_last_notMem_shape_trunc (T : Std (m + 1)) :
    T.box (Fin.last m) ∉ T.trunc.shape := by
  rw [mem_shape]
  rintro ⟨i, hi⟩
  exact (Fin.castSucc_lt_last i).ne (T.isStdSeq.1 hi)

/-- The shape of a standard tableau covers the shape of the tableau without its last cell. -/
theorem shape_trunc_covBy (T : Std (m + 1)) : T.trunc.shape ⋖ T.shape := by
  rw [covBy_iff]
  refine ⟨cells_subset_iff.mp ?_, ?_⟩
  · rw [cells_shape_eq_insert]
    exact Finset.subset_insert _ _
  · change T.shape.cells.card = T.trunc.shape.cells.card + 1
    rw [card_shape, card_shape]

/-- The last cell of a standard tableau is the new cell of its shape over the shape of its
truncation. -/
theorem box_last_eq_newCell (T : Std (m + 1)) :
    T.box (Fin.last m) = newCell T.shape_trunc_covBy :=
  eq_newCell _ (mem_shape.mpr ⟨_, rfl⟩) T.box_last_notMem_shape_trunc

/-- The standard tableau obtained from `T` by placing the next entry in the new cell of a
diagram `ν` that covers the shape of `T`. -/
noncomputable def snoc (T : Std m) {ν : YoungDiagram} (h : T.shape ⋖ ν) : Std (m + 1) where
  box := Fin.snoc T.box (newCell h)
  isStdSeq := by
    have hnew : ∀ i : Fin m, T.box i ≠ newCell h := fun i hi =>
      newCell_notMem h (mem_shape.mpr ⟨i, hi⟩)
    have hlow : ∀ x : ℕ × ℕ, x ≤ newCell h → x ≠ newCell h → ∃ i : Fin m, T.box i = x := by
      intro x hx hne
      have hxν : x ∈ ν := (mem_cells _).mp (ν.isLowerSet hx ((mem_cells _).mpr (newCell_mem h)))
      rw [← mem_cells, cells_eq_insert_newCell h, Finset.mem_insert] at hxν
      exact mem_shape.mp ((mem_cells _).mp (hxν.resolve_left hne))
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
        rw [T.isStdSeq.1 hij]
      · rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
        exact absurd hij (hnew i')
      · rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
        exact absurd hij.symm (hnew j')
      · rfl
    · intro j hj
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · rw [Fin.snoc_castSucc] at hj ⊢
        obtain ⟨i, hij, hi⟩ := T.isStdSeq.2.1 j' hj
        exact ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hij, by rw [Fin.snoc_castSucc, hi]⟩
      · rw [Fin.snoc_last] at hj ⊢
        obtain ⟨i, hi⟩ := hlow ((newCell h).1 - 1, (newCell h).2)
          ⟨Nat.sub_le _ _, le_rfl⟩ fun heq => by
            have := congrArg Prod.fst heq
            simp only at this
            omega
        exact ⟨i.castSucc, Fin.castSucc_lt_last i, by rw [Fin.snoc_castSucc, hi]⟩
    · intro j hj
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · rw [Fin.snoc_castSucc] at hj ⊢
        obtain ⟨i, hij, hi⟩ := T.isStdSeq.2.2 j' hj
        exact ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hij, by rw [Fin.snoc_castSucc, hi]⟩
      · rw [Fin.snoc_last] at hj ⊢
        obtain ⟨i, hi⟩ := hlow ((newCell h).1, (newCell h).2 - 1)
          ⟨le_rfl, Nat.sub_le _ _⟩ fun heq => by
            have := congrArg Prod.snd heq
            simp only at this
            omega
        exact ⟨i.castSucc, Fin.castSucc_lt_last i, by rw [Fin.snoc_castSucc, hi]⟩

/-- The earlier cells of `snoc` are the cells of the given tableau. -/
@[simp]
theorem snoc_box_castSucc (T : Std m) {ν : YoungDiagram} (h : T.shape ⋖ ν) (j : Fin m) :
    (T.snoc h).box j.castSucc = T.box j := by
  change Fin.snoc (α := fun _ => ℕ × ℕ) T.box (newCell h) j.castSucc = T.box j
  rw [Fin.snoc_castSucc]

/-- The last cell of `snoc` is the new cell. -/
@[simp]
theorem snoc_box_last (T : Std m) {ν : YoungDiagram} (h : T.shape ⋖ ν) :
    (T.snoc h).box (Fin.last m) = newCell h := by
  change Fin.snoc (α := fun _ => ℕ × ℕ) T.box (newCell h) (Fin.last m) = newCell h
  rw [Fin.snoc_last]

/-- Truncation undoes `snoc`. -/
@[simp]
theorem trunc_snoc (T : Std m) {ν : YoungDiagram} (h : T.shape ⋖ ν) : (T.snoc h).trunc = T :=
  Std.ext fun j => by rw [trunc_box, snoc_box_castSucc]

/-- The shape of `snoc` is the covering diagram. -/
@[simp]
theorem shape_snoc (T : Std m) {ν : YoungDiagram} (h : T.shape ⋖ ν) : (T.snoc h).shape = ν := by
  refine YoungDiagram.ext ?_
  rw [cells_shape_eq_insert, trunc_snoc, snoc_box_last, cells_eq_insert_newCell h]

/-- A standard tableau is its truncation with the last cell put back. -/
theorem snoc_trunc (T : Std (m + 1)) : T.trunc.snoc T.shape_trunc_covBy = T := by
  refine Std.ext fun j => ?_
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · rw [snoc_box_castSucc, trunc_box]
  · rw [snoc_box_last, box_last_eq_newCell]

/-- The standard tableaux with `m` cells and shape `ν` are as many as the chains of length `m`
from the empty diagram to `ν` in Young's lattice. -/
theorem card_shape_eq_numChains (m : ℕ) (ν : YoungDiagram) :
    Nat.card {T : Std m // T.shape = ν} = numChains m ν := by
  classical
  induction m generalizing ν with
  | zero =>
    rw [numChains]
    split_ifs with hν
    · subst hν
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun T T' => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨default, shape_eq_bot _⟩⟩⟩
    · rw [Nat.card_eq_zero]
      exact Or.inl ⟨fun T => hν (T.2 ▸ shape_eq_bot T.1)⟩
  | succ m ih =>
    have hsum : ∑ κ ∈ ν.lowerCovers, numChains m κ =
        Nat.card (Σ κ : ν.lowerCovers, {T : Std m // T.shape = κ.1}) := by
      rw [Nat.card_sigma, ← Finset.sum_coe_sort ν.lowerCovers]
      exact Finset.sum_congr rfl fun κ _ => (ih κ.1).symm
    rw [numChains, hsum]
    refine Nat.card_congr
      { toFun := fun T => ⟨⟨T.1.trunc.shape, ?_⟩, ⟨T.1.trunc, rfl⟩⟩
        invFun := fun p => ⟨p.2.1.snoc (ν := ν) ?_, shape_snoc _ _⟩
        left_inv := ?_
        right_inv := ?_ }
    · have h := T.1.shape_trunc_covBy
      rw [T.2] at h
      exact mem_lowerCovers_iff_covBy.mpr h
    · have h := mem_lowerCovers_iff_covBy.mp p.1.2
      rw [← p.2.2] at h
      exact h
    · rintro ⟨T, rfl⟩
      exact Subtype.ext (snoc_trunc T)
    · rintro ⟨⟨μ, hμ⟩, ⟨T, hT⟩⟩
      change T.shape = μ at hT
      subst hT
      have key : ∀ (T' : Std m) (_ : T' = T) (h1 : T'.shape ∈ ν.lowerCovers),
          (⟨⟨T'.shape, h1⟩, ⟨T', rfl⟩⟩ : Σ κ : ν.lowerCovers, {T : Std m // T.shape = κ.1}) =
            ⟨⟨T.shape, hμ⟩, ⟨T, rfl⟩⟩ := by
        rintro T' rfl h1
        rfl
      exact key _ (trunc_snoc T _) _

/-- The standard tableaux of shape `ν` are `numStandard ν` in number. -/
theorem card_shape_eq (ν : YoungDiagram) :
    Nat.card {T : Std ν.card // T.shape = ν} = numStandard ν :=
  card_shape_eq_numChains _ _

/-- The standard tableaux with `m` cells and shape `ν`, for a diagram `ν` with `m` boxes, are
`numStandard ν` in number. -/
theorem card_shape_eq_of_card {ν : YoungDiagram} (h : ν.card = m) :
    Nat.card {T : Std m // T.shape = ν} = numStandard ν := by
  subst h
  exact card_shape_eq ν

/-- The pairs of standard tableaux with `m` cells that have the same shape are `m!` in number:
the sum over the Young diagrams with `m` boxes of the squares of the numbers of standard
tableaux. -/
theorem natCard_pairs (m : ℕ) :
    Nat.card {p : Std m × Std m // p.1.shape = p.2.shape} = m.factorial := by
  classical
  rw [← sum_numStandard_sq m, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := fun p : Std m × Std m => p.1.shape)
      (t := ofCard m) fun p _ => mem_ofCard.mpr p.1.card_shape]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [sq, ← card_shape_eq_of_card (mem_ofCard.mp hν), ← Nat.card_prod, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun p => (⟨p.1.1, ?_⟩, ⟨p.1.2, ?_⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), ?_⟩
      left_inv := fun p => rfl
      right_inv := fun p => rfl }
  · have := p.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.2
  · have := p.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.1.symm.trans this.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p.1.2.trans p.2.2.symm, p.1.2⟩

end Std

end YoungDiagram
