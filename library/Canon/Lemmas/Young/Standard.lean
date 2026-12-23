/-
Standard Young tableaux as sequences of cells, their shapes and contents.
-/
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Order.Cover

/-!
# Standard Young tableaux

A standard Young tableau with `m` cells is recorded by the sequence of its cells in the order of
their entries: the cell `box j` holds the entry `j + 1`. Such a sequence is standard when its
cells are distinct and every cell has its upper and its left neighbour earlier in the sequence,
so that the first `j` cells form a Young diagram for every `j`.

* `YoungDiagram.IsStdSeq b`: the sequence `b` of cells is standard.
* `YoungDiagram.Std m`: the type of standard tableaux with `m` cells, a finite type.
* `YoungDiagram.Std.shape`: the Young diagram of all cells of a tableau.
* `YoungDiagram.Std.content`: the content `column - row` of the cell with a given entry.
* `YoungDiagram.Std.trunc`: the tableau without its last cell.

Cells are pairs `(row, column)`, numbered from `0`, as in `YoungDiagram`.
-/

namespace YoungDiagram

/-- A sequence of cells is standard when the cells are distinct, and every cell that is not in
the first row has the cell above it earlier in the sequence, and every cell that is not in the
first column has the cell to its left earlier in the sequence. -/
def IsStdSeq {m : ℕ} (b : Fin m → ℕ × ℕ) : Prop :=
  Function.Injective b ∧
    (∀ j, 0 < (b j).1 → ∃ i, i < j ∧ b i = ((b j).1 - 1, (b j).2)) ∧
    (∀ j, 0 < (b j).2 → ∃ i, i < j ∧ b i = ((b j).1, (b j).2 - 1))

/-- In a standard sequence, the row index of the `j`-th cell is at most `j`. -/
theorem IsStdSeq.fst_le {m : ℕ} {b : Fin m → ℕ × ℕ} (h : IsStdSeq b) (j : Fin m) :
    (b j).1 ≤ j.val := by
  have key : ∀ (k : ℕ) (j : Fin m), j.val = k → (b j).1 ≤ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hk
      by_cases h0 : 0 < (b j).1
      · obtain ⟨i, hij, hi⟩ := h.2.1 j h0
        have h3 : i.val < k := hk ▸ hij
        have h1 := ih i.val h3 i rfl
        have h2 : (b i).1 = (b j).1 - 1 := by rw [hi]
        omega
      · omega
  exact key _ j rfl

/-- In a standard sequence, the column index of the `j`-th cell is at most `j`. -/
theorem IsStdSeq.snd_le {m : ℕ} {b : Fin m → ℕ × ℕ} (h : IsStdSeq b) (j : Fin m) :
    (b j).2 ≤ j.val := by
  have key : ∀ (k : ℕ) (j : Fin m), j.val = k → (b j).2 ≤ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hk
      by_cases h0 : 0 < (b j).2
      · obtain ⟨i, hij, hi⟩ := h.2.2 j h0
        have h3 : i.val < k := hk ▸ hij
        have h1 := ih i.val h3 i rfl
        have h2 : (b i).2 = (b j).2 - 1 := by rw [hi]
        omega
      · omega
  exact key _ j rfl

/-- A standard Young tableau with `m` cells: the sequence of its cells in the order of their
entries. -/
structure Std (m : ℕ) where
  /-- The cell `(row, column)` that holds the entry `j + 1`. -/
  box : Fin m → ℕ × ℕ
  /-- The sequence of cells is standard. -/
  isStdSeq : IsStdSeq box

namespace Std

variable {m : ℕ}

@[ext]
theorem ext {T T' : Std m} (h : ∀ j, T.box j = T'.box j) : T = T' := by
  cases T; cases T'; congr; funext j; exact h j

/-- The cells of a standard tableau with `m` cells, as a function into `Fin m × Fin m`. -/
def boxFin (T : Std m) (j : Fin m) : Fin m × Fin m :=
  (⟨(T.box j).1, lt_of_le_of_lt (T.isStdSeq.fst_le j) j.isLt⟩,
    ⟨(T.box j).2, lt_of_le_of_lt (T.isStdSeq.snd_le j) j.isLt⟩)

theorem boxFin_injective : Function.Injective (boxFin : Std m → Fin m → Fin m × Fin m) := by
  intro T T' h
  refine Std.ext fun j => ?_
  have hj := congrFun h j
  simp only [boxFin, Prod.mk.injEq, Fin.mk.injEq] at hj
  exact Prod.ext hj.1 hj.2

noncomputable instance : Fintype (Std m) := Fintype.ofInjective boxFin boxFin_injective

noncomputable instance : DecidableEq (Std m) := Classical.decEq _

/-- The content `column - row` of the cell that holds the entry `j + 1`. -/
def content (T : Std m) (j : Fin m) : ℤ := ((T.box j).2 : ℤ) - ((T.box j).1 : ℤ)

/-- The set of cells of a standard tableau is a lower set. -/
theorem isLowerSet_image (T : Std m) :
    IsLowerSet ((Finset.univ.image T.box : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  have key : ∀ (N : ℕ) (x y : ℕ × ℕ), y.1 + y.2 = N → x ≤ y →
      y ∈ Finset.univ.image T.box → x ∈ Finset.univ.image T.box := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro x y hN hxy hy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    have hx1 : x.1 ≤ (T.box j).1 := hxy.1
    have hx2 : x.2 ≤ (T.box j).2 := hxy.2
    by_cases h1 : x.1 < (T.box j).1
    · obtain ⟨i, -, hi⟩ := T.isStdSeq.2.1 j (by omega)
      refine ih ((T.box j).1 - 1 + (T.box j).2) (by omega) x (T.box i) (by rw [hi]) ?_
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      rw [hi]
      exact ⟨by simp only; omega, hx2⟩
    · have h2 : x.2 < (T.box j).2 := by
        by_contra h2
        exact hlt.ne (Prod.ext (by omega) (by omega))
      obtain ⟨i, -, hi⟩ := T.isStdSeq.2.2 j (by omega)
      refine ih ((T.box j).1 + ((T.box j).2 - 1)) (by omega) x (T.box i) (by rw [hi]) ?_
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      rw [hi]
      exact ⟨hx1, by simp only; omega⟩
  intro y x hxy hy
  exact key _ x y rfl hxy hy

/-- The shape of a standard tableau: the Young diagram of all its cells. -/
def shape (T : Std m) : YoungDiagram where
  cells := Finset.univ.image T.box
  isLowerSet := T.isLowerSet_image

theorem mem_shape {T : Std m} {x : ℕ × ℕ} : x ∈ T.shape ↔ ∃ j, T.box j = x := by
  change x ∈ Finset.univ.image T.box ↔ _
  simp

/-- The number of cells of the shape of a standard tableau with `m` cells is `m`. -/
theorem card_shape (T : Std m) : T.shape.cells.card = m := by
  change (Finset.univ.image T.box).card = m
  rw [Finset.card_image_of_injective _ T.isStdSeq.1, Finset.card_univ, Fintype.card_fin]

/-- The standard tableau obtained by deleting the cell with the largest entry. -/
def trunc (T : Std (m + 1)) : Std m where
  box := fun j => T.box j.castSucc
  isStdSeq := by
    refine ⟨fun i j h => Fin.castSucc_injective _ (T.isStdSeq.1 h), fun j h => ?_, fun j h => ?_⟩
    · obtain ⟨i, hij, hi⟩ := T.isStdSeq.2.1 j.castSucc h
      have hi' : i.val < m := lt_of_lt_of_le hij (Nat.le_of_lt_succ j.castSucc.isLt |>.trans
        (by simp))
      exact ⟨⟨i.val, by have := j.isLt; have : i.val < j.val := hij; omega⟩, hij, hi⟩
    · obtain ⟨i, hij, hi⟩ := T.isStdSeq.2.2 j.castSucc h
      exact ⟨⟨i.val, by have := j.isLt; have : i.val < j.val := hij; omega⟩, hij, hi⟩

@[simp]
theorem trunc_box (T : Std (m + 1)) (j : Fin m) : T.trunc.box j = T.box j.castSucc := rfl

@[simp]
theorem trunc_content (T : Std (m + 1)) (j : Fin m) : T.trunc.content j = T.content j.castSucc :=
  rfl

end Std

end YoungDiagram
