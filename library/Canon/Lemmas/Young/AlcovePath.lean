/-
Alcove paths: standard tableaux all of whose initial segments have alcove shapes.
-/
import Canon.Lemmas.Young.Alcove
import Canon.Lemmas.Young.Count
import Canon.Lemmas.Young.StandardSwap

/-!
# Alcove paths

A standard tableau is an *alcove path* for `n` rows and the level `K` when the shapes of all its
initial segments are alcove diagrams: at most `n` rows, the first row exceeding the `n`-th row
by at most `K`. These are the paths of the fusion graph of the Verlinde category of `SL_n` at
the level `K`.

* `YoungDiagram.Std.IsAlcovePath n K T`: the tableau `T` is an alcove path.
* `YoungDiagram.IsAlcove.inf`: the intersection of two alcove diagrams is an alcove diagram.
* `YoungDiagram.Std.exists_swap_eq_of_trunc_trunc_eq`: two standard tableaux of one shape that
  agree up to their last two cells and differ there are exchanged by the exchange of their
  last two entries.
-/

namespace YoungDiagram

variable {n K : ℕ} {μ ν : YoungDiagram}

/-- The rows of the intersection of two Young diagrams. -/
theorem rowLen_inf (μ ν : YoungDiagram) (i : ℕ) :
    (μ ⊓ ν).rowLen i = min (μ.rowLen i) (ν.rowLen i) := by
  have h : ∀ j, j < (μ ⊓ ν).rowLen i ↔ j < μ.rowLen i ∧ j < ν.rowLen i := fun j => by
    rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen, mem_inf]
  have h1 := h ((μ ⊓ ν).rowLen i)
  have h2 := h (min (μ.rowLen i) (ν.rowLen i))
  rcases Nat.lt_or_ge ((μ ⊓ ν).rowLen i) (min (μ.rowLen i) (ν.rowLen i)) with h3 | h3
  · exact absurd (h1.2 ⟨lt_of_lt_of_le h3 (min_le_left _ _), lt_of_lt_of_le h3 (min_le_right _ _)⟩)
      (lt_irrefl _)
  · rcases h3.lt_or_eq with h4 | h4
    · have h5 := h2.1 h4
      exact absurd (lt_min h5.1 h5.2) (lt_irrefl _)
    · exact h4.symm

/-- The intersection of two alcove diagrams is an alcove diagram. -/
theorem IsAlcove.inf (hμ : IsAlcove n K μ) (hν : IsAlcove n K ν) : IsAlcove n K (μ ⊓ ν) := by
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have h1 : (μ.colLen 0, 0) ∈ μ ⊓ ν := by
      rw [mem_iff_lt_colLen]
      have := hμ.1
      omega
    have h2 := (mem_inf.1 h1).1
    rw [mem_iff_lt_colLen] at h2
    exact lt_irrefl _ h2
  · have h1 := hμ.2
    have h2 := hν.2
    rw [rowLen_inf, rowLen_inf]
    omega

namespace Std

variable {m : ℕ}

/-- A standard tableau is an alcove path for `n` rows and the level `K` when the shapes of all
its initial segments are alcove diagrams. -/
def IsAlcovePath (n K : ℕ) : ∀ {m : ℕ}, Std m → Prop
  | 0, _ => True
  | _ + 1, T => IsAlcove n K T.shape ∧ IsAlcovePath n K T.trunc

theorem isAlcovePath_zero (T : Std 0) : T.IsAlcovePath n K :=
  trivial

theorem isAlcovePath_succ (T : Std (m + 1)) :
    T.IsAlcovePath n K ↔ IsAlcove n K T.shape ∧ T.trunc.IsAlcovePath n K :=
  Iff.rfl

/-- The shape of an alcove path is an alcove diagram. -/
theorem IsAlcovePath.isAlcove : ∀ {m : ℕ} {T : Std m}, T.IsAlcovePath n K → IsAlcove n K T.shape
  | 0, T, _ => by
    rw [T.shape_eq_bot]
    exact isAlcove_bot n K
  | _ + 1, _, h => h.1

/-- An alcove path without its last cell is an alcove path. -/
theorem IsAlcovePath.trunc {T : Std (m + 1)} (h : T.IsAlcovePath n K) :
    T.trunc.IsAlcovePath n K :=
  h.2

/-- A standard tableau with one more cell is an alcove path exactly when the tableau is one and
the new shape is an alcove diagram. -/
theorem isAlcovePath_snoc (T : Std m) {ν : YoungDiagram} (h : T.shape ⋖ ν) :
    (T.snoc h).IsAlcovePath n K ↔ IsAlcove n K ν ∧ T.IsAlcovePath n K := by
  rw [isAlcovePath_succ, shape_snoc, trunc_snoc]

/-- The last cell of a standard tableau can be added to the shape of the tableau without it. -/
theorem isAddable_box_last (T : Std (m + 1)) : T.trunc.shape.IsAddable (T.box (Fin.last m)) :=
  isAddable_of_cells_eq_insert T.box_last_notMem_shape_trunc T.cells_shape_eq_insert

/-- The tableau without its last two cells is not changed by the exchange of the last two
entries. -/
theorem trunc_trunc_swap (T : Std (m + 2))
    (hd : 2 ≤ |T.content ⟨m + 1, by omega⟩ - T.content ⟨m, by omega⟩|) :
    (T.swap ⟨m, by omega⟩ (by simp) hd).trunc.trunc = T.trunc.trunc := by
  refine Std.ext fun j => ?_
  rw [trunc_box, trunc_box, swap_box, trunc_box, trunc_box, Equiv.swap_apply_of_ne_of_ne]
  · intro e
    have := congrArg Fin.val e
    simp only [Fin.val_castSucc] at this
    omega
  · intro e
    have := congrArg Fin.val e
    simp only [Fin.val_castSucc] at this
    omega

/-- After the exchange of the last two entries the cell before the last one is the former last
cell. -/
theorem trunc_swap_box_last (T : Std (m + 2))
    (hd : 2 ≤ |T.content ⟨m + 1, by omega⟩ - T.content ⟨m, by omega⟩|) :
    (T.swap ⟨m, by omega⟩ (by simp) hd).trunc.box (Fin.last m) = T.box (Fin.last (m + 1)) := by
  rw [trunc_box, swap_box]
  have h1 : (Fin.last m).castSucc = (⟨m, by omega⟩ : Fin (m + 2)) := Fin.ext rfl
  rw [h1, Equiv.swap_apply_left]
  exact congrArg T.box (Fin.ext rfl)

/-- Two standard tableaux of one shape that agree up to their last two cells, and whose shapes
without the last cell differ, are exchanged by the exchange of their last two entries. -/
theorem exists_swap_eq_of_trunc_trunc_eq {T T' : Std (m + 2)}
    (h : T.trunc.trunc = T'.trunc.trunc) (hs : T.shape = T'.shape)
    (hne : T.trunc.shape ≠ T'.trunc.shape) :
    ∃ hd : 2 ≤ |T.content ⟨m + 1, by omega⟩ - T.content ⟨m, by omega⟩|,
      T' = T.swap ⟨m, by omega⟩ (by simp) hd := by
  -- the last two cells of the two tableaux
  have e1 : T.trunc.shape.cells = insert (T.trunc.box (Fin.last m)) T.trunc.trunc.shape.cells :=
    T.trunc.cells_shape_eq_insert
  have e1' : T'.trunc.shape.cells =
      insert (T'.trunc.box (Fin.last m)) T.trunc.trunc.shape.cells := by
    rw [h]
    exact T'.trunc.cells_shape_eq_insert
  have e2 : T.shape.cells = insert (T.box (Fin.last (m + 1))) T.trunc.shape.cells :=
    T.cells_shape_eq_insert
  have e2' : T'.shape.cells = insert (T'.box (Fin.last (m + 1))) T'.trunc.shape.cells :=
    T'.cells_shape_eq_insert
  have hx : T.trunc.box (Fin.last m) ≠ T'.trunc.box (Fin.last m) := fun e =>
    hne (YoungDiagram.ext (by rw [e1, e1', e]))
  have hx'κ : T'.trunc.box (Fin.last m) ∉ T.trunc.trunc.shape := by
    rw [h]
    exact T'.trunc.box_last_notMem_shape_trunc
  have hxκ : T.trunc.box (Fin.last m) ∉ T.trunc.trunc.shape :=
    T.trunc.box_last_notMem_shape_trunc
  -- the cell before the last one of `T'` is the last one of `T`
  have hA : T'.trunc.box (Fin.last m) = T.box (Fin.last (m + 1)) := by
    have h1 : T'.trunc.box (Fin.last m) ∈ T.shape.cells := by
      rw [hs, e2', e1']
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rw [e2, e1, Finset.mem_insert, Finset.mem_insert] at h1
    rcases h1 with h1 | h1 | h1
    · exact h1
    · exact absurd h1.symm hx
    · exact absurd ((mem_cells _).1 h1) hx'κ
  -- and the last one of `T'` is the cell before the last one of `T`
  have hB : T'.box (Fin.last (m + 1)) = T.trunc.box (Fin.last m) := by
    have h1 : T.trunc.box (Fin.last m) ∈ T'.shape.cells := by
      rw [← hs, e2, e1]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rw [e2', e1', Finset.mem_insert, Finset.mem_insert] at h1
    rcases h1 with h1 | h1 | h1
    · exact h1.symm
    · exact absurd h1 hx
    · exact absurd ((mem_cells _).1 h1) hxκ
  have hbox : ∀ j : Fin (m + 2), T'.box j =
      T.box (Equiv.swap (⟨m, by omega⟩ : Fin (m + 2)) ⟨m + 1, by omega⟩ j) := by
    intro j
    rcases Nat.lt_or_ge j.val m with hj | hj
    · have h1 : j = (⟨j.val, hj⟩ : Fin m).castSucc.castSucc := Fin.ext rfl
      have h2 := congrArg (fun W : Std m => W.box ⟨j.val, hj⟩) h
      simp only [trunc_box] at h2
      rw [Equiv.swap_apply_of_ne_of_ne (fun e => by
        have := congrArg Fin.val e
        simp only at this
        omega) (fun e => by
        have := congrArg Fin.val e
        simp only at this
        omega)]
      rw [h1]
      exact h2.symm
    · rcases hj.lt_or_eq with hj | hj
      · have h1 : j = ⟨m + 1, by omega⟩ := Fin.ext (by have := j.isLt; simp only; omega)
        rw [h1, Equiv.swap_apply_right]
        exact hB
      · have h1 : j = ⟨m, by omega⟩ := Fin.ext hj.symm
        rw [h1, Equiv.swap_apply_left]
        exact hA
  have hstd : IsStdSeq (T.box ∘ Equiv.swap (⟨m, by omega⟩ : Fin (m + 2)) ⟨m + 1, by omega⟩) := by
    have h1 : T.box ∘ Equiv.swap (⟨m, by omega⟩ : Fin (m + 2)) ⟨m + 1, by omega⟩ = T'.box :=
      funext fun j => (hbox j).symm
    rw [h1]
    exact T'.isStdSeq
  exact ⟨(T.isStdSeq_comp_swap_iff ⟨m, by omega⟩ (by simp)).1 hstd, Std.ext hbox⟩

/-- If the exchange of the last two entries of an alcove path is an alcove path, the contents
of the last two cells differ by at most `n + K - 2`. -/
theorem IsAlcovePath.abs_content_sub_le_last (hn : 2 ≤ n) {T : Std (m + 2)}
    (hd : 2 ≤ |T.content ⟨m + 1, by omega⟩ - T.content ⟨m, by omega⟩|)
    (hT : T.IsAlcovePath n K) (hS : (T.swap ⟨m, by omega⟩ (by simp) hd).IsAlcovePath n K) :
    |T.content ⟨m + 1, by omega⟩ - T.content ⟨m, by omega⟩| ≤ (n : ℤ) + K - 2 := by
  have hκ : IsAlcove n K T.trunc.trunc.shape := hT.2.2.isAlcove
  -- the two cells can be added to the shape without them, in both orders
  have hx : T.trunc.trunc.shape.IsAddable (T.trunc.box (Fin.last m)) := T.trunc.isAddable_box_last
  have hy : T.trunc.trunc.shape.IsAddable (T.box (Fin.last (m + 1))) := by
    have h1 := (T.swap ⟨m, by omega⟩ (by simp) hd).trunc.isAddable_box_last
    rwa [trunc_trunc_swap, trunc_swap_box_last] at h1
  have hxα := (isAlcove_iff_of_cells_eq_insert hn hκ hx T.trunc.cells_shape_eq_insert).1 hT.2.1
  have hyα : (T.box (Fin.last (m + 1))).1 < n ∧ ((T.box (Fin.last (m + 1))).1 = 0 →
      T.trunc.trunc.shape.rowLen 0 < T.trunc.trunc.shape.rowLen (n - 1) + K) := by
    refine (isAlcove_iff_of_cells_eq_insert hn hκ hy ?_).1 hS.2.1
    have h1 := (T.swap ⟨m, by omega⟩ (by simp) hd).trunc.cells_shape_eq_insert
    rwa [trunc_trunc_swap, trunc_swap_box_last] at h1
  have hne : T.trunc.box (Fin.last m) ≠ T.box (Fin.last (m + 1)) := fun e => by
    have := congrArg Fin.val (T.isStdSeq.1 e)
    simp at this
  have h0 : T.trunc.trunc.shape.rowLen 0 < T.trunc.trunc.shape.rowLen (n - 1) + K ∨
      ((T.trunc.box (Fin.last m)).1 ≠ 0 ∧ (T.box (Fin.last (m + 1))).1 ≠ 0) ∨
      ((T.trunc.box (Fin.last m)).1 ≠ n - 1 ∧ (T.box (Fin.last (m + 1))).1 ≠ n - 1) := by
    by_cases h1 : T.trunc.trunc.shape.rowLen 0 < T.trunc.trunc.shape.rowLen (n - 1) + K
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨fun e => h1 (hxα.2 e), fun e => h1 (hyα.2 e)⟩)
  have key := hκ.abs_content_sub_le hx hy hxα.1 hyα.1 hne h0
  rw [abs_sub_comm] at key
  exact key

end Std

end YoungDiagram
