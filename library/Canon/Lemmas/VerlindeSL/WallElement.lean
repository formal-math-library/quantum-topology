import Canon.Lemmas.KazhdanWenzl.AlcoveLagrange
import Canon.Lemmas.VerlindeSL.AlcoveIdem

/-!
# The wall remainder of a path of alcove diagrams is a path element

Let `q ^ 2` have order `l > n`. The cells in the first `n` rows that can be added to an alcove
diagram `μ` give alcove diagrams, except for the cell after the first row when the first row of
`μ` exceeds its `n`-th row by `l - n`. Since the Lagrange polynomials of the contents of these
cells have sum `1`, the wall remainder `VerlindeSL.wallElt` of a path to `μ` vanishes when `μ`
has no such cell, and is otherwise the path element of the standard tableau of the path
followed by the cell after the first row.

* `KazhdanWenzl.Alc.wallStd`: the standard tableau of a path followed by the cell after the
  first row, a regular tableau (`KazhdanWenzl.Alc.isRegular_wallStd`).
* `VerlindeSL.wallElt_eq_zero`, `VerlindeSL.wallElt_eq_pathElt`: the wall remainder in the
  Hecke algebra.
* `VerlindeSL.wallIdem_eq_zero`, `VerlindeSL.wallIdem_eq_pathIdem`: its action on words.
-/

open CategoryTheory QuantumGroup KazhdanWenzl HeckeAlgebraB HeckeAlgebraB.ContentRep
  YoungDiagram Polynomial

namespace YoungDiagram

/-- The cell after the first row can be added to a Young diagram. -/
theorem isAddable_rowLen_zero (μ : YoungDiagram) : μ.IsAddable (0, μ.rowLen 0) := by
  refine ⟨fun h => lt_irrefl _ (mem_iff_lt_rowLen.1 h), Or.inl rfl, ?_⟩
  rcases Nat.eq_zero_or_pos (μ.rowLen 0) with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (mem_iff_lt_rowLen.2 (Nat.sub_lt h0 Nat.one_pos))

end YoungDiagram

namespace KazhdanWenzl

namespace Alc

variable (n l : ℕ)

/-- The diagram of a path of alcove diagrams with the cell after the first row covers the shape
of the tableau of the path. -/
theorem shape_pathStd_covBy {m : ℕ} {μ : Alc n l m} (s : PieriPath (edge n l) m μ) :
    (pathStd n l s).shape ⋖ μ.1.1.insertCell (0, μ.1.1.rowLen 0)
      μ.1.1.isAddable_rowLen_zero.2.1 μ.1.1.isAddable_rowLen_zero.2.2 := by
  rw [shape_pathStd, covBy_iff]
  refine ⟨cells_subset_iff.1 (Finset.subset_insert _ _), ?_⟩
  change (insert (0, μ.1.1.rowLen 0) μ.1.1.cells).card = μ.1.1.cells.card + 1
  exact Finset.card_insert_of_notMem fun h =>
    μ.1.1.isAddable_rowLen_zero.1 ((mem_cells _).1 h)

/-- The standard tableau of a path of alcove diagrams followed by the cell after the first
row. -/
noncomputable def wallStd {m : ℕ} {μ : Alc n l m} (s : PieriPath (edge n l) m μ) : Std (m + 1) :=
  (pathStd n l s).snoc (shape_pathStd_covBy n l s)

@[simp]
theorem trunc_wallStd {m : ℕ} {μ : Alc n l m} (s : PieriPath (edge n l) m μ) :
    (wallStd n l s).trunc = pathStd n l s :=
  Std.trunc_snoc _ _

theorem box_wallStd_last {m : ℕ} {μ : Alc n l m} (s : PieriPath (edge n l) m μ) :
    (wallStd n l s).box (Fin.last m) = (0, μ.1.1.rowLen 0) := by
  rw [wallStd, Std.snoc_box_last]
  refine (eq_newCell _ ?_ ?_).symm
  · rw [← mem_cells]
    exact Finset.mem_insert_self _ _
  · rw [shape_pathStd]
    exact μ.1.1.isAddable_rowLen_zero.1

theorem content_wallStd_last {m : ℕ} {μ : Alc n l m} (s : PieriPath (edge n l) m μ) :
    (wallStd n l s).content (Fin.last m) = (μ.1.1.rowLen 0 : ℤ) := by
  rw [Std.content, box_wallStd_last]
  simp

variable {n l}

/-- At a unit of order `l ≥ n` the tableau of a path of alcove diagrams followed by the cell
after the first row is regular. -/
theorem isRegular_wallStd {k : Type*} [Field k] {t : kˣ} (hn : 0 < n) (hl : orderOf t = l)
    (hnl : n ≤ l) {m : ℕ} {μ : Alc n l m} (s : PieriPath (edge n l) m μ) :
    IsRegular t n (wallStd n l s) :=
  isRegular_of_isAlcovePath_trunc (K := l - n) (by rw [hl]; omega)
    (by rw [trunc_wallStd]; exact isAlcovePath_pathStd s) (by rw [box_wallStd_last]; exact hn)

end Alc

end KazhdanWenzl

namespace VerlindeSL

variable {q : ℂˣ} {n l : ℕ}

open Classical in
/-- The wall remainder of a path to `μ` is the element of the path times the sum of the
Lagrange polynomials, at the last Jucys–Murphy element, of the contents of the cells that can
be added to `μ` in the first `n` rows but not inside the alcove. -/
theorem wallElt_eq_sum (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l) (m : ℕ)
    (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ) :
    wallElt q n l m μ s =
      ∑ c ∈ (addContents n μ.1.1).filter fun c => ¬(c = (μ.1.1.rowLen 0 : ℤ) →
          μ.1.1.rowLen 0 < μ.1.1.rowLen (n - 1) + (l - n)),
        incl ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (Nat.le_succ m) (alcoveElt q n l m μ s) *
          aeval (OqSL.pathJm q (m + 1) m) (lagPoly (q ^ 2) n μ.1.1 c) := by
  have h1 : (∑ ν : Alc n l (m + 1), if h : Alc.edge n l m μ ν then
        alcoveElt q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩ else 0) =
      ∑ ν : Alc n l (m + 1), if h : Alc.edge n l m μ ν then
        incl ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (Nat.le_succ m) (alcoveElt q n l m μ s) *
          aeval (OqSL.pathJm q (m + 1) m) (lagPoly (q ^ 2) n μ.1.1
            (((newCell (Alc.covBy_of_edge h)).2 : ℤ) - (newCell (Alc.covBy_of_edge h)).1))
        else 0 := by
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : Alc.edge n l m μ ν
    · rw [dif_pos h, dif_pos h, alcoveElt_succ, addedContent_eq h]
    · rw [dif_neg h, dif_neg h]
  have h2 := Alc.sum_edge_eq_sum_addContents hn μ (fun c : ℤ =>
    incl ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (Nat.le_succ m) (alcoveElt q n l m μ s) *
      aeval (OqSL.pathJm q (m + 1) m) (lagPoly (q ^ 2) n μ.1.1 c))
  have h3 : incl ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (Nat.le_succ m) (alcoveElt q n l m μ s) =
      ∑ c ∈ addContents n μ.1.1,
        incl ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (Nat.le_succ m) (alcoveElt q n l m μ s) *
          aeval (OqSL.pathJm q (m + 1) m) (lagPoly (q ^ 2) n μ.1.1 c) := by
    rw [← Finset.mul_sum, ← map_sum, sum_lagPoly (by omega) fun c hc c' hc' hne =>
      Alc.qnum_ne_of_mem_addContents hl hnl.le μ hc hc' hne, map_one, mul_one]
  have h4 := Finset.sum_filter_add_sum_filter_not (addContents n μ.1.1) (fun c : ℤ =>
    c = (μ.1.1.rowLen 0 : ℤ) → μ.1.1.rowLen 0 < μ.1.1.rowLen (n - 1) + (l - n)) (fun c : ℤ =>
    incl ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (Nat.le_succ m) (alcoveElt q n l m μ s) *
      aeval (OqSL.pathJm q (m + 1) m) (lagPoly (q ^ 2) n μ.1.1 c))
  rw [wallElt, h1, h2, sub_eq_iff_eq_add']
  exact h3.trans h4.symm

/-- The wall remainder of a path to a diagram whose first row exceeds its `n`-th row by less
than `l - n` vanishes. -/
theorem wallElt_eq_zero (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l) (m : ℕ)
    (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ)
    (hμ : μ.1.1.rowLen 0 < μ.1.1.rowLen (n - 1) + (l - n)) : wallElt q n l m μ s = 0 := by
  rw [wallElt_eq_sum hn hl hnl, Finset.filter_false_of_mem fun c _ hc => hc fun _ => hμ,
    Finset.sum_empty]

/-- The wall remainder of a path to a diagram whose first row exceeds its `n`-th row by `l - n`
is the path element of the tableau of the path followed by the cell after the first row. -/
theorem wallElt_eq_pathElt (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l) (m : ℕ)
    (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ)
    (hμ : ¬μ.1.1.rowLen 0 < μ.1.1.rowLen (n - 1) + (l - n)) :
    wallElt q n l m μ s = OqSL.pathElt q n (m + 1) (Alc.wallStd n l s) := by
  have hf : ((addContents n μ.1.1).filter fun c => ¬(c = (μ.1.1.rowLen 0 : ℤ) →
      μ.1.1.rowLen 0 < μ.1.1.rowLen (n - 1) + (l - n))) = {(μ.1.1.rowLen 0 : ℤ)} := by
    ext c
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hc⟩
      by_contra hne
      exact hc fun h => absurd h hne
    · rintro rfl
      exact ⟨rowLen_zero_mem_addContents (by omega) _, fun h => hμ (h rfl)⟩
  rw [wallElt_eq_sum hn hl hnl, hf, Finset.sum_singleton, OqSL.pathElt_succ,
    Alc.trunc_wallStd, Alc.shape_pathStd, Alc.content_wallStd_last]
  rfl

/-- The wall remainder of a path to a diagram whose first row exceeds its `n`-th row by less
than `l - n` acts on words by zero. -/
theorem wallIdem_eq_zero (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l) (m : ℕ)
    (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ)
    (hμ : μ.1.1.rowLen 0 < μ.1.1.rowLen (n - 1) + (l - n)) : wallIdem q n l m μ s = 0 := by
  rw [wallIdem, wallElt_eq_zero hn hl hnl m μ s hμ, map_zero]

/-- The wall remainder of a path to a diagram whose first row exceeds its `n`-th row by `l - n`
acts on words as the element of the tableau of the path followed by the cell after the first
row. -/
theorem wallIdem_eq_pathIdem (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l) (m : ℕ)
    (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ)
    (hμ : ¬μ.1.1.rowLen 0 < μ.1.1.rowLen (n - 1) + (l - n)) :
    wallIdem q n l m μ s = OqSL.pathIdem q n (m + 1) (Alc.wallStd n l s) := by
  rw [wallIdem, wallElt_eq_pathElt hn hl hnl m μ s hμ, OqSL.pathIdem]

end VerlindeSL
