/-
The pieces that come from pieces, against the pieces before.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.Measure
import Canon.Lemmas.NormalSurfaces.Knottedness.Purge

/-!
# The pieces that come from pieces

A set of cells of one stage comes from the prism cells of another so that the children of a cell
have no more excess together, are at most twice its weight many, do not gain on a cell of weight
twenty-four and are one small cell when the cell is small.  Then their excess is no more, their
number grows with the excess only, and the small ones and the darts of those from cells that are
not small grow with the excess and the number.

## Main definitions

* `PatternedComplex.HasPieceChildren`: the rules on the children of the prism cells.
* `PatternedComplex.HasPieceOrigins`: the cells of a purge against those before it.

## Main results

* `PatternedComplex.HasPieceChildren.sum_excess_le`.
* `PatternedComplex.HasPieceChildren.sum_count_le`.
* `PatternedComplex.HasPieceChildren.card_small_le`.
* `PatternedComplex.HasPieceChildren.sum_weight_le`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Finset

open scoped Classical

variable {C X : PatternedComplex}

/-- The cells `s` come by `φ` from the prism cells of `C` as pieces of pieces do. -/
structure HasPieceChildren (φ : Fin X.size → Fin C.size) (s : Finset (Fin X.size)) : Prop where
  /-- They come from prism cells. -/
  not_core : ∀ e ∈ s, ¬ C.IsCore (φ e)
  /-- The children of a cell have no more excess. -/
  excess : ∀ d ∈ C.pieceCells,
    ∑ e ∈ s with C.cellSetoid d (φ e), (weight (cellDarts e) - 24) ≤ weight (cellDarts d) - 24
  /-- The children of a cell are at most twice its weight many. -/
  card : ∀ d ∈ C.pieceCells,
    (s.filter fun e => C.cellSetoid d (φ e)).card ≤ 2 * weight (cellDarts d)
  /-- A cell of weight twenty-four gains no multiplicity. -/
  tight : ∀ d ∈ C.pieceCells, weight (cellDarts d) = 24 →
    ∑ e ∈ s with C.cellSetoid d (φ e), pieceMultiplicity e ≤ pieceMultiplicity d
  /-- A small cell has one small child at most. -/
  small : ∀ d ∈ C.pieceCells, weight (cellDarts d) < 24 →
    (s.filter fun e => C.cellSetoid d (φ e)).card ≤ 1 ∧
      ∀ e ∈ s, C.cellSetoid d (φ e) → weight (cellDarts e) < 24

/-- The cells of `C'` come by `ψ` from kept cells of `X` outside the product part, no heavier and
with no more bridges and glued darts, or are plates of records, as long as their chains. -/
structure HasPieceOrigins {C' : PatternedComplex} (V : Finset (Fin X.size))
    (rs : List X.CapRecord) (ψ : Fin C'.size → Fin X.size ⊕ X.CapRecord) : Prop where
  /-- A cell from a cell. -/
  old : ∀ e ∈ C'.pieceCells, ∀ u, ψ e = .inl u → u ∈ X.keptDarts rs ∧ u ∉ X.productDarts V ∧
    weight (cellDarts e) ≤ weight (cellDarts u) ∧
    (bridgeDarts (cellDarts e)).card ≤ (bridgeDarts (cellDarts u)).card ∧
    {x ∈ cellDarts e | C'.kind x = .glued}.card ≤ {x ∈ cellDarts u | X.kind x = .glued}.card
  /-- A cell from a record. -/
  plate : ∀ e ∈ C'.pieceCells, ∀ r, ψ e = .inr r → r ∈ rs ∧
    weight (cellDarts e) ≤ 12 * (r.out.length + 1) ∧
    (r.out.length = 1 → weight (cellDarts e) < 24) ∧
    ∃ x, r.receiver = some x ∧ x ∈ X.keptDarts rs ∧ x ∉ X.productDarts V
  /-- One cell from a cell. -/
  old_injective : ∀ e ∈ C'.pieceCells, ∀ e' ∈ C'.pieceCells, ∀ u u', ψ e = .inl u →
    ψ e' = .inl u' → X.cellSetoid u u' → e = e'
  /-- One cell from a record. -/
  plate_injective : ∀ e ∈ C'.pieceCells, ∀ e' ∈ C'.pieceCells, ∀ r, ψ e = .inr r →
    ψ e' = .inr r → e = e'

namespace HasPieceChildren

variable {φ : Fin X.size → Fin C.size} {s : Finset (Fin X.size)} (h : HasPieceChildren φ s)
include h

/-- Sums over the children against sums over the prism cells. -/
theorem sum_le {f : Fin X.size → ℕ} {g : Fin C.size → ℕ} {t : Finset (Fin X.size)} (ht : t ⊆ s)
    (hfg : ∀ d ∈ C.pieceCells, ∑ e ∈ t with C.cellSetoid d (φ e), f e ≤ g d) :
    ∑ e ∈ t, f e ≤ ∑ d ∈ C.pieceCells, g d :=
  sum_cellReps_le (fun _ _ hde hd he => hd (he.congr (Setoid.symm' _ hde)))
    (fun e he => h.not_core e (ht he)) hfg

/-- **The excess does not grow.** -/
theorem sum_excess_le : ∑ e ∈ s, (weight (cellDarts e) - 24) ≤ C.pieceExcess :=
  h.sum_le subset_rfl h.excess

/-- The children of a cell that is not small are few. -/
theorem card_le_of_le {d : Fin C.size} (hd : d ∈ C.pieceCells)
    (hw : 24 ≤ weight (cellDarts d)) :
    (s.filter fun e => C.cellSetoid d (φ e)).card ≤
      50 * (weight (cellDarts d) - 24) + 48 * pieceMultiplicity d := by
  have := h.card d hd
  simp only [pieceMultiplicity, if_neg (not_lt.2 hw)]
  split_ifs <;> omega

/-- **The larger pieces grow with the excess only.** -/
theorem sum_count_le :
    ∑ e ∈ s, pieceMultiplicity e ≤ C.pieceCount + 200 * C.pieceExcess := by
  rw [pieceCount, pieceExcess, mul_sum, ← sum_add_distrib]
  refine h.sum_le subset_rfl fun d hd => ?_
  rcases lt_trichotomy (weight (cellDarts d)) 24 with hw | hw | hw
  · refine le_of_eq_of_le (sum_eq_zero fun e he => ?_) (Nat.zero_le _)
    obtain ⟨he, hde⟩ := mem_filter.1 he
    exact if_pos ((h.small d hd hw).2 e he hde)
  · exact (h.tight d hd hw).trans (Nat.le_add_right _ _)
  · refine (sum_le_card_nsmul _ _ 4 fun e _ => pieceMultiplicity_le_four e).trans ?_
    · have := h.card d hd
      rw [smul_eq_mul]
      omega

/-- **The small pieces grow with the excess and the number.** -/
theorem card_small_le : (s.filter fun e => weight (cellDarts e) < 24).card ≤
    C.smallPieceCount + 50 * C.pieceExcess + 48 * C.pieceCount := by
  rw [smallPieceCount, card_filter (fun d => weight (cellDarts d) < 24) C.pieceCells,
    pieceExcess, pieceCount, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
    card_eq_sum_ones]
  refine h.sum_le (filter_subset _ _) fun d hd => ?_
  rw [← card_eq_sum_ones]
  have hsub := card_le_card (filter_subset_filter (fun e => C.cellSetoid d (φ e))
    (filter_subset (fun e => weight (cellDarts e) < 24) s))
  by_cases hw : weight (cellDarts d) < 24
  · have := (h.small d hd hw).1
    rw [if_pos hw]
    omega
  · have := h.card_le_of_le hd (not_lt.1 hw)
    rw [if_neg hw]
    omega

/-- **The darts of the pieces from cells that are not small are linear in the excess and the
number.** -/
theorem sum_weight_le {t : Finset (Fin X.size)} (ht : t ⊆ s)
    (hbig : ∀ e ∈ t, 24 ≤ weight (cellDarts (φ e))) :
    ∑ e ∈ t, weight (cellDarts e) ≤ 1201 * C.pieceExcess + 1152 * C.pieceCount := by
  rw [pieceExcess, pieceCount, mul_sum, mul_sum, ← sum_add_distrib]
  refine h.sum_le ht fun d hd => ?_
  rcases (t.filter fun e => C.cellSetoid d (φ e)).eq_empty_or_nonempty with h0 | ⟨e₀, he₀⟩
  · rw [h0, sum_empty]
    exact Nat.zero_le _
  have hw : 24 ≤ weight (cellDarts d) := by
    obtain ⟨he₀, hde⟩ := mem_filter.1 he₀
    rw [cellDarts_eq_of_cellSetoid hde]
    exact hbig e₀ he₀
  refine (sum_le_sum_of_subset (filter_subset_filter _ ht)).trans ?_
  have hx := h.excess d hd
  have hcard := h.card_le_of_le hd hw
  have hsum : ∑ e ∈ s with C.cellSetoid d (φ e), weight (cellDarts e) ≤
      ∑ e ∈ s with C.cellSetoid d (φ e), ((weight (cellDarts e) - 24) + 24) :=
    sum_le_sum fun e _ => le_tsub_add
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hsum
  omega

end HasPieceChildren

end NormalSurfaces.Knottedness.PatternedComplex
