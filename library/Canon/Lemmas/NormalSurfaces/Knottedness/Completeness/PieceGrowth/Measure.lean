/-
The prism cells of a stage, counted by their weight.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.StagePotential

/-!
# Counting the pieces of a stage

The cells of a stage that are prisms between two lakes are pieces of plates and slabs.  The weight
of a prism is six times its sides and bridges together, and a cut along verticals adds twenty-four
to it for each new cell.  So the excess of the weights over twenty-four does not grow when pieces
are cut, and the pieces of weight at least twenty-four grow in number only from pieces with an
excess, if at twenty-four a piece with two bridges counts four times and one with two glued sides
twice.  Pieces below twenty-four are not cut.  Each of the three numbers
grows in a step by a multiple of the ones before it and of the darts that come from the core, so
they stay polynomial in the steps and the potential.

## Main definitions

* `PatternedComplex.pieceExcess`, `PatternedComplex.pieceMultiplicity`,
  `PatternedComplex.pieceCount`, `PatternedComplex.smallPieceCount`.
* `PatternedComplex.HasBoundedPieces`: the bound after a number of steps.

## Main results

* `PatternedComplex.sum_cellReps_le`: sums over cells against sums over their cells of origin.
* `PatternedComplex.hasBoundedPieces_zero`, `PatternedComplex.HasBoundedPieces.mono`,
  `PatternedComplex.HasBoundedPieces.succ`.
* `PatternedComplex.HasBoundedPieces.size_le`: the darts are polynomially many.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Finset

open scoped Classical

variable (C : PatternedComplex)

/-- One dart of each cell with a property. -/
noncomputable def cellReps (p : Fin C.size → Prop) : Finset (Fin C.size) :=
  {d | p d ∧ ∀ e ∈ cellDarts d, d ≤ e}

/-- One dart of each prism cell. -/
noncomputable def pieceCells : Finset (Fin C.size) :=
  C.cellReps fun d => ¬ C.IsCore d

/-- The excess of the weights of the prism cells over twenty-four. -/
noncomputable def pieceExcess : ℕ :=
  ∑ d ∈ C.pieceCells, (weight (cellDarts d) - 24)

variable {C} in
/-- How often a prism cell is counted among the larger pieces: at weight twenty-four four times
with two bridges and twice with two glued sides, as such a prism can be halved. -/
noncomputable def pieceMultiplicity (d : Fin C.size) : ℕ :=
  if weight (cellDarts d) < 24 then 0
  else if 24 < weight (cellDarts d) then 1
  else if 4 ≤ (bridgeDarts (cellDarts d)).card then 4
  else if 8 ≤ {e ∈ cellDarts d | C.kind e = .glued}.card then 2
  else 1

/-- The prism cells of weight at least twenty-four by their multiplicities. -/
noncomputable def pieceCount : ℕ :=
  ∑ d ∈ C.pieceCells, pieceMultiplicity d

/-- The prism cells of weight below twenty-four. -/
noncomputable def smallPieceCount : ℕ :=
  {d ∈ C.pieceCells | weight (cellDarts d) < 24}.card

/-- The unit of the growth of pieces when the potential is at most `b`. -/
noncomputable def pieceUnit (b : ℕ) : ℕ :=
  1000000 * (potentialBase * b + 1)

/-- The prism cells after `k` steps from a stage of potential at most `b`. -/
structure HasBoundedPieces (k b : ℕ) : Prop where
  /-- The excess is linear in the steps. -/
  excess_le : C.pieceExcess ≤ k * pieceUnit b
  /-- The larger pieces are quadratically many. -/
  count_le : C.pieceCount ≤ (k * pieceUnit b) ^ 2
  /-- The small pieces are cubically many. -/
  small_le : C.smallPieceCount ≤ (k * pieceUnit b) ^ 3

variable {C}

/-- Every dart with a property of cells has the chosen dart of its cell. -/
theorem exists_mem_cellReps {p : Fin C.size → Prop}
    (hp : ∀ d e, C.cellSetoid d e → p d → p e) {d : Fin C.size} (hd : p d) :
    ∃ e ∈ C.cellReps p, C.cellSetoid d e := by
  have hne : (cellDarts d).Nonempty := ⟨d, mem_cellDarts.2 (Setoid.refl' _ d)⟩
  have hm := mem_cellDarts.1 (min'_mem _ hne)
  refine ⟨_, mem_filter.2 ⟨mem_univ _, hp _ _ hm hd, fun x hx => ?_⟩, hm⟩
  rw [← cellDarts_eq_of_cellSetoid hm] at hx
  exact min'_le _ x hx

/-- A cell has one chosen dart. -/
theorem eq_of_mem_cellReps {p : Fin C.size → Prop} {d e : Fin C.size} (hd : d ∈ C.cellReps p)
    (he : e ∈ C.cellReps p) (h : C.cellSetoid d e) : d = e :=
  le_antisymm ((mem_filter.1 hd).2.2 e (mem_cellDarts.2 h))
    ((mem_filter.1 he).2.2 d (mem_cellDarts.2 (Setoid.symm' _ h)))

/-- **Sums over cells against the cells they come from**: when the children of each cell with the
property give no more than it, all give no more than all. -/
theorem sum_cellReps_le {C' : PatternedComplex} {φ : Fin C'.size → Fin C.size}
    {p : Fin C.size → Prop} (hp : ∀ d e, C.cellSetoid d e → p d → p e)
    {s : Finset (Fin C'.size)} (hs : ∀ e ∈ s, p (φ e)) {f : Fin C'.size → ℕ}
    {g : Fin C.size → ℕ}
    (h : ∀ d ∈ C.cellReps p, ∑ e ∈ s with C.cellSetoid d (φ e), f e ≤ g d) :
    ∑ e ∈ s, f e ≤ ∑ d ∈ C.cellReps p, g d := by
  have hd : Set.PairwiseDisjoint (↑(C.cellReps p) : Set (Fin C.size))
      fun d => s.filter fun e => C.cellSetoid d (φ e) := fun a ha b hb hab =>
    disjoint_left.2 fun e he he' => hab (eq_of_mem_cellReps ha hb
      (Setoid.trans' _ (mem_filter.1 he).2 (Setoid.symm' _ (mem_filter.1 he').2)))
  have hu : (C.cellReps p).biUnion (fun d => s.filter fun e => C.cellSetoid d (φ e)) = s := by
    ext e
    refine ⟨fun he => ?_, fun he => ?_⟩
    · obtain ⟨d, -, he⟩ := mem_biUnion.1 he
      exact (mem_filter.1 he).1
    · obtain ⟨d, hd, hde⟩ := exists_mem_cellReps hp (hs e he)
      exact mem_biUnion.2 ⟨d, hd, mem_filter.2 ⟨he, Setoid.symm' _ hde⟩⟩
  rw [← hu, sum_biUnion hd]
  exact sum_le_sum h

/-- The larger pieces are counted at most four times. -/
theorem pieceMultiplicity_le_four (d : Fin C.size) : pieceMultiplicity d ≤ 4 := by
  simp only [pieceMultiplicity]
  split_ifs <;> omega

/-- A cell with no more weight, bridges and glued darts than one of weight twenty-four has no more
multiplicity. -/
theorem pieceMultiplicity_mono {C' : PatternedComplex} {d : Fin C.size} {e : Fin C'.size}
    (hd : weight (cellDarts d) = 24) (hw : weight (cellDarts e) ≤ weight (cellDarts d))
    (hb : (bridgeDarts (cellDarts e)).card ≤ (bridgeDarts (cellDarts d)).card)
    (hg : {x ∈ cellDarts e | C'.kind x = .glued}.card ≤
      {x ∈ cellDarts d | C.kind x = .glued}.card) :
    pieceMultiplicity e ≤ pieceMultiplicity d := by
  simp only [pieceMultiplicity]
  split_ifs <;> omega

/-- A stage without prism cells has no pieces. -/
theorem hasBoundedPieces_zero (h : ∀ d, C.IsCore d) (b : ℕ) : C.HasBoundedPieces 0 b := by
  have h0 : C.pieceCells = ∅ := by simp [pieceCells, cellReps, h]
  refine ⟨?_, ?_, ?_⟩ <;> simp [pieceExcess, pieceCount, smallPieceCount, h0]

/-- More steps allow more pieces. -/
theorem HasBoundedPieces.mono {k l b : ℕ} (h : C.HasBoundedPieces k b) (hkl : k ≤ l) :
    C.HasBoundedPieces l b :=
  have := Nat.mul_le_mul_right (pieceUnit b) hkl
  ⟨h.excess_le.trans this, h.count_le.trans (Nat.pow_le_pow_left this 2),
    h.small_le.trans (Nat.pow_le_pow_left this 3)⟩

/-- **One step**: the excess grows with the darts from the core, the larger pieces with the excess
and these, the small pieces with all three. -/
theorem HasBoundedPieces.succ {C' : PatternedComplex} {k b c : ℕ} (h : C.HasBoundedPieces k b)
    (hc : c ≤ 120 * (potentialBase * b))
    (hA : C'.pieceExcess ≤ C.pieceExcess + 2000 * c)
    (hN : C'.pieceCount ≤ C.pieceCount + 2000 * (C.pieceExcess + c))
    (hT : C'.smallPieceCount ≤
      C.smallPieceCount + 2000 * (C.pieceExcess + C.pieceCount + c)) :
    C'.HasBoundedPieces (k + 1) b := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hU : pieceUnit b = 1000000 * (potentialBase * b + 1) := rfl
  have hc' : 2000 * c ≤ pieceUnit b := by omega
  have hU' : 2000 ≤ pieceUnit b := by omega
  suffices key : ∀ U, 2000 * c ≤ U → 2000 ≤ U → C.pieceExcess ≤ k * U →
      C.pieceCount ≤ (k * U) ^ 2 → C.smallPieceCount ≤ (k * U) ^ 3 →
      C'.pieceExcess ≤ (k + 1) * U ∧ C'.pieceCount ≤ ((k + 1) * U) ^ 2 ∧
        C'.smallPieceCount ≤ ((k + 1) * U) ^ 3 by
    obtain ⟨a, b', c'⟩ := key _ hc' hU' h₁ h₂ h₃
    exact ⟨a, b', c'⟩
  intro U hc' hU' h₁ h₂ h₃
  have e₂ : U ≤ U ^ 2 := Nat.le_self_pow two_ne_zero U
  have e₃ : U ^ 2 ≤ U ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · calc C'.pieceExcess ≤ k * U + U := by omega
      _ = (k + 1) * U := by ring
  · have : 2000 * (k * U) ≤ k * U ^ 2 := by
      calc 2000 * (k * U) = k * (2000 * U) := by ring
        _ ≤ k * U ^ 2 := Nat.mul_le_mul_left _ (by
          rw [sq]; exact Nat.mul_le_mul_right _ hU')
    calc C'.pieceCount ≤ (k * U) ^ 2 + k * U ^ 2 + U ^ 2 := by omega
      _ ≤ ((k + 1) * U) ^ 2 := by
        ring_nf
        omega
  · have a₁ : 2000 * (k * U) ≤ k * U ^ 3 := by
      calc 2000 * (k * U) = k * (2000 * U) := by ring
        _ ≤ k * U ^ 3 := Nat.mul_le_mul_left _ (le_trans (by
          rw [sq]; exact Nat.mul_le_mul_right _ hU') e₃)
    have a₂ : 2000 * (k * U) ^ 2 ≤ k ^ 2 * U ^ 3 := by
      calc 2000 * (k * U) ^ 2 = k ^ 2 * (2000 * U ^ 2) := by ring
        _ ≤ k ^ 2 * U ^ 3 := Nat.mul_le_mul_left _ (by
          rw [show U ^ 3 = U * U ^ 2 by ring]; exact Nat.mul_le_mul_right _ hU')
    calc C'.smallPieceCount ≤ (k * U) ^ 3 + k ^ 2 * U ^ 3 + k * U ^ 3 + U ^ 3 := by omega
      _ ≤ ((k + 1) * U) ^ 3 := by
        ring_nf
        omega

/-- **The darts are polynomially many** in the steps and a bound on the potential. -/
theorem HasBoundedPieces.size_le {k b : ℕ} (h : C.HasBoundedPieces k b)
    (hw : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120) (hb : C.stagePotential ≤ b) :
    C.size ≤ 120 * b + 49 * (k * pieceUnit b + 1) ^ 3 := by
  have hle : ∀ K : Finset (Fin C.size), K.card ≤ weight K := fun K => (card_le_weight K).1
  have hsub : (univ : Finset (Fin C.size)) ⊆
      C.coreCells.biUnion cellDarts ∪ C.pieceCells.biUnion cellDarts := fun d _ => by
    by_cases hd : C.IsCore d
    · obtain ⟨e, he, hde⟩ := exists_mem_coreCells hd
      exact mem_union_left _ (mem_biUnion.2 ⟨e, he, mem_cellDarts.2 (Setoid.symm' _ hde)⟩)
    · obtain ⟨e, he, hde⟩ := exists_mem_cellReps (p := fun d => ¬ C.IsCore d)
        (fun a a' haa' ha ha' => ha (ha'.congr (Setoid.symm' _ haa'))) hd
      exact mem_union_right _ (mem_biUnion.2 ⟨e, he, mem_cellDarts.2 (Setoid.symm' _ hde)⟩)
  have hcore : (C.coreCells.biUnion cellDarts).card ≤ 120 * b := by
    refine card_biUnion_le.trans (le_trans ?_ (Nat.mul_le_mul_left 120 hb))
    rw [stagePotential, mul_sum]
    exact sum_le_sum fun d hd => ((hle _).trans (hw d (mem_filter.1 hd).2.1)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos ((Nat.le_succ 1).trans two_le_potentialBase)))
  have hpiece : (C.pieceCells.biUnion cellDarts).card ≤
      C.pieceExcess + 24 * C.pieceCount + 24 * C.smallPieceCount := by
    rw [smallPieceCount, card_filter, pieceExcess, pieceCount, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    refine card_biUnion_le.trans (sum_le_sum fun d _ => (hle _).trans ?_)
    simp only [pieceMultiplicity]
    split_ifs <;> omega
  have hall := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_univ, Fintype.card_fin] at hall
  obtain ⟨h₁, h₂, h₃⟩ := h
  generalize k * pieceUnit b = x at *
  have e₂ : x ^ 2 ≤ (x + 1) ^ 3 := (Nat.pow_le_pow_left (Nat.le_succ x) 2).trans
    (Nat.pow_le_pow_right (Nat.succ_pos x) (by norm_num))
  have e₃ : x ^ 3 ≤ (x + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ x) 3
  have e₁ : x ≤ (x + 1) ^ 3 := (Nat.le_succ x).trans (Nat.le_self_pow three_ne_zero _)
  omega

end NormalSurfaces.Knottedness.PatternedComplex
