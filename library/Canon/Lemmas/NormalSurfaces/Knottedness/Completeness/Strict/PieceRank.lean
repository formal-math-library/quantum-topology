/-
The ranks of the prism cells with two counted sides.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutDescent
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.Measure
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.Measure

/-!
# The rank of a piece

A glued dart is counted when beyond it is the core or a cell with two glued sides.  A prism is
plated when it is glued to the core only, along one run of sides, and has few other sides; any other
prism with two counted sides is a piece.  A piece is ranked by the square of its excess, in which a
bridge counts twice, and then by its counted darts.  So of the pieces cut from one piece either one
is left, with no higher rank, or their ranks together are lower.

The potential and the pairs of bridges, times a unit that exceeds what the ranks of the pieces can
gain in one step, and the ranks together make the measure of a step.

## Main definitions

* `PatternedComplex.HasTwoGluedRegions`, `PatternedComplex.IsCounted`,
  `PatternedComplex.IsPlatedCell`, `PatternedComplex.IsRankedPiece`.
* `PatternedComplex.pieceRank`, `PatternedComplex.pieceRanks`, `PatternedComplex.stepMeasure`.

## Main results

* `PatternedComplex.sum_pieceRank_le_and`: the pieces from one piece.
* `PatternedComplex.stepMeasure_lt_of_stagePotential_lt`,
  `PatternedComplex.stepMeasure_lt_of_bridgePairs_lt`.
* `PatternedComplex.stepMeasure_le`: the measure of a stage without prisms.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset

open scoped Classical

variable (C : PatternedComplex)

/-- The cell of the dart has glued darts of two regions. -/
def HasTwoGluedRegions (d : Fin C.size) : Prop :=
  ∃ x y, C.cellSetoid d x ∧ C.cellSetoid d y ∧ C.kind x = .glued ∧ C.kind y = .glued ∧
    ¬ C.SameRegion x y

/-- A glued dart is counted when beyond it is the core or a cell with two glued regions. -/
def IsCounted (x : Fin C.size) : Prop :=
  C.kind x = .glued ∧ (C.IsCore (C.glue x) ∨ C.HasTwoGluedRegions (C.glue x))

/-- A prism is plated when it is glued to the core only, along one run of sides, and weighs little
beside them. -/
structure IsPlatedCell (d : Fin C.size) : Prop where
  /-- The cell is a prism. -/
  not_core : ¬ C.IsCore d
  /-- A glued dart leads to the core. -/
  glue_core : ∀ x, C.cellSetoid d x → C.kind x = .glued → C.IsCore (C.glue x)
  /-- The glued sides follow each other. -/
  linked : ∀ x y, C.cellSetoid d x → C.cellSetoid d y → C.kind x = .glued → C.kind y = .glued →
    Relation.EqvGen C.GluedStep x y
  /-- The weight is at most three times the glued darts and twelve. -/
  weight_le :
    weight (cellDarts d) ≤ 3 * ({x ∈ cellDarts d | C.kind x = .glued} : Finset _).card + 12

/-- A piece is a prism that is not plated and has counted darts of two regions. -/
def IsRankedPiece (d : Fin C.size) : Prop :=
  ¬ C.IsCore d ∧ ¬ C.IsPlatedCell d ∧ ∃ x y, C.cellSetoid d x ∧ C.cellSetoid d y ∧
    C.IsCounted x ∧ C.IsCounted y ∧ ¬ C.SameRegion x y

/-- The counted darts of a cell. -/
noncomputable def countedDarts (d : Fin C.size) : Finset (Fin C.size) :=
  {x ∈ cellDarts d | C.IsCounted x}

variable {C} in
/-- The weight over twenty-four, where a bridge counts twice. -/
noncomputable def chordExcess (d : Fin C.size) : ℕ :=
  weight (cellDarts d) + 3 * (bridgeDarts (cellDarts d)).card - 24

/-- The rank of a piece: the square of its excess and then its counted darts. -/
noncomputable def pieceRank (d : Fin C.size) : ℕ :=
  32 * chordExcess d ^ 2 + (C.countedDarts d).card + 1

/-- The ranks of all pieces together. -/
noncomputable def pieceRanks : ℕ :=
  ∑ d ∈ C.cellReps C.IsRankedPiece, C.pieceRank d

/-- The potential and the bridge pairs in units of `U`, and the ranks of the pieces. -/
noncomputable def stepMeasure (U : ℕ) : ℕ :=
  (14400 * C.stagePotential ^ 3 + C.bridgePairs) * U + C.pieceRanks

variable {C}

/-- Having two glued regions belongs to the cell. -/
theorem HasTwoGluedRegions.congr {d e : Fin C.size} (hde : C.cellSetoid d e)
    (h : C.HasTwoGluedRegions d) : C.HasTwoGluedRegions e := by
  obtain ⟨x, y, hx, hy, h⟩ := h
  exact ⟨x, y, Setoid.trans' _ (Setoid.symm' _ hde) hx, Setoid.trans' _ (Setoid.symm' _ hde) hy, h⟩

/-- Being counted belongs to the region. -/
theorem IsCounted.of_sameRegion {x y : Fin C.size} (hxy : C.SameRegion x y) (h : C.IsCounted x) :
    C.IsCounted y := by
  have hg := cellSetoid_glue_of_sameRegion h.1 hxy
  exact ⟨(C.kind_eq_of_sameRegion hxy).trans h.1, h.2.imp (·.congr hg) (·.congr hg)⟩

/-- Being plated belongs to the cell. -/
theorem IsPlatedCell.congr {d e : Fin C.size} (hde : C.cellSetoid d e) (h : C.IsPlatedCell d) :
    C.IsPlatedCell e :=
  ⟨fun he => h.not_core (he.congr (Setoid.symm' _ hde)),
    fun x hx => h.glue_core x (Setoid.trans' _ hde hx),
    fun x y hx hy => h.linked x y (Setoid.trans' _ hde hx) (Setoid.trans' _ hde hy),
    cellDarts_eq_of_cellSetoid hde ▸ h.weight_le⟩

/-- Being a piece belongs to the cell. -/
theorem IsRankedPiece.congr {d e : Fin C.size} (hde : C.cellSetoid d e) (h : C.IsRankedPiece d) :
    C.IsRankedPiece e := by
  obtain ⟨hc, hp, x, y, hx, hy, h⟩ := h
  exact ⟨fun he => hc (he.congr (Setoid.symm' _ hde)),
    fun he => hp (he.congr (Setoid.symm' _ hde)), x, y, Setoid.trans' _ (Setoid.symm' _ hde) hx,
    Setoid.trans' _ (Setoid.symm' _ hde) hy, h⟩

/-- A piece has two glued regions. -/
theorem IsRankedPiece.hasTwoGluedRegions {d : Fin C.size} (h : C.IsRankedPiece d) :
    C.HasTwoGluedRegions d :=
  let ⟨_, _, x, y, hx, hy, hcx, hcy, hxy⟩ := h
  ⟨x, y, hx, hy, hcx.1, hcy.1, hxy⟩

/-- Membership of the counted darts. -/
theorem mem_countedDarts {d x : Fin C.size} :
    x ∈ C.countedDarts d ↔ C.cellSetoid d x ∧ C.IsCounted x := by
  simp [countedDarts, mem_cellDarts]

/-- The counted darts are no more than the excess and twenty-four. -/
theorem card_countedDarts_le (d : Fin C.size) :
    (C.countedDarts d).card ≤ chordExcess d + 24 := by
  have : (C.countedDarts d).card ≤ weight (cellDarts d) :=
    (card_filter_le _ _).trans (card_le_weight (cellDarts d)).1
  simp only [chordExcess]
  omega

/-- The rank of a piece is positive. -/
theorem pieceRank_pos (d : Fin C.size) : 0 < C.pieceRank d :=
  Nat.succ_pos _

/-- **The pieces from one piece**: if bounds on their excesses are together no more than its
excess, positive where there are two of them, and one alone has no more counted darts, then their
ranks are together no more than its rank, and less unless there is one, as counted and with the
same excess. -/
theorem sum_pieceRank_le_and {C' : PatternedComplex} {d : Fin C.size} {s : Finset (Fin C'.size)}
    {f : Fin C'.size → ℕ} (hf : ∀ e ∈ s, chordExcess e ≤ f e)
    (hE : ∑ e ∈ s, f e ≤ chordExcess d) (hpos : ∀ e ∈ s, ∀ e' ∈ s, e ≠ e' → 0 < f e)
    (hone : ∀ e, s = {e} → (C'.countedDarts e).card ≤ (C.countedDarts d).card) :
    ∑ e ∈ s, C'.pieceRank e ≤ C.pieceRank d ∧
      (∑ e ∈ s, C'.pieceRank e = C.pieceRank d → ∃ e, s = {e} ∧
        chordExcess e = chordExcess d ∧
        (C'.countedDarts e).card = (C.countedDarts d).card) := by
  by_cases h : ∃ e, s = {e}
  · obtain ⟨e, rfl⟩ := h
    rw [sum_singleton] at hE ⊢
    have hc := hone e rfl
    have hsq := Nat.pow_le_pow_left ((hf e (mem_singleton_self e)).trans hE) 2
    simp only [pieceRank]
    refine ⟨by omega, fun heq => ⟨e, rfl, ?_, by omega⟩⟩
    exact Nat.pow_left_injective two_ne_zero (by omega : chordExcess e ^ 2 = chordExcess d ^ 2)
  · suffices hlt : ∑ e ∈ s, C'.pieceRank e < C.pieceRank d from
      ⟨hlt.le, fun heq => absurd heq hlt.ne⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact pieceRank_pos d
    have hother : ∀ e ∈ s, ∃ e' ∈ s, e ≠ e' := fun e he => by
      by_contra hno
      exact h ⟨e, eq_singleton_iff_unique_mem.2
        ⟨he, fun x hx => by_contra fun hne => hno ⟨x, hx, Ne.symm hne⟩⟩⟩
    set S := ∑ e ∈ s, f e with hS
    -- a piece leaves room for the others, each with an excess
    have hroom : ∀ e ∈ s, f e + 1 ≤ S := fun e he => by
      obtain ⟨e', he', hne⟩ := hother e he
      have h1 := hpos e' he' e he hne.symm
      have h2 : f e + f e' ≤ S := by
        rw [hS, ← sum_pair (f := f) hne]
        exact sum_le_sum_of_subset (by simp [insert_subset_iff, he, he'])
      omega
    have hsq : ∑ e ∈ s, (f e ^ 2 + f e) ≤ S ^ 2 := by
      rw [sq, hS, sum_mul]
      exact sum_le_sum fun e he => le_of_eq_of_le (by ring) (Nat.mul_le_mul_left _ (hroom e he))
    have hrank : ∑ e ∈ s, C'.pieceRank e ≤ ∑ e ∈ s, 32 * (f e ^ 2 + f e) :=
      sum_le_sum fun e he => by
        obtain ⟨e', he', hne⟩ := hother e he
        have := hpos e he e' he' hne
        have := C'.card_countedDarts_le e
        have := hf e he
        have := Nat.pow_le_pow_left this 2
        simp only [pieceRank]
        omega
    rw [← mul_sum] at hrank
    have := (Nat.mul_le_mul_left 32 hsq).trans (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hE 2))
    exact Nat.lt_of_le_of_lt (hrank.trans this) (by simp only [pieceRank]; omega)

/-- A stage without prisms has no pieces. -/
theorem pieceRanks_eq_zero (h : ∀ d, C.IsCore d) : C.pieceRanks = 0 := by
  have h0 : C.cellReps C.IsRankedPiece = ∅ :=
    filter_false_of_mem fun d _ hd => hd.1.1 (h d)
  rw [pieceRanks, h0, sum_empty]

variable {C' : PatternedComplex}

/-- A fall of the potential outweighs a gain of less than a unit by the pieces. -/
theorem stepMeasure_lt_of_stagePotential_lt {U : ℕ}
    (hw : ∀ d, C'.IsCore d → weight (cellDarts d) ≤ 120)
    (h : C'.stagePotential < C.stagePotential) (hr : C'.pieceRanks < C.pieceRanks + U) :
    C'.stepMeasure U < C.stepMeasure U := by
  have hb := bridgePairs_le hw
  have hkey : 14400 * C'.stagePotential ^ 3 + C'.bridgePairs + 1 ≤
      14400 * C.stagePotential ^ 3 + C.bridgePairs := by
    have h3 : (C'.stagePotential + 1) ^ 3 ≤ C.stagePotential ^ 3 := Nat.pow_le_pow_left h 3
    ring_nf at h3 hb ⊢
    omega
  have := Nat.mul_le_mul_right U hkey
  simp only [stepMeasure]
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- A fall of the pairs outweighs a gain of less than a unit by the pieces. -/
theorem stepMeasure_lt_of_bridgePairs_lt {U : ℕ} (h : C'.stagePotential = C.stagePotential)
    (hp : C'.bridgePairs < C.bridgePairs) (hr : C'.pieceRanks < C.pieceRanks + U) :
    C'.stepMeasure U < C.stepMeasure U := by
  have := Nat.mul_le_mul_right U
    (show 14400 * C'.stagePotential ^ 3 + C'.bridgePairs + 1 ≤
      14400 * C.stagePotential ^ 3 + C.bridgePairs by rw [h]; omega)
  simp only [stepMeasure]
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- **The measure of a stage without prisms** is polynomial in the potential and the unit. -/
theorem stepMeasure_le (hw : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120)
    (hcore : ∀ d, C.IsCore d) (U : ℕ) :
    C.stepMeasure U ≤ 28800 * C.stagePotential ^ 3 * U := by
  have hb := bridgePairs_le hw
  have hsq : C.stagePotential ^ 2 ≤ C.stagePotential ^ 3 := by
    rcases Nat.eq_zero_or_pos C.stagePotential with h | h
    · simp [h]
    · exact Nat.pow_le_pow_right h (by decide)
  rw [stepMeasure, pieceRanks_eq_zero hcore, Nat.add_zero]
  exact Nat.mul_le_mul_right U (by omega)

end NormalSurfaces.Knottedness.PatternedComplex
