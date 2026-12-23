/-
Tests for the resolutions of drawn diagrams.
-/
import Canon.LinkPoly.FoamEvaluation.Resolution
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionPieces
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for resolutions

The two resolutions of a curl: the smoothing, with all thicknesses `1`, and the web with a middle
edge of thickness `2`; the ladders for coloured strands.
-/

namespace GlFoam

namespace ResolutionSanity

open Witness DrawnDiagram ResolutionPieces

theorem curl_positive (b : Bool) (k : ℕ) (hk : 0 < k) (c : Fin 1) :
    (curl b k hk).IsPositive c ↔ b = true := by
  cases b <;> simp [DrawnDiagram.IsPositive, det2]

/-- At a crossing of either sign the strand from the lower left is the same segment. -/
theorem curl_strands (b : Bool) (k : ℕ) (hk : 0 < k) (c : Fin 1) :
    (curl b k hk).leftStrand c = 0 ∧ (curl b k hk).rightStrand c = 3 := by
  have h := curl_positive b k hk c
  cases b <;> simp [leftStrand, rightStrand, h]

/-- The ladder stands in the square: its corners, and halfway to the middle its inner points. -/
theorem curl_node (b : Bool) (k : ℕ) (hk : 0 < k) (c : Fin 1) :
    (curl b k hk).node c =
      ![(0, 0), (2, 0), (2, 2), (0, 2), (1 / 2, 1 / 2), (3 / 2, 1 / 2), (3 / 2, 3 / 2),
        (1 / 2, 3 / 2)] := by
  funext i
  rw [node, (curl_strands b k hk c).1, (curl_strands b k hk c).2]
  fin_cases i <;> simp [ladderNode, ladderCentre, halfway, Prod.ext_iff] <;> norm_num

theorem curl_colours (b : Bool) (k : ℕ) (hk : 0 < k) (c : Fin 1) :
    (curl b k hk).leftColour c = k ∧ (curl b k hk).rightColour c = k :=
  ⟨rfl, rfl⟩

/-- Two strands of colour `k` have `k + 1` ladders. -/
theorem curl_state_count (b : Bool) (k : ℕ) (hk : 0 < k) :
    Fintype.card (curl b k hk).State = k + 1 := by
  simp [Fintype.card_pi, (curl_colours b k hk _).1, (curl_colours b k hk _).2]

theorem curl_isPlain (b : Bool) (k : ℕ) (hk : 0 < k) (e : Fin 6) :
    (curl b k hk).IsPlain e ↔ e ≠ 0 ∧ e ≠ 3 := by
  cases b <;> simp [IsPlain, ne_comm, and_comm]

/-- The smoothing has ten segments. -/
theorem curl_smoothing_edges (b : Bool) :
    ((curl b 1 one_pos).resolution fun _ => ⟨0, by simp⟩).numEdges = 10 := by
  rw [numEdges_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [pieceThickness, curl_isPlain, ladderLabel, rung, leftColour, rightColour,
    Fin.sum_univ_eight]
  decide +revert

/-- All segments of the smoothing have thickness `1`. -/
theorem curl_smoothing_thin (b : Bool) (i) :
    ((curl b 1 one_pos).resolution fun _ => ⟨0, by simp⟩).thickness i = 1 := by
  have h : ∀ x, (curl b 1 one_pos).pieceThickness (fun _ => ⟨0, by simp⟩) x ≠ 0 →
      (curl b 1 one_pos).pieceThickness (fun _ => ⟨0, by simp⟩) x = 1 := by
    rintro (e | ⟨c, j⟩)
    · by_cases he : (curl b 1 one_pos).IsPlain e <;> simp [pieceThickness, he]
    · fin_cases j <;> simp [pieceThickness, ladderLabel, rung, leftColour, rightColour]
  exact h _ (pieceThickness_pieceAt _ _ i)

/-- The other resolution has eleven segments. -/
theorem curl_thick_edges (b : Bool) :
    ((curl b 1 one_pos).resolution fun _ => ⟨1, by simp [leftColour, rightColour]⟩).numEdges =
      11 := by
  rw [numEdges_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [pieceThickness, curl_isPlain, ladderLabel, rung, leftColour, rightColour,
    Fin.sum_univ_eight]
  decide +revert

/-- The crossing of a curl has resolutions into ten and into eleven segments. -/
theorem curl_two_resolutions :
    ∃ r r', ((curl true 1 one_pos).resolution r).numEdges = 10 ∧
      ((curl true 1 one_pos).resolution r').numEdges = 11 :=
  ⟨_, _, curl_smoothing_edges true, curl_thick_edges true⟩

/-- In the other resolution an edge of thickness `2` runs up the left, from the point where the
strand from the lower right has joined to the point where it parts again. -/
theorem curl_thick_middle (b : Bool) :
    ∃ i, ((curl b 1 one_pos).resolution fun _ => ⟨1, by simp [leftColour, rightColour]⟩).tail i =
        (1 / 2, 1 / 2) ∧
      ((curl b 1 one_pos).resolution fun _ => ⟨1, by simp [leftColour, rightColour]⟩).head i =
        (1 / 2, 3 / 2) ∧
      ((curl b 1 one_pos).resolution fun _ => ⟨1, by simp [leftColour, rightColour]⟩).thickness i =
        2 := by
  obtain ⟨i, h1, h2, h3⟩ := exists_segment (curl b 1 one_pos)
    (fun _ => ⟨1, by simp [leftColour, rightColour]⟩) (.inr (0, 2))
    (by simp [pieceThickness, ladderLabel, rung, leftColour, rightColour])
  refine ⟨i, h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
  · simp [pieceTail, curl_node, ladderSource]
  · simp [pieceHead, curl_node, ladderTarget]
  · simp [pieceThickness, ladderLabel, rung, leftColour, rightColour]

/-- The lower rung runs from the right to the left, joining the thin strand to the other. -/
theorem curl_lower_rung (b : Bool) :
    ∃ i, ((curl b 1 one_pos).resolution fun _ => ⟨1, by simp [leftColour, rightColour]⟩).tail i =
        (3 / 2, 1 / 2) ∧
      ((curl b 1 one_pos).resolution fun _ => ⟨1, by simp [leftColour, rightColour]⟩).head i =
        (1 / 2, 1 / 2) := by
  obtain ⟨i, h1, h2, -⟩ := exists_segment (curl b 1 one_pos)
    (fun _ => ⟨1, by simp [leftColour, rightColour]⟩) (.inr (0, 4))
    (by simp [pieceThickness, ladderLabel, rung, leftColour, rightColour])
  refine ⟨i, h1.trans ?_, h2.trans ?_⟩
  · simp [pieceTail, curl_node, ladderSource]
  · simp [pieceHead, curl_node, ladderTarget]

theorem overlap_colours :
    ((overlap 1 2 one_pos two_pos).leftColour (0 : Fin 2) = 1 ∧
      (overlap 1 2 one_pos two_pos).rightColour (0 : Fin 2) = 2) ∧
    ((overlap 1 2 one_pos two_pos).leftColour (1 : Fin 2) = 2 ∧
      (overlap 1 2 one_pos two_pos).rightColour (1 : Fin 2) = 1) := by
  simp [leftColour, rightColour, leftStrand, rightStrand, DrawnDiagram.IsPositive, det2, intPoint,
    overlapTail, overlapHead]
  norm_num

/-- Where a strand of colour `1` meets one of colour `2` coming from the right, the lower rung
is at least `1`, and from the left at least `0`. -/
theorem overlap_rungs (r : (overlap 1 2 one_pos two_pos).State) :
    (overlap 1 2 one_pos two_pos).rung r (0 : Fin 2) = 1 + r (0 : Fin 2) ∧
      (overlap 1 2 one_pos two_pos).rung r (1 : Fin 2) = r (1 : Fin 2) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := overlap_colours
  exact ⟨by simp [rung, a, b], by simp [rung, c, d]⟩

/-- In the last ladder of colours `1` and `2` the left upright has the sum of the colours. -/
theorem overlap_top_middle (r : (overlap 1 2 one_pos two_pos).State)
    (h : (r (0 : Fin 2) : ℕ) = 1) :
    ∃ i, ((overlap 1 2 one_pos two_pos).resolution r).tail i = (1 / 2, 1 / 2) ∧
      ((overlap 1 2 one_pos two_pos).resolution r).head i = (1 / 2, 3 / 2) ∧
      ((overlap 1 2 one_pos two_pos).resolution r).thickness i = 3 := by
  obtain ⟨⟨a, b⟩, -⟩ := overlap_colours
  have hs := (overlap_rungs r).1
  obtain ⟨i, h1, h2, h3⟩ := exists_segment (overlap 1 2 one_pos two_pos) r (.inr ((0 : Fin 2), 2))
    (by simp [pieceThickness, ladderLabel, a, b, hs, h])
  refine ⟨i, h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
  · simp [pieceTail, node, ladderSource, ladderNode, ladderCentre, halfway, leftStrand,
      rightStrand, DrawnDiagram.IsPositive, det2, intPoint, overlapTail, overlapHead, Prod.ext_iff]
    norm_num
  · simp [pieceHead, node, ladderTarget, ladderNode, ladderCentre, halfway, leftStrand,
      rightStrand, DrawnDiagram.IsPositive, det2, intPoint, overlapTail, overlapHead, Prod.ext_iff]
    norm_num
  · simp [pieceThickness, ladderLabel, a, b, hs, h]

/-- For colours `1` at the left and `3` at the right the ladders start with a rung of thickness
`2`, the upper rung then being absent, and the colours leave exchanged. -/
theorem ladderLabel_one_three :
    ladderLabel 1 3 2 = ![1, 3, 3, 1, 2, 0, 1, 3] ∧ ladderLabel 1 3 3 = ![1, 3, 4, 0, 3, 1, 1, 3] :=
  ⟨rfl, rfl⟩

/-- A circle without crossings is its own resolution. -/
theorem circle_resolution (k : ℕ) (hk : 0 < k) (r : (circleDiagram k hk).State) :
    ((circleDiagram k hk).resolution r).numEdges = 3 ∧
      ∀ i, ((circleDiagram k hk).resolution r).thickness i = k := by
  refine ⟨?_, fun i => ?_⟩
  · rw [numEdges_eq_sum, Fintype.sum_sum_type]
    simp [pieceThickness, IsPlain, hk.ne']
  · have h : ∀ x, (circleDiagram k hk).pieceThickness r x = k := by
      rintro (e | ⟨c, -⟩)
      · simp [pieceThickness, IsPlain]
      · exact c.elim0
    exact h _

end ResolutionSanity

end GlFoam
