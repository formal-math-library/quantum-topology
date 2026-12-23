/-
Lemmas on the words of signs of the elementary tangle diagrams and of the diagrams of vertical
strands: the numbers of components and the words on the two boundary lines.
-/
import Canon.Tangle.ElementaryDiagram
import Canon.Lemmas.Tangle.ElementaryDiagram

/-!
# Words of signs of the elementary tangle diagrams

For a tangle between vertical strands the words of signs on the two boundary lines are those of
the middle piece with the letters of the strands on both sides. This file reads them off for the
diagrams `X^±_{k,n}`, `U_{k,n}` and `V_{k,n}` and for a tangle with the box and the oriented
image of vertical strands, together with the numbers of components and general position.
-/

open Set

namespace TangleB

variable {a c k n : ℕ} {T : TangleB a c}

/-- The diagrams `X^±_{k,n}` have `n` arcs and no closed component. The two strands that cross
change places: the words of signs on the two lines agree outside the places `k` and `k + 1`,
where their letters are exchanged. The diagram is in generic position. -/
theorem IsXDiagram.words {pos : Bool} (h : IsXDiagram pos k n T) :
    ∃ (l r : List Bool) (x y : Bool), l.length + 1 = k ∧ l.length + 2 + r.length = n ∧
      a = n ∧ c = 0 ∧ T.topWord = l ++ [x, y] ++ r ∧ T.botWord = l ++ [y, x] ++ r ∧
      T.HasGenericProjection := by
  obtain ⟨l, r, up₀, up₁, hk, hn, h⟩ := h
  obtain ⟨ha, hc, ht, hb, -, -, hg⟩ := between_strands_invariants l r _ rfl h.1 h.2.1 h.2.2
  rw [crossing_topWord] at ht
  rw [crossing_botWord] at hb
  exact ⟨l, r, !up₁, !up₀, hk, hn, by omega, hc, ht, hb,
    hg (hasGenericProjection_crossing_directed pos up₀ up₁)⟩

/-- The diagrams `U_{k,n}` have `n - 1` arcs and no closed component. The word of signs on the
top line is the word on the bottom line with two opposite letters put in at the places `k` and
`k + 1`. -/
theorem IsUDiagram.words (h : IsUDiagram k n T) :
    ∃ (l r : List Bool) (d : Bool), l.length + 1 = k ∧ l.length + 2 + r.length = n ∧
      a + 1 = n ∧ c = 0 ∧ T.topWord = l ++ [d, !d] ++ r ∧ T.botWord = l ++ r := by
  obtain ⟨l, r, d, hk, hn, h⟩ := h
  obtain ⟨ha, hc, ht, hb, -⟩ := between_strands_invariants l r _ rfl h.1 h.2.1 h.2.2
  rw [cup_topWord] at ht
  rw [cup_botWord, List.append_nil] at hb
  exact ⟨l, r, d, hk, hn, by omega, hc, ht, hb⟩

/-- The diagrams `V_{k,n}` have `n - 1` arcs and no closed component. The word of signs on the
bottom line is the word on the top line with two opposite letters put in at the places `k` and
`k + 1`. -/
theorem IsVDiagram.words (h : IsVDiagram k n T) :
    ∃ (l r : List Bool) (d : Bool), l.length + 1 = k ∧ l.length + 2 + r.length = n ∧
      a + 1 = n ∧ c = 0 ∧ T.botWord = l ++ [d, !d] ++ r ∧ T.topWord = l ++ r := by
  obtain ⟨l, r, d, hk, hn, h⟩ := h
  obtain ⟨ha, hc, ht, hb, -⟩ := between_strands_invariants l r _ rfl h.1 h.2.1 h.2.2
  rw [cap_topWord, List.append_nil] at ht
  rw [cap_botWord] at hb
  exact ⟨l, r, !d, hk, hn, by omega, hc, by rw [hb, Bool.not_not], ht⟩

/-- A tangle with the box and the oriented image of the vertical strands of a word `l` has one
arc for each letter and no closed component; both its words of signs are `l`, its diagram has no
crossing and it is in generic position. -/
theorem words_of_orientedCarrier_eq_strands {l : List Bool} (hw : T.width = l.length)
    (hh : T.height = 1) (ho : T.orientedCarrier = (strands l).orientedCarrier) :
    a = l.length ∧ c = 0 ∧ T.topWord = l ∧ T.botWord = l ∧ T.crossings = ∅ ∧
      T.HasGenericProjection := by
  have hl : l ≠ [] := by
    rintro rfl
    have := T.width_pos
    rw [hw] at this
    simp at this
  have hw' : T.width = (strands l).width := by rw [hw, strands_width_of_ne_nil hl]
  have hcar : T.carrier = (strands l).carrier := by
    rw [← image_fst_orientedCarrier, ← image_fst_orientedCarrier, ho]
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_carrier_eq hw' hh hcar
  have hrep : T.IsReparam (strands l) := isReparam_of_orientedCarrier_eq hw' hh ho
  exact ⟨rfl, rfl, hrep.topWord_eq.trans (strands_topWord l),
    hrep.botWord_eq.trans (strands_botWord l),
    (crossings_eq_of_orientedCarrier_eq ho).trans (crossings_strands_eq_empty l),
    (hasGenericProjection_congr_orientedCarrier ho).2 (hasGenericProjection_strands l)⟩

end TangleB
