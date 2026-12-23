import Canon.Lemmas.Tangle.Coloured.Isotopy
import Canon.Lemmas.Tangle.ElementaryWords

/-!
# The colours admitted by the elementary tangles

The end points of the faces of parallel strands, of a crossing, of a cap and of a cup, and the
colours that these tangles admit: parallel strands admit the same colours on the two lines, a
crossing exchanges two colours, and the two end points of a cup or of a cap have one colour.
-/

open Set

namespace TangleB

variable {S : Type*}

/-! ### Parallel strands -/

/-- The end points of a face of parallel strands, from left to right. -/
theorem strands_faceEnds (w : List Bool) (top : Bool) :
    (strands w).faceEnds top = (List.finRange w.length).map fun i => (i, xor top (w.get i)) := by
  refine ((strands w).eq_faceEnds top ?_ ?_).symm
  · rintro ⟨i, b⟩
    rw [strands_isTopEnd]
    simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨j, rfl, rfl⟩
      cases top <;> cases w.get j <;> simp
    · intro h
      refine ⟨i, rfl, ?_⟩
      cases top <;> cases hb : b <;> cases hw : w.get i <;> simp_all
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange _).imp fun {i j} hij => ?_
    rw [strands_endPoint, strands_endPoint]
    have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    change (1 / 2 + ((i : ℕ) : ℝ)) < 1 / 2 + ((j : ℕ) : ℝ)
    linarith

/-- The colours along a line of parallel strands are the colours of the strands in order. -/
theorem strands_colWord_map_fst (w : List Bool) (col : Fin w.length → S) (top : Bool) :
    ((strands w).colWord col top).map Prod.fst = List.ofFn col := by
  unfold colWord
  rw [strands_faceEnds, List.map_map, List.map_map, List.ofFn_eq_map]
  rfl

/-- Parallel strands admit exactly the same colours on the two lines. -/
theorem admits_strands_iff [Nonempty S] (w : List Bool) {α β : List S} :
    (strands w).Admits α β ↔ α = β ∧ α.length = w.length := by
  rw [admits_iff_exists_colWord]
  constructor
  · rintro ⟨col, rfl, rfl⟩
    rw [strands_colWord_map_fst, strands_colWord_map_fst]
    exact ⟨rfl, List.length_ofFn⟩
  · rintro ⟨rfl, hl⟩
    refine ⟨fun i => α.get (i.cast hl.symm), ?_, ?_⟩ <;>
    · rw [strands_colWord_map_fst]
      refine List.ext_get (by rw [List.length_ofFn, hl]) fun n h₁ h₂ => ?_
      simp

/-! ### Crossings -/

/-- The end points of a crossing on the bottom line, from left to right. -/
theorem crossing_faceEnds_false (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).faceEnds false = [((0 : Fin 2), !up₀), ((1 : Fin 2), !up₁)] := by
  refine ((crossing pos up₀ up₁).eq_faceEnds false ?_ ?_).symm
  · rintro ⟨i, b⟩
    rw [crossing_isTopEnd]
    fin_cases i
    · cases b <;> cases up₀ <;> simp
    · cases b <;> cases up₁ <;> simp
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    rw [crossing_endPoint_zero, crossing_endPoint_one]
    cases up₀ <;> cases up₁ <;> norm_num

/-- The end points of a crossing on the top line, from left to right. -/
theorem crossing_faceEnds_true (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).faceEnds true = [((1 : Fin 2), up₁), ((0 : Fin 2), up₀)] := by
  refine ((crossing pos up₀ up₁).eq_faceEnds true ?_ ?_).symm
  · rintro ⟨i, b⟩
    rw [crossing_isTopEnd]
    fin_cases i
    · cases b <;> cases up₀ <;> simp
    · cases b <;> cases up₁ <;> simp
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    rw [crossing_endPoint_zero, crossing_endPoint_one]
    cases up₀ <;> cases up₁ <;> norm_num

/-- A crossing admits exactly two colours on the bottom line and the same two colours, exchanged,
on the top line. -/
theorem admits_crossing_iff (pos up₀ up₁ : Bool) {α β : List S} :
    (crossing pos up₀ up₁).Admits α β ↔ ∃ x y, α = [x, y] ∧ β = [y, x] := by
  constructor
  · intro h
    obtain ⟨col, rfl, rfl⟩ := h.exists_colWord
    refine ⟨col 0, col 1, ?_, ?_⟩
    · unfold colWord
      rw [crossing_faceEnds_false]
      rfl
    · unfold colWord
      rw [crossing_faceEnds_true]
      rfl
  · rintro ⟨x, y, rfl, rfl⟩
    have : Nonempty S := ⟨x⟩
    refine (admits_iff_exists_colWord _).2 ⟨![x, y], ?_, ?_⟩
    · unfold colWord
      rw [crossing_faceEnds_false]
      rfl
    · unfold colWord
      rw [crossing_faceEnds_true]
      rfl

/-! ### The cap and the cup -/

/-- The end points of a cap on the bottom line, from left to right. -/
theorem cap_faceEnds_false (rightward : Bool) :
    (cap rightward).faceEnds false = [((0 : Fin 1), !rightward), ((0 : Fin 1), rightward)] := by
  refine ((cap rightward).eq_faceEnds false ?_ ?_).symm
  · rintro ⟨i, b⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp only [cap_not_isTopEnd, Bool.false_eq_true, iff_true]
    cases b <;> cases rightward <;> simp
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    rw [cap_endPoint, cap_endPoint]
    cases rightward <;> norm_num

/-- A cap has no end point on the top line. -/
theorem cap_faceEnds_true (rightward : Bool) : (cap rightward).faceEnds true = [] := by
  refine ((cap rightward).eq_faceEnds true ?_ List.Pairwise.nil).symm
  intro e
  simp [cap_not_isTopEnd]

/-- The end points of a cup on the top line, from left to right. -/
theorem cup_faceEnds_true (rightward : Bool) :
    (cup rightward).faceEnds true = [((0 : Fin 1), !rightward), ((0 : Fin 1), rightward)] := by
  refine ((cup rightward).eq_faceEnds true ?_ ?_).symm
  · rintro ⟨i, b⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp only [cup_isTopEnd, iff_true]
    cases b <;> cases rightward <;> simp
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    rw [cup_endPoint, cup_endPoint]
    cases rightward <;> norm_num

/-- A cup has no end point on the bottom line. -/
theorem cup_faceEnds_false (rightward : Bool) : (cup rightward).faceEnds false = [] := by
  refine ((cup rightward).eq_faceEnds false ?_ List.Pairwise.nil).symm
  intro e
  simp [cup_isTopEnd]

/-- A cap admits exactly one colour, twice, on the bottom line. -/
theorem admits_cap_iff (rightward : Bool) {α β : List S} :
    (cap rightward).Admits α β ↔ ∃ x, α = [x, x] ∧ β = [] := by
  constructor
  · intro h
    obtain ⟨col, rfl, rfl⟩ := h.exists_colWord
    refine ⟨col 0, ?_, ?_⟩
    · unfold colWord
      rw [cap_faceEnds_false]
      rfl
    · unfold colWord
      rw [cap_faceEnds_true]
      rfl
  · rintro ⟨x, rfl, rfl⟩
    have : Nonempty S := ⟨x⟩
    refine (admits_iff_exists_colWord _).2 ⟨fun _ => x, ?_, ?_⟩
    · unfold colWord
      rw [cap_faceEnds_false]
      rfl
    · unfold colWord
      rw [cap_faceEnds_true]
      rfl

/-- A cup admits exactly one colour, twice, on the top line. -/
theorem admits_cup_iff (rightward : Bool) {α β : List S} :
    (cup rightward).Admits α β ↔ ∃ x, α = [] ∧ β = [x, x] := by
  constructor
  · intro h
    obtain ⟨col, rfl, rfl⟩ := h.exists_colWord
    refine ⟨col 0, ?_, ?_⟩
    · unfold colWord
      rw [cup_faceEnds_false]
      rfl
    · unfold colWord
      rw [cup_faceEnds_true]
      rfl
  · rintro ⟨x, rfl, rfl⟩
    have : Nonempty S := ⟨x⟩
    refine (admits_iff_exists_colWord _).2 ⟨fun _ => x, ?_, ?_⟩
    · unfold colWord
      rw [cup_faceEnds_false]
      rfl
    · unfold colWord
      rw [cup_faceEnds_true]
      rfl

end TangleB
