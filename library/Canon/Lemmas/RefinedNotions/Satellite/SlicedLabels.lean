/-
Labels on the lines of a planar word, read on the sliced diagram that it draws.
-/
import Canon.Lemmas.Diagram.BottomWords
import Canon.Lemmas.FoamCategories.Sl2.SmoothedConstant
import Canon.Lemmas.RefinedNotions.Satellite.WordLabels

/-!
# The sliced diagram of a planar word

The pieces of a planar word are the rows of a sliced diagram, from the last one down.  Labels on the
lines that are constant along the pieces are constant along the strands of the rows.

## Main definitions

* `RefinedNotions.slicedWord`: the sliced diagram.

## Main results

* `RefinedNotions.isWordLabelling_iff`: labels on its lines.
-/

open BarNatan FoamCat Diagram Diagram.Sliced

namespace RefinedNotions

variable {S : Type*}

/-! ### The arcs of a piece -/

/-- Labels are constant along flat arcs when they are constant along its strands. -/
theorem isConstant_flatArcs_iff {a b : ℕ} (D : TemperleyLiebB.Diagram a b) (x y : ℕ → S)
    (φ : Fin 0 → Fin 4 → S) : IsConstant (flatArcs D) x y φ ↔
      ∀ z, Sum.elim (fun i : Fin a => x i) (fun j : Fin b => y j) (D.1 z) =
        Sum.elim (fun i : Fin a => x i) (fun j : Fin b => y j) z := by
  have key : ∀ z, arcLabel a b x y φ (Sum.inl (boundaryEquiv a b z)) =
      Sum.elim (fun i : Fin a => x i) (fun j : Fin b => y j) z := by
    rintro (i | j)
    · exact if_pos i.isLt
    · have h : ((boundaryEquiv a b (Sum.inr j) : Fin (a + b)) : ℕ) = a + (b - 1 - j) := by
        simp [boundaryEquiv, Fin.val_rev]
        omega
      have := j.isLt
      show edgeLabel a b x y _ = _
      rw [h, edgeLabel, if_neg (by omega)]
      exact congrArg y (by omega)
  have hp : ∀ z, (flatArcs D).pair (Sum.inl (boundaryEquiv a b z)) =
      Sum.inl (boundaryEquiv a b (D.1 z)) := fun z => by
    show Sum.inl (boundaryEquiv a b (D.1 ((boundaryEquiv a b).symm (boundaryEquiv a b z)))) = _
    rw [Equiv.symm_apply_apply]
  constructor
  · intro h z
    rw [← key, ← key, ← hp]
    exact h _
  · rintro h (q | ⟨i, -⟩)
    · obtain ⟨z, rfl⟩ := (boundaryEquiv a b).surjective q
      rw [hp, key, key, h]
    · exact i.elim0

/-- Labels along a cap. -/
theorem constant_capAt_iff {n i : ℕ} (h : i ≤ n) (x y : ℕ → S) :
    (∀ z, Sum.elim (fun i : Fin (n + 2) => x i) (fun j : Fin n => y j)
        ((TemperleyLiebB.Diagram.capAt i h).1 z) =
      Sum.elim (fun i : Fin (n + 2) => x i) (fun j : Fin n => y j) z) ↔
      (∀ a < i, x a = y a) ∧ (∀ b < n - i, x (i + 2 + b) = y (i + b)) ∧ x i = x (i + 1) := by
  show (∀ z, Sum.elim _ _ (TemperleyLiebB.capAtPartner i h z) = _) ↔ _
  constructor
  · intro H
    refine ⟨fun a ha => ?_, fun b hb => ?_, ?_⟩
    · have := H (Sum.inr ⟨a, by omega⟩)
      rw [TemperleyLiebB.capAtPartner_inr] at this
      simpa [TemperleyLiebB.skipTwo_val, ha] using this
    · have := H (Sum.inr ⟨i + b, by omega⟩)
      rw [TemperleyLiebB.capAtPartner_inr] at this
      simpa [TemperleyLiebB.skipTwo_val, Nat.add_right_comm] using this
    · have := H (Sum.inl ⟨i, by omega⟩)
      rw [TemperleyLiebB.capAtPartner_inl_left] at this
      exact this.symm
  · rintro ⟨h1, h2, h3⟩
    have hs : ∀ j : Fin n, x (TemperleyLiebB.skipTwo i j : ℕ) = y j := fun j => by
      rw [TemperleyLiebB.skipTwo_val]
      split_ifs with hj
      · exact h1 j hj
      · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (not_lt.1 hj)
        rw [hb, show i + b + 2 = i + 2 + b by omega]
        exact h2 b (by have := j.isLt; omega)
    rintro (k | j)
    · rcases TemperleyLiebB.eq_or_eq_or_exists_skipTwo h k with rfl | rfl | ⟨j, rfl⟩
      · rw [TemperleyLiebB.capAtPartner_inl_left]
        exact h3.symm
      · rw [TemperleyLiebB.capAtPartner_inl_right]
        exact h3
      · rw [TemperleyLiebB.capAtPartner_inl_skipTwo]
        exact (hs j).symm
    · rw [TemperleyLiebB.capAtPartner_inr]
      exact hs j

/-- Labels are constant along a reflected diagram when they are constant along the diagram. -/
theorem constant_flip_iff {a b : ℕ} (D : TemperleyLiebB.Diagram a b) (x y : ℕ → S) :
    (∀ z, Sum.elim (fun i : Fin b => y i) (fun j : Fin a => x j) (D.flip.1 z) =
      Sum.elim (fun i : Fin b => y i) (fun j : Fin a => x j) z) ↔
      ∀ z, Sum.elim (fun i : Fin a => x i) (fun j : Fin b => y j) (D.1 z) =
        Sum.elim (fun i : Fin a => x i) (fun j : Fin b => y j) z := by
  have h : ∀ z, Sum.elim (fun i : Fin b => y i) (fun j : Fin a => x j) (Sum.swap z) =
      Sum.elim (fun i : Fin a => x i) (fun j : Fin b => y j) z := by
    rintro (i | j) <;> rfl
  constructor
  · intro H z
    have h1 := H (Sum.swap z)
    have h2 : D.flip.1 (Sum.swap z) = Sum.swap (D.1 z) := by
      show Sum.swap (D.1 (Sum.swap (Sum.swap z))) = _
      rw [Sum.swap_swap]
    rwa [h2, h, h] at h1
  · intro H z
    obtain ⟨z, rfl⟩ : ∃ u, z = Sum.swap u := ⟨Sum.swap z, (Sum.swap_swap z).symm⟩
    show Sum.elim _ _ (Sum.swap (D.1 (Sum.swap (Sum.swap z)))) = _
    rw [Sum.swap_swap, h, h, H]

/-- Labels around a crossing. -/
theorem isConstant_crossingArcs_iff {n i : ℕ} (h : i + 1 < n) (x y : ℕ → S)
    (φ : Fin 1 → Fin 4 → S) : IsConstant (crossingArcs (n := n) i h) x y φ ↔
      (∀ a < i, x a = y a) ∧ (∀ b < n - i - 2, x (i + 2 + b) = y (i + 2 + b)) ∧
        ∀ d, φ 0 d = ![x i, x (i + 1), y (i + 1), y i] d := by
  have r0 : edgeLabel n n x y i = x i := if_pos (by omega)
  have r1 : edgeLabel n n x y (i + 1) = x (i + 1) := if_pos h
  have r2 : edgeLabel n n x y (n + n - 2 - i) = y (i + 1) := by
    rw [edgeLabel, if_neg (by omega)]
    exact congrArg y (by omega)
  have r3 : edgeLabel n n x y (n + n - 1 - i) = y i := by
    rw [edgeLabel, if_neg (by omega)]
    exact congrArg y (by omega)
  constructor
  · intro H
    have hs : ∀ a, a < n → a ≠ i → a ≠ i + 1 → x a = y a := fun a ha h0 h1 => by
      have := H (Sum.inl ⟨a, by omega⟩)
      have hp : (crossingArcs (n := n) i h).pair (Sum.inl ⟨a, by omega⟩) =
          Sum.inl (Fin.rev ⟨a, by omega⟩) := by
        show crossingPair i h (Sum.inl ⟨a, by omega⟩) = _
        simp only [crossingPair]
        rw [if_neg h0, if_neg h1, if_neg (by omega), if_neg (by omega)]
      rw [hp] at this
      have e1 : arcLabel n n x y φ (Sum.inl ⟨a, by omega⟩) = x a := if_pos ha
      have e2 : arcLabel n n x y φ (Sum.inl (Fin.rev ⟨a, by omega⟩)) = y a := by
        show edgeLabel n n x y _ = _
        rw [Fin.val_rev, edgeLabel, if_neg (by simp; omega)]
        exact congrArg y (by simp; omega)
      rw [e1, e2] at this
      exact this.symm
    refine ⟨fun a ha => hs a (by omega) (by omega) (by omega),
      fun b hb => hs _ (by omega) (by omega) (by omega), fun d => ?_⟩
    have := H (Sum.inr ⟨0, d⟩)
    fin_cases d
    · exact this.symm.trans r0
    · exact this.symm.trans r1
    · exact this.symm.trans r2
    · exact this.symm.trans r3
  · rintro ⟨h1, h2, h3⟩
    have hs : ∀ a, a < n → a ≠ i → a ≠ i + 1 → x a = y a := fun a ha h0 h0' => by
      rcases lt_or_ge a i with hq | hq
      · exact h1 a hq
      · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show i + 2 ≤ a by omega)
        exact h2 b (by omega)
    rintro (q | ⟨c, d⟩)
    · show arcLabel n n x y φ (crossingPair i h (Sum.inl q)) = edgeLabel n n x y q
      simp only [crossingPair]
      split_ifs with h4 h5 h6 h7
      · rw [h4, r0]
        exact h3 0
      · rw [h5, r1]
        exact h3 1
      · rw [h6, r2]
        exact h3 2
      · rw [h7, r3]
        exact h3 3
      · show edgeLabel n n x y q.rev = _
        rw [Fin.val_rev]
        have hq := q.isLt
        rcases lt_or_ge (q : ℕ) n with h8 | h8
        · rw [edgeLabel, if_neg (by omega), edgeLabel, if_pos h8, hs q h8 h4 h5]
          exact congrArg y (by omega)
        · rw [edgeLabel, if_pos (by omega), edgeLabel, if_neg (by omega),
            hs _ (by omega) (by omega) (by omega)]
          exact congrArg y (by omega)
    · obtain rfl : c = 0 := Subsingleton.elim _ _
      refine Eq.trans ?_ (h3 d).symm
      fin_cases d
      · exact r0
      · exact r1
      · exact r2
      · exact r3

/-! ### The rows -/

/-- The row of a piece among `n` strands: vertical strands beside a minimum for a cup, a maximum for
a cap, and the crossing whose strand from the bottom left is above when it is so in the piece. -/
def pieceRow (n : ℕ) : PlanarPiece → List Elementary
  | .cup i => pad i (n - i) [.min]
  | .cap i => pad i (n - i - 2) [.max]
  | .cross i o => pad i (n - i - 2) [if o then .crossPos else .crossNeg]

/-- **The sliced diagram of a planar word** with `n` strands below: the rows of its pieces from the
last one down. -/
def slicedWord : ℕ → List PlanarPiece → List (List Elementary)
  | _, [] => []
  | n, p :: w => slicedWord (p.after n) w ++ [pieceRow n p]

variable {F : ℕ → ℕ → S} {n : ℕ} {w : List PlanarPiece}

theorem length_slicedWord : ∀ (n : ℕ) (w : List PlanarPiece), (slicedWord n w).length = w.length
  | _, [] => rfl
  | n, p :: w => by simp [slicedWord, length_slicedWord]

theorem ends_strands (n : ℕ) (s : Bool) : simpleEnds (List.replicate n Elementary.id) s = n := by
  simp [simpleEnds, Elementary.ends]

theorem ends_pad (i q : ℕ) (e : Elementary) (s : Bool) :
    simpleEnds (pad i q [e]) s = i + e.ends s + q := by
  simp [pad, simpleEnds, Elementary.ends, ← Nat.add_assoc]

/-- The ends of the row of a piece. -/
theorem ends_pieceRow : ∀ (p : PlanarPiece), p.place + p.ins ≤ n →
    simpleEnds (pieceRow n p) false = n ∧ simpleEnds (pieceRow n p) true = p.after n
  | .cup i, h => by
    have h' : i + 0 ≤ n := h
    simp only [pieceRow, ends_pad, Elementary.ends, PlanarPiece.after]
    omega
  | .cap i, h => by
    have h' : i + 2 ≤ n := h
    simp only [pieceRow, ends_pad, Elementary.ends, PlanarPiece.after]
    omega
  | .cross i o, h => by
    have h' : i + 2 ≤ n := h
    cases o <;> simp only [pieceRow, ends_pad, Elementary.ends, PlanarPiece.after] <;>
      simp only [Bool.false_eq_true, if_true, if_false] <;> omega

/-- The sliced diagram is one. -/
theorem isSliced_slicedWord : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w →
    IsSliced (slicedWord n w) n (wordAfter n w)
  | _, [], _ => rfl
  | _, p :: _, h => isSliced_append_singleton (isSliced_slicedWord h.2) (ends_pieceRow p h.1).2 _
      (ends_pieceRow p h.1).1

/-- The ends of the rows are the points of the lines. -/
theorem simpleEnds_slicedWord : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w → ∀ {j : ℕ},
    j < w.length → simpleEnds (layer (slicedWord n w) j) true = lineWidth n w j
  | n, p :: w, h, j, hj => by
    rw [lineWidth, if_neg (by have : j < w.length + 1 := hj; omega)]
    have hl := length_slicedWord (p.after n) w
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [← simpleEnds_slicedWord h.2 hj]
      refine congrArg (simpleEnds · true) ?_
      simp only [slicedWord, layer, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    · rw [lineWidth_length, ← (ends_pieceRow p h.1).2]
      refine congrArg (simpleEnds · true) ?_
      simp only [slicedWord, layer, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]
      rfl

/-- The crossings of a row. -/
theorem countP_pieceRow (n : ℕ) : ∀ p : PlanarPiece,
    (pieceRow n p).countP Elementary.isCross = p.crossings
  | .cup i => by simp [pieceRow, pad, List.countP_replicate, Elementary.isCross,
      PlanarPiece.crossings]
  | .cap i => by simp [pieceRow, pad, List.countP_replicate, Elementary.isCross,
      PlanarPiece.crossings]
  | .cross i o => by
    cases o <;> simp [pieceRow, pad, List.countP_cons, List.countP_replicate, Elementary.isCross,
      PlanarPiece.crossings]

/-- The crossings of the sliced diagram. -/
theorem sum_countP_slicedWord : ∀ (n : ℕ) (w : List PlanarPiece),
    ((slicedWord n w).map fun s => s.countP Elementary.isCross).sum = wordCrossings w
  | _, [] => rfl
  | n, p :: w => by
    rw [slicedWord, List.map_append, List.sum_append, sum_countP_slicedWord, List.map_singleton,
      List.sum_singleton, countP_pieceRow, Nat.add_comm]
    rfl

/-- The label at an end of a row. -/
def endLabel (F : ℕ → ℕ → S) (g : ℕ × Bool × ℕ) : S := F (linePoint g).1 (linePoint g).2

section Row

variable {V : List (List Elementary)} {L i q : ℕ} {e : Elementary}

/-- A strand on the left of the piece of a row. -/
theorem exit_left (hrow : V[L]? = some (pad i q [e])) (s : Bool) {a : ℕ} (ha : a < i) :
    Sliced.exit V (L, s, a) = (L, !s, a) ∧ isCrossEnd V (L, s, a) = false := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt ha
  have h : V[L]? = some (List.replicate a .id ++
      Elementary.id :: (List.replicate k .id ++ [e] ++ List.replicate q .id)) := by
    rw [hrow, pad, Nat.add_assoc, List.replicate_add, List.replicate_succ]
    simp
  have h1 := exit_eq V L _ _ _ h s 0 Nat.one_pos
  have h2 := isCrossEnd_of_piece h s Nat.one_pos
  simp only [ends_strands, Nat.add_zero, Elementary.through] at h1 h2
  exact ⟨h1, h2⟩

/-- A strand on the right of the piece of a row. -/
theorem exit_right (hrow : V[L]? = some (pad i q [e])) (s : Bool) {b : ℕ} (hb : b < q) :
    Sliced.exit V (L, s, i + e.ends s + b) = (L, !s, i + e.ends (!s) + b) ∧
      isCrossEnd V (L, s, i + e.ends s + b) = false := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hb
  have h : V[L]? = some ((List.replicate i .id ++ e :: List.replicate b .id) ++
      Elementary.id :: List.replicate k .id) := by
    rw [hrow, pad, Nat.add_assoc b, List.replicate_add, List.replicate_succ]
    simp
  have h1 := exit_eq V L _ _ _ h s 0 Nat.one_pos
  have h2 := isCrossEnd_of_piece h s Nat.one_pos
  have h3 : ∀ s, simpleEnds (List.replicate i .id ++ e :: List.replicate b .id) s =
      i + e.ends s + b := fun s => by
    rw [simpleEnds_append_cons, ends_strands, ends_strands]
  simp only [h3, Nat.add_zero, Elementary.through] at h1 h2
  exact ⟨h1, h2⟩

/-- The strands of the piece of a row. -/
theorem exit_piece (hrow : V[L]? = some (pad i q [e])) (s : Bool) {l : ℕ} (hl : l < e.ends s) :
    Sliced.exit V (L, s, i + l) = (L, (e.through (s, l)).1, i + (e.through (s, l)).2) ∧
      isCrossEnd V (L, s, i + l) = e.isCross := by
  have h : V[L]? = some (List.replicate i .id ++ e :: List.replicate q .id) := by
    rw [hrow, pad]
    simp
  have h1 := exit_eq V L _ _ _ h s l hl
  have h2 := isCrossEnd_of_piece h s hl
  simp only [ends_strands] at h1 h2
  exact ⟨h1, h2⟩

/-- **Labels that are constant along the strands of a row.** -/
theorem exit_iff (hrow : V[L]? = some (pad i q [e])) :
    (∀ s a, IsEnd V (L, s, a) → isCrossEnd V (L, s, a) = false →
      endLabel F (Sliced.exit V (L, s, a)) = endLabel F (L, s, a)) ↔
      (∀ a < i, F (L + 1) a = F L a) ∧
      (∀ b < q, F (L + 1) (i + e.ends false + b) = F L (i + e.ends true + b)) ∧
      (e.isCross = false → ∀ s, ∀ l < e.ends s,
        endLabel F (L, (e.through (s, l)).1, i + (e.through (s, l)).2) =
          endLabel F (L, s, i + l)) := by
  have hend : ∀ s a, IsEnd V (L, s, a) ↔ a < i + e.ends s + q := fun s a => by
    show a < simpleEnds (layer V L) s ↔ _
    rw [layer_eq_of_getElem? hrow, ends_pad]
  constructor
  · intro H
    refine ⟨fun a ha => ?_, fun b hb => ?_, fun he s l hl => ?_⟩
    · have h1 := H true a ((hend _ _).2 (by omega)) (exit_left hrow true ha).2
      rwa [(exit_left hrow true ha).1] at h1
    · have h1 := H true _ ((hend _ _).2 (by omega)) (exit_right hrow true hb).2
      rwa [(exit_right hrow true hb).1] at h1
    · have h1 := H s _ ((hend _ _).2 (by omega)) ((exit_piece hrow s hl).2.trans he)
      rwa [(exit_piece hrow s hl).1] at h1
  · rintro ⟨h1, h2, h3⟩ s a ha hc
    rw [hend] at ha
    rcases lt_or_ge a i with h4 | h4
    · rw [(exit_left hrow s h4).1]
      cases s
      · exact (h1 a h4).symm
      · exact h1 a h4
    · rcases lt_or_ge a (i + e.ends s) with h5 | h5
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h4
        have hl : l < e.ends s := by omega
        rw [(exit_piece hrow s hl).1]
        exact h3 ((exit_piece hrow s hl).2.symm.trans hc) s l hl
      · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h5
        have hb : b < q := by omega
        rw [(exit_right hrow s hb).1]
        cases s
        · exact (h2 b hb).symm
        · exact h2 b hb

/-- The ends of the crossing of a row among those of all crossings. -/
theorem getD_dartEnds (hrow : V[L]? = some (pad i q [e])) (he : e.isCross = true) {N : ℕ}
    (hN : ((V.take L).map fun s => s.countP Elementary.isCross).sum = N) (d : Fin 4) :
    (dartEnds V).getD (4 * N + d) (0, false, 0) =
      ![(L, false, i), (L, false, i + 1), (L, true, i + 1), (L, true, i)] d := by
  have h : V[L]? = some (List.replicate i .id ++ e :: List.replicate q .id) := by
    rw [hrow, pad]
    simp
  obtain ⟨L₁, L₂, hd, hlen, -⟩ := exists_dartEnds_eq V L _ _ _ h he
  have hc : crossingsBefore V L (List.replicate i .id) = N := by
    rw [crossingsBefore, hN]
    simp [List.countP_replicate, Elementary.isCross]
  rw [hc] at hlen
  simp only [ends_strands] at hd
  rw [hd, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
    Nat.add_sub_cancel_left]
  cases e <;> simp [Elementary.isCross] at he <;> fin_cases d <;>
    simp [pieceEnds, Elementary.ends, List.range_succ]

/-- **Labels that are constant along the arcs of a piece** are constant along its row, and at a
crossing they are the labels of its four ends. -/
theorem isConstant_pieceArcs_iff {N : ℕ} (p : PlanarPiece) (h : p.place + p.ins ≤ n)
    (hrow : V[L]? = some (pieceRow n p))
    (hN : ((V.take L).map fun s => s.countP Elementary.isCross).sum = N)
    (φ : Fin p.crossings → Fin 4 → S) :
    IsConstant (pieceArcs p h) (F (L + 1)) (F L) φ ↔
      (∀ s a, IsEnd V (L, s, a) → isCrossEnd V (L, s, a) = false →
        endLabel F (Sliced.exit V (L, s, a)) = endLabel F (L, s, a)) ∧
      ∀ c (d : Fin 4), φ c d = endLabel F ((dartEnds V).getD (4 * N + d) (0, false, 0)) := by
  match p, h with
  | .cup i, h =>
    have h0 : ∀ c (d : Fin 4), φ c d = endLabel F ((dartEnds V).getD (4 * N + d) (0, false, 0)) :=
      fun c => c.elim0
    rw [exit_iff hrow, and_iff_left h0]
    refine (isConstant_flatArcs_iff _ _ _ _).trans ((constant_flip_iff _ _ _).trans
      ((constant_capAt_iff h _ _).trans (and_congr ⟨fun H a ha => (H a ha).symm,
        fun H a ha => (H a ha).symm⟩ (and_congr ⟨fun H b hb => (H b hb).symm,
          fun H b hb => (H b hb).symm⟩ ⟨fun H _ s l hl => ?_,
            fun H => H rfl true 1 Nat.one_lt_two⟩))))
    cases s
    · exact absurd hl (Nat.not_lt_zero l)
    · have hl' : l < 2 := hl
      interval_cases l
      · exact H.symm
      · exact H
  | .cap i, h =>
    have h0 : ∀ c (d : Fin 4), φ c d = endLabel F ((dartEnds V).getD (4 * N + d) (0, false, 0)) :=
      fun c => c.elim0
    rw [exit_iff hrow, and_iff_left h0]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by
      have h' : i + 2 ≤ n := h
      omega⟩
    refine (isConstant_flatArcs_iff _ _ _ _).trans
      ((constant_capAt_iff (n := m) (i := i) (by have h' : i + 2 ≤ m + 2 := h; omega) _ _).trans
        (and_congr Iff.rfl (and_congr ?_ ⟨fun H _ s l hl => ?_,
          fun H => H rfl false 1 Nat.one_lt_two⟩)))
    · rw [show m + 2 - i - 2 = m - i by omega]
      rfl
    · cases s
      · have hl' : l < 2 := hl
        interval_cases l
        · exact H.symm
        · exact H
      · exact absurd hl (Nat.not_lt_zero l)
  | .cross i o, h =>
    have he : (if o then Elementary.crossPos else Elementary.crossNeg).isCross = true := by
      cases o <;> rfl
    have h2 : ∀ s, (if o then Elementary.crossPos else Elementary.crossNeg).ends s = 2 := by
      cases o <;> intro s <;> rfl
    have h0 : ∀ d : Fin 4, endLabel F ((dartEnds V).getD (4 * N + d) (0, false, 0)) =
        ![F (L + 1) i, F (L + 1) (i + 1), F L (i + 1), F L i] d := fun d => by
      rw [getD_dartEnds hrow he hN]
      fin_cases d <;> rfl
    rw [exit_iff hrow, h2, h2]
    refine (isConstant_crossingArcs_iff h _ _ _).trans ⟨fun H => ⟨⟨H.1, H.2.1, fun he' =>
      absurd (he.symm.trans he') Bool.noConfusion⟩, fun c d => ?_⟩, fun H => ⟨H.1.1, H.1.2.1,
        fun d => (H.2 (0 : Fin 1) d).trans (h0 d)⟩⟩
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
    exact (H.2.2 d).trans (h0 d).symm

end Row

/-- The row of the lowest piece of a word, in a longer sliced diagram. -/
theorem slicedWord_cons {p : PlanarPiece} {V R : List (List Elementary)}
    (hV : V = slicedWord n (p :: w) ++ R) :
    V = slicedWord (p.after n) w ++ (pieceRow n p :: R) ∧ V[w.length]? = some (pieceRow n p) ∧
      ((V.take w.length).map fun s => s.countP Elementary.isCross).sum = wordCrossings w := by
  have hl := length_slicedWord (p.after n) w
  have h : V = slicedWord (p.after n) w ++ (pieceRow n p :: R) := by
    rw [hV, slicedWord, List.append_assoc]
    rfl
  refine ⟨h, ?_, ?_⟩
  · rw [h, List.getElem?_append_right (by omega), hl, Nat.sub_self]
    rfl
  · rw [h, List.take_left' hl, sum_countP_slicedWord]

/-- A piece has one crossing or none. -/
theorem crossings_le_one : ∀ p : PlanarPiece, p.crossings ≤ 1
  | .cup _ => Nat.zero_le 1
  | .cap _ => Nat.zero_le 1
  | .cross _ _ => le_rfl

/-- Labels on the lines of a word, in a longer sliced diagram. -/
theorem isWordLabelling_iff_of_eq_append : ∀ {n : ℕ} {w : List PlanarPiece} (h : Fits n w)
    (φ : Fin (wordCrossings w) → Fin 4 → S) {V R : List (List Elementary)},
    V = slicedWord n w ++ R → (IsWordLabelling F n w h φ ↔
      (∀ g, g.1 < w.length → IsEnd V g → isCrossEnd V g = false →
        endLabel F (Sliced.exit V g) = endLabel F g) ∧
      ∀ c (d : Fin 4), φ c d = endLabel F ((dartEnds V).getD
        (4 * (wordCrossings w - 1 - c) + d) (0, false, 0)))
  | _, [], _, _, _, _, _ =>
    ⟨fun _ => ⟨fun _ hg => absurd hg (Nat.not_lt_zero _), fun c => c.elim0⟩, fun _ => trivial⟩
  | n, p :: w, h, φ, V, R, hV => by
    obtain ⟨hV', hrow, hN⟩ := slicedWord_cons hV
    have h1 := isConstant_pieceArcs_iff (F := F) p h.1 hrow hN
      fun c => φ (Fin.castAdd (wordCrossings w) c)
    have h2 := isWordLabelling_iff_of_eq_append h.2
      (fun c => φ (Fin.natAdd p.crossings c)) hV'
    have hc := crossings_le_one p
    have e1 : ∀ c : Fin p.crossings, wordCrossings (p :: w) - 1 -
        (Fin.castAdd (wordCrossings w) c : ℕ) = wordCrossings w := fun c => by
      have := c.isLt
      rw [wordCrossings_cons, Fin.val_castAdd]
      omega
    have e2 : ∀ c : Fin (wordCrossings w), wordCrossings (p :: w) - 1 -
        (Fin.natAdd p.crossings c : ℕ) = wordCrossings w - 1 - c := fun c => by
      rw [wordCrossings_cons, Fin.val_natAdd]
      omega
    rw [IsWordLabelling, h1, h2]
    constructor
    · rintro ⟨⟨a1, a2⟩, b1, b2⟩
      refine ⟨fun ⟨j, s, a⟩ hg => ?_, fun c d => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hg with hg | hg
        · exact b1 _ hg
        · obtain rfl : j = w.length := hg
          exact a1 s a
      · refine Fin.addCases (m := p.crossings) (n := wordCrossings w) (fun c => ?_) (fun c => ?_) c
        · rw [e1]
          exact a2 c d
        · rw [e2]
          exact b2 c d
    · rintro ⟨a, b⟩
      refine ⟨⟨fun s x => a (w.length, s, x) (Nat.lt_succ_self _), fun c d => ?_⟩,
        fun g hg => a g (Nat.lt_succ_of_lt hg), fun c d => ?_⟩
      · exact (b (Fin.castAdd (wordCrossings w) c) d).trans (congrArg (fun m =>
          endLabel F ((dartEnds V).getD (4 * m + d) (0, false, 0))) (e1 c))
      · exact (b (Fin.natAdd p.crossings c) d).trans (congrArg (fun m =>
          endLabel F ((dartEnds V).getD (4 * m + d) (0, false, 0))) (e2 c))

/-- **Labels on the lines of a word** are constant along the strands of the rows, and at a crossing
they are the labels of its four ends. -/
theorem isWordLabelling_iff (h : Fits n w) (φ : Fin (wordCrossings w) → Fin 4 → S) :
    IsWordLabelling F n w h φ ↔
      (∀ g, IsEnd (slicedWord n w) g → isCrossEnd (slicedWord n w) g = false →
        endLabel F (Sliced.exit (slicedWord n w) g) = endLabel F g) ∧
      ∀ c (d : Fin 4), φ c d = endLabel F ((dartEnds (slicedWord n w)).getD
        (4 * (wordCrossings w - 1 - c) + d) (0, false, 0)) := by
  refine (isWordLabelling_iff_of_eq_append h φ (List.append_nil _).symm).trans
    (and_congr_left' ⟨fun H g hg => H g ?_ hg, fun H g _ => H g⟩)
  rw [← length_slicedWord n w]
  exact lt_length_of_lt_simpleEnds hg

theorem length_dartEnds_slicedWord (n : ℕ) (w : List PlanarPiece) :
    (dartEnds (slicedWord n w)).length = 4 * wordCrossings w := by
  rw [length_dartEnds, sum_countP_slicedWord]

/-- The over strands, in a longer sliced diagram. -/
theorem isNegEnd_of_eq_append : ∀ {n : ℕ} {w : List PlanarPiece} (c : Fin (wordCrossings w))
    {V R : List (List Elementary)}, V = slicedWord n w ++ R →
    isNegEnd V ((dartEnds V).getD (4 * (wordCrossings w - 1 - c)) (0, false, 0)) = wordOver w c
  | _, [], c, _, _, _ => c.elim0
  | n, p :: w, c, V, R, hV => by
    obtain ⟨hV', hrow, hN⟩ := slicedWord_cons hV
    have hc := crossings_le_one p
    refine Fin.addCases (m := p.crossings) (n := wordCrossings w) (fun c => ?_) (fun c => ?_) c
    · have e1 : wordCrossings (p :: w) - 1 - (Fin.castAdd (wordCrossings w) c : ℕ) =
          wordCrossings w := by
        have := c.isLt
        rw [wordCrossings_cons, Fin.val_castAdd]
        omega
      rw [e1]
      refine Eq.trans ?_ (Fin.addCases_left (n := wordCrossings w) (motive := fun _ => Bool)
        (left := fun _ => pieceOver p) (right := wordOver w) c).symm
      match p, c with
      | .cross i o, _ =>
        have h : V[w.length]? = some (List.replicate i .id ++
            (if o then Elementary.crossPos else .crossNeg) :: List.replicate (n - i - 2) .id) := by
          rw [hrow, pieceRow, pad]
          simp
        have h' := isNegEnd_getD_dartEnds V _ _ _ _ h (by cases o <;> rfl)
        rw [crossingsBefore, hN] at h'
        simp only [List.countP_replicate, Elementary.isCross, Bool.false_eq_true, if_false,
          Nat.add_zero] at h'
        rw [h']
        cases o <;> rfl
    · have e2 : wordCrossings (p :: w) - 1 - (Fin.natAdd p.crossings c : ℕ) =
          wordCrossings w - 1 - c := by
        rw [wordCrossings_cons, Fin.val_natAdd]
        omega
      rw [e2]
      exact (isNegEnd_of_eq_append c hV').trans (Fin.addCases_right (m := p.crossings)
        (motive := fun _ => Bool) (left := fun _ => pieceOver p) (right := wordOver w) c).symm

/-- The over strands. -/
theorem isNegEnd_slicedWord (c : Fin (wordCrossings w)) :
    isNegEnd (slicedWord n w) ((dartEnds (slicedWord n w)).getD
      (4 * (wordCrossings w - 1 - c)) (0, false, 0)) = wordOver w c :=
  isNegEnd_of_eq_append c (List.append_nil _).symm

end RefinedNotions
