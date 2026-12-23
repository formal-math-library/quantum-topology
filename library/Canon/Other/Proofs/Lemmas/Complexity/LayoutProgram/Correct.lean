import Canon.Other.Proofs.Lemmas.Complexity.DiagramRecognition
import Canon.Other.Proofs.Lemmas.Complexity.LayoutProgram.Check
import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Basic

/-!
# Layouts and their tables

The tables of a layout, read as a layout of the code, pass the test exactly when the layout is
valid and give its lattice polygon; a valid layout has short tables.

## Main definitions

* `Canon.Complexity.LayoutTable.toLayout`, `Canon.Complexity.LayoutTable.ofLayout`.

## Main results

* `Canon.Complexity.LayoutTable.isValid_iff`, `polygon_eq`, `exists_length_code_ofLayout_le`.
-/

namespace Canon.Complexity.LayoutTable

open UnorientedDiagram

variable (D : UnorientedDiagram)

/-- A table as a layout of a code. -/
def toLayout (t : LayoutTable) : D.Layout where
  column x := entryAt t.1 (slotIndex x)
  first c := ⟨entryAt t.2.1 c % 4, Nat.mod_lt _ (by norm_num)⟩
  birth c := entryAt t.2.2.1 c
  cap x := entryAt t.2.2.2 (slotIndex x)

variable {D}

/-- A layout as a table. -/
def ofLayout (P : D.Layout) : LayoutTable :=
  ((slots D.numCrossings).map P.column, List.ofFn fun c => (P.first c : ℕ), List.ofFn P.birth,
    (slots D.numCrossings).map P.cap)

theorem slotIndex_div (x : Fin D.numCrossings × Fin 4) : (slotIndex x : ℕ) / 4 = x.1 := by
  have := x.2.isLt; rw [slotIndex_val]; omega

theorem slotIndex_mod (x : Fin D.numCrossings × Fin 4) : (slotIndex x : ℕ) % 4 = x.2 := by
  have := x.2.isLt; rw [slotIndex_val]; omega

theorem opposite_slotIndex (x : Fin D.numCrossings × Fin 4) :
    opposite (slotIndex x : ℕ) = (slotIndex (D.opposite x) : ℕ) := by
  rw [opposite, slotIndex_mod, slotIndex_div, slotIndex_val, UnorientedDiagram.opposite]
  simp [Fin.val_add]

/-- The tables of a layout give it back. -/
theorem toLayout_ofLayout (P : D.Layout) : toLayout D (ofLayout P) = P := by
  obtain ⟨col, fst, bir, cp⟩ := P
  simp only [toLayout, ofLayout, entryAt, getElem?_map_slots, Option.getD_some,
    UnorientedDiagram.Layout.mk.injEq]
  refine ⟨trivial, funext fun c => Fin.ext ?_, funext fun c => ?_, trivial⟩
  · simp [Nat.mod_eq_of_lt (fst c).isLt]
  · simp

variable (t : LayoutTable)

theorem partner_eq (x : Fin D.numCrossings × Fin 4) :
    partner (D.numCrossings, edgeTable D, t) (slotIndex x) = (slotIndex (D.edge x) : ℕ) := by
  simp [partner, edgeTable, entryAt, getElem?_slots]

theorem column_eq (x : Fin D.numCrossings × Fin 4) :
    column (D.numCrossings, edgeTable D, t) (slotIndex x) = (toLayout D t).column x := rfl

theorem cap_eq (x : Fin D.numCrossings × Fin 4) :
    cap (D.numCrossings, edgeTable D, t) (slotIndex x) = (toLayout D t).cap x := rfl

theorem birth_eq (c : Fin D.numCrossings) :
    birth (D.numCrossings, edgeTable D, t) c = (toLayout D t).birth c := rfl

theorem slotFrom_eq (c : Fin D.numCrossings) (s : Fin 4) :
    slotFrom (D.numCrossings, edgeTable D, t) c s =
      (slotIndex (c, (toLayout D t).first c + s) : ℕ) := by
  rw [slotIndex_val]
  simp [slotFrom, firstPlace, toLayout, Fin.val_add]

theorem isBetween_iff (x y z : Fin D.numCrossings × Fin 4) :
    isBetween (D.numCrossings, edgeTable D, t) (slotIndex x) (slotIndex y) (slotIndex z) = true
      ↔ (toLayout D t).Between x y z := by
  simp only [isBetween, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  simp only [column_eq, Layout.Between]
  omega

theorem standsIn_iff (z : Fin D.numCrossings × Fin 4) (h : ℕ) :
    standsIn (D.numCrossings, edgeTable D, t) (slotIndex z) h = true ↔
      (toLayout D t).birth z.1 ≤ h ∧ h ≤ (toLayout D t).cap z := by
  simp only [standsIn, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  simp only [slotIndex_div, birth_eq, cap_eq]
  omega

/-- The test says that the layout of the tables is valid. -/
theorem isValid_iff :
    isValid (D.numCrossings, edgeTable D, t) = true ↔ (toLayout D t).IsValid := by
  set d : Input := (D.numCrossings, edgeTable D, t) with hd
  set P := toLayout D t with hP
  have hall : ∀ q : ℕ → Bool, (List.range (4 * D.numCrossings)).all q = true ↔
      ∀ x : Fin D.numCrossings × Fin 4, q (slotIndex x) = true := fun q => by
    simp only [List.all_eq_true, List.mem_range]
    refine ⟨fun h x => h _ (by have := (slotIndex x).isLt; omega), fun h i hi => ?_⟩
    have := h (slotIndex.symm ⟨i, by omega⟩)
    simpa using this
  have hc : ∀ q : ℕ → Bool, (List.range D.numCrossings).all q = true ↔
      ∀ c : Fin D.numCrossings, q c = true := fun q => by
    simp only [List.all_eq_true, List.mem_range]
    exact ⟨fun h c => h _ c.isLt, fun h i hi => h ⟨i, hi⟩⟩
  have hs0 : ∀ c : Fin D.numCrossings, slotFrom d c 0 = (slotIndex (c, P.first c) : ℕ) :=
    fun c => by
    simpa [hd, hP] using slotFrom_eq t c 0
  have hs : ∀ (c : Fin D.numCrossings) (s : Fin 4),
      slotFrom d c (s : ℕ) = (slotIndex (c, P.first c + s) : ℕ) := slotFrom_eq t
  have hzc : ∀ (c : Fin D.numCrossings) (z : Fin D.numCrossings × Fin 4),
      ((slotIndex z : ℕ) / 4 = c) ↔ z.1 = c := fun c z => by rw [slotIndex_div, Fin.ext_iff]
  simp only [isValid, Bool.and_eq_true, hd, hall, hc, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true]
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := h
    have b₂ : ∀ c z, z.1 ≠ c → P.Between (c, P.first c) (c, P.first c + 1) z →
        ¬(P.birth z.1 ≤ P.birth c ∧ P.birth c ≤ P.cap z) := fun c z hzc' hb hst => by
      refine ((h₂ c).2 z).resolve_left (fun e => hzc' ((hzc c z).1 e)) ⟨?_, ?_⟩
      · have e1 := hs c 1
        rw [show ((1 : Fin 4) : ℕ) = 1 from rfl] at e1
        rw [hs0, e1]
        exact (isBetween_iff t _ _ z).2 hb
      · exact (standsIn_iff t z _).2 hst
    refine ⟨fun x y e => ?_, fun x => (h₁ x).1.1.1.1, fun x => (h₁ x).1.1.1.2, fun x => ?_,
      fun x => ?_, fun c => ?_, fun x z hb hst => ((h₁ x).2 z).2 ⟨?_, (standsIn_iff t z _).2 hst⟩,
      b₂⟩
    · exact slotIndex.injective (Fin.ext (((h₁ x).2 y).1.resolve_left fun he => he e))
    · have := (h₁ x).1.1.2
      rwa [slotIndex_div] at this
    · have := (h₁ x).1.2
      rw [partner_eq] at this
      exact this
    · obtain ⟨⟨⟨a, b⟩, e⟩, -⟩ := h₂ c
      have e1 := hs c 1
      have e2 := hs c 2
      have e3 := hs c 3
      rw [show ((1 : Fin 4) : ℕ) = 1 from rfl] at e1
      rw [show ((2 : Fin 4) : ℕ) = 2 from rfl] at e2
      rw [show ((3 : Fin 4) : ℕ) = 3 from rfl] at e3
      rw [hs0, e3] at a
      rw [e3, e2] at b
      rw [e2, e1] at e
      exact ⟨a, b, e⟩
    · rw [partner_eq]
      exact (isBetween_iff t _ _ z).2 hb
  · intro hv
    refine ⟨fun x => ⟨⟨⟨⟨hv.column_lt x, hv.cap_lt x⟩, ?_⟩, ?_⟩, fun z => ⟨?_, ?_⟩⟩,
      fun c => ⟨?_, fun z => ?_⟩⟩
    · rw [slotIndex_div]; exact hv.birth_lt_cap x
    · rw [partner_eq]; exact hv.cap_edge x
    · by_cases e : x = z
      · exact .inr (by rw [e])
      · exact .inl fun he => e (hv.column_injective he)
    · rintro ⟨hb, hst⟩
      rw [partner_eq] at hb
      exact hv.cap_clear x z ((isBetween_iff t _ _ z).1 hb) ((standsIn_iff t z _).1 hst)
    · have e1 := hs c 1
      have e2 := hs c 2
      have e3 := hs c 3
      rw [show ((1 : Fin 4) : ℕ) = 1 from rfl] at e1
      rw [show ((2 : Fin 4) : ℕ) = 2 from rfl] at e2
      rw [show ((3 : Fin 4) : ℕ) = 3 from rfl] at e3
      rw [hs0, e3, e2, e1]
      exact ⟨⟨(hv.column_order c).1, (hv.column_order c).2.1⟩, (hv.column_order c).2.2⟩
    · refine or_iff_not_imp_left.2 fun hne hh => ?_
      have e1 := hs c 1
      rw [show ((1 : Fin 4) : ℕ) = 1 from rfl] at e1
      rw [hs0, e1] at hh
      exact hv.birth_clear c z (fun e => hne ((hzc c z).2 e)) ((isBetween_iff t _ _ z).1 hh.1)
        ((standsIn_iff t z _).1 hh.2)

theorem signOf_eq (z : ℤ) : signOf z = z.sign := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · simp [signOf, h, not_lt.2 h.le, Int.sign_eq_neg_one_of_neg h]
  · rfl
  · simp [signOf, h, Int.sign_eq_one_of_pos h]

theorem visit_eq (h : 0 < D.numCrossings) (i : ℕ) :
    visit (D.numCrossings, edgeTable D, t) i =
      (slotIndex (Layout.visit (D := D) (⟨0, h⟩, 0) i) : ℕ) := by
  induction i with
  | zero => simp [visit, Layout.visit, slotIndex_val]
  | succ i ih =>
    simp only [visit, Layout.visit] at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, opposite_slotIndex,
      partner_eq]

theorem passageCorner_eq (x : Fin D.numCrossings × Fin 4) (r : ℕ) :
    passageCorner (D.numCrossings, edgeTable D, t) (slotIndex x) r =
      (toLayout D t).passageCorner x r := by
  have hb : bottom (D.numCrossings, edgeTable D, t) (slotIndex x) =
      (toLayout D t).bottom x := by
    simp only [bottom, Layout.bottom, slotIndex_div, slotIndex_mod]
    by_cases h : x.2 = (toLayout D t).first x.1 ∨ x.2 = (toLayout D t).first x.1 + 2
    · rw [if_pos h]
      have : (x.2 : ℕ) = firstPlace (D.numCrossings, edgeTable D, t) x.1 ∨
          (x.2 : ℕ) = (firstPlace (D.numCrossings, edgeTable D, t) x.1 + 2) % 4 := by
        simpa [Fin.ext_iff, Fin.val_add, toLayout, firstPlace] using h
      rcases this with e | e <;> simp [e, birth_eq]
    · rw [if_neg h]
      simp only [Fin.ext_iff, Fin.val_add, toLayout, Fin.val_two, not_or] at h
      simp [firstPlace, h.1, birth_eq, toLayout]
      have h2 := h.2
      rw [show (entryAt t.2.1 x.1 % 4 + 2) % 4 = (entryAt t.2.1 x.1 + 2) % 4 by omega] at h2
      simp [h2]
  have ha : ∀ y, abscissa (D.numCrossings, edgeTable D, t) (slotIndex y) =
      (toLayout D t).abscissa y := fun y => by simp [abscissa, Layout.abscissa, column_eq]
  have htop : ∀ y, top (D.numCrossings, edgeTable D, t) (slotIndex y) =
      (toLayout D t).top y := fun y => by simp [top, Layout.top, cap_eq]
  rcases r with _ | _ | _ | _ | r <;>
    simp [passageCorner, Layout.passageCorner, opposite_slotIndex, partner_eq, ha, htop, hb]

theorem crossingSide_eq (x : Fin D.numCrossings × Fin 4) :
    crossingSide (D.numCrossings, edgeTable D, t) (slotIndex x) =
      (toLayout D t).crossingSide x := by
  simp only [crossingSide, Layout.crossingSide, slotIndex_div, slotIndex_mod, firstPlace,
    Fin.ext_iff, Fin.val_add, toLayout]
  simp [Bool.cond_decide]

theorem passageVertex_eq (x : Fin D.numCrossings × Fin 4) (r : ℕ) :
    passageVertex (D.numCrossings, edgeTable D, t) (slotIndex x) r =
      (toLayout D t).passageVertex x r := by
  have hp : crossingPoint (D.numCrossings, edgeTable D, t) x.1 =
      (toLayout D t).crossingPoint x.1 := by
    have := slotFrom_eq t x.1 3
    rw [show ((3 : Fin 4) : ℕ) = 3 from rfl] at this
    simp [crossingPoint, Layout.crossingPoint, abscissa, Layout.abscissa, this, column_eq, birth_eq]
  have hd : direction (D.numCrossings, edgeTable D, t) (slotIndex x) =
      (toLayout D t).direction x := by
    simp [direction, Layout.direction, crossingSide_eq, passageCorner_eq, signOf_eq]
  have hh : height (slotIndex x : ℕ) = Layout.height x := by
    simp only [height, Layout.height, slotIndex_mod, Bool.cond_decide]
  simp only [passageVertex, Layout.passageVertex, crossingSide_eq, passageCorner_eq, entryPoint,
    exitPoint, slotIndex_div, hp, hd, hh, Bool.cond_decide, Bool.cond_not, ← not_lt, ite_not]

/-- The coordinates of the corners are small against the span. -/
theorem abs_corner_le (d : Input) (k : ℕ) : |(corner d k).1| ≤ (span d : ℤ) / 4 ∧
    |(corner d k).2.1| ≤ (span d : ℤ) / 4 ∧ |(corner d k).2.2| ≤ (span d : ℤ) / 4 := by
  have hsum : ∀ (l : List ℕ) j, entryAt l j ≤ l.sum := fun l j => by
    cases h : l[j]? with
    | none => simp [entryAt, h]
    | some v => simpa [entryAt, h] using List.le_sum_of_mem (List.mem_of_getElem? h)
  have hc : ∀ j, column d j ≤ d.2.2.1.sum := fun j => hsum _ j
  have hb : ∀ c, birth d c ≤ d.2.2.2.2.1.sum := fun c => hsum _ c
  have hk : ∀ j, cap d j ≤ d.2.2.2.2.2.sum := fun j => hsum _ j
  have hspan : (span d : ℤ) =
      16 * ((d.2.2.1.sum : ℤ) + d.2.2.2.2.1.sum + d.2.2.2.2.2.sum) + 16 := by simp [span]
  have hsg : ∀ z : ℤ, -1 ≤ signOf z ∧ signOf z ≤ 1 := fun z => by
    unfold signOf; cases decide (0 < z) <;> cases decide (z < 0) <;> simp
  have hab : ∀ j, 0 ≤ abscissa d j ∧ abscissa d j ≤ 4 * (d.2.2.1.sum : ℤ) := fun j => by
    have := hc j; simp only [abscissa]; omega
  have htop : ∀ j, 0 ≤ top d j ∧ top d j ≤ 4 * (d.2.2.2.2.2.sum : ℤ) := fun j => by
    have := hk j; simp only [top]; omega
  have hbot : ∀ j, -2 ≤ bottom d j ∧ bottom d j ≤ 4 * (d.2.2.2.2.1.sum : ℤ) := fun j => by
    have := hb (j / 4); simp only [bottom, Bool.cond_eq_ite]; split <;> omega
  have hpc : ∀ x r,
      (-2 ≤ (passageCorner d x r).1 ∧ (passageCorner d x r).1 ≤ (span d : ℤ) / 4 - 2) ∧
      (-2 ≤ (passageCorner d x r).2 ∧ (passageCorner d x r).2 ≤ (span d : ℤ) / 4 - 2) := fun x r =>
    by
    have := hab x; have := hab (opposite x); have := hab (partner d (opposite x))
    have := htop x; have := htop (opposite x); have := hbot x
    simp only [passageCorner, Bool.cond_eq_ite]
    split_ifs <;> omega
  have hcp : ∀ c, (0 ≤ (crossingPoint d c).1 ∧ (crossingPoint d c).1 ≤ 4 * (d.2.2.1.sum : ℤ)) ∧
      (0 ≤ (crossingPoint d c).2 ∧ (crossingPoint d c).2 ≤ 4 * (d.2.2.2.2.1.sum : ℤ)) := fun c => by
    have := hab (slotFrom d c 3); have := hb c
    simp only [crossingPoint]; omega
  have hh : ∀ x, -1 ≤ height x ∧ height x ≤ 1 := fun x => by
    unfold height; cases decide (x % 4 % 2 = 1) <;> simp
  have := hcp (visit d (k / 8) / 4)
  have := hh (visit d (k / 8))
  have hd₁ : -1 ≤ (direction d (visit d (k / 8))).1 ∧ (direction d (visit d (k / 8))).1 ≤ 1 :=
    hsg _
  have hd₂ : -1 ≤ (direction d (visit d (k / 8))).2 ∧ (direction d (visit d (k / 8))).2 ≤ 1 :=
    hsg _
  have := hpc (visit d (k / 8)) (k % 8)
  have := hpc (visit d (k / 8)) (k % 8 - 4)
  simp only [corner, passageVertex, entryPoint, exitPoint, Bool.cond_eq_ite, abs_le]
  split_ifs <;> dsimp only <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The tables give the polygon of the layout. -/
theorem polygon_eq :
    polygon (D.numCrossings, edgeTable D, t) = (toLayout D t).latticePolygon := by
  by_cases h : 0 < D.numCrossings
  · rw [polygon, Layout.latticePolygon, dif_pos h]
    refine List.flatMap_congr fun k _ => ?_
    have hc : ∀ k, corner (D.numCrossings, edgeTable D, t) k =
        (toLayout D t).corner (⟨0, h⟩, 0) k := fun k => by
      simp [corner, Layout.corner, visit_eq t h, passageVertex_eq]
    rw [← hc k, ← hc (k + 1), segment, Layout.latticeSegment]
    simp only [signOf_eq]
    refine congrArg (List.map _) ?_
    set a := corner (D.numCrossings, edgeTable D, t) k
    set b := corner (D.numCrossings, edgeTable D, t) (k + 1)
    set N := (b.1 - a.1).natAbs + (b.2.1 - a.2.1).natAbs + (b.2.2 - a.2.2).natAbs with hN
    have hrun : runLength a b = (N : ℤ) := by
      simp [runLength, hN]
    have hle : N ≤ 2 * span (D.numCrossings, edgeTable D, t) := by
      have : (N : ℤ) ≤ 2 * (span (D.numCrossings, edgeTable D, t) : ℤ) := by
        rw [← hrun]
        obtain ⟨a₁, a₂, a₃⟩ := abs_corner_le (D.numCrossings, edgeTable D, t) k
        obtain ⟨b₁, b₂, b₃⟩ := abs_corner_le (D.numCrossings, edgeTable D, t) (k + 1)
        simp only [runLength, a, b, abs_le] at *
        omega
      exact_mod_cast this
    rw [hrun]
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
    rw [he, List.range_add, List.filter_append]
    rw [List.filter_eq_self.2 fun i hi => by simpa using List.mem_range.1 hi,
      List.filter_eq_nil_iff.2 fun i hi => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi; simp, List.append_nil]
  · simp [polygon, Layout.latticePolygon, Nat.eq_zero_of_not_pos h]

/-- The points of the polygon lie within twice the span. -/
theorem natAbs_polygon_le (d : Input) {v : ℤ × ℤ × ℤ} (hv : v ∈ polygon d) :
    v.1.natAbs ≤ 2 * span d ∧ v.2.1.natAbs ≤ 2 * span d ∧ v.2.2.natAbs ≤ 2 * span d := by
  simp only [polygon, segment, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hv
  obtain ⟨k, -, l, ⟨-, hl⟩, rfl⟩ := hv
  obtain ⟨a₁, a₂, a₃⟩ := abs_corner_le d k
  obtain ⟨b₁, b₂, b₃⟩ := abs_corner_le d (k + 1)
  rw [abs_le] at a₁ a₂ a₃ b₁ b₂ b₃
  have hl' : (l : ℤ) ≤ 3 * ((span d : ℤ) / 2) := by
    refine hl.le.trans ?_
    simp only [runLength]
    refine (add_le_add_three (c := |(corner d (k + 1)).2.2 - (corner d k).2.2|)
      (d := (span d : ℤ) / 2) (e := (span d : ℤ) / 2) (f := (span d : ℤ) / 2) ?_ ?_ ?_).trans
      (by omega) <;> rw [abs_le] <;> omega
  have hsg : ∀ z : ℤ, -(l : ℤ) ≤ l * signOf z ∧ (l : ℤ) * signOf z ≤ l := fun z => by
    unfold signOf; cases decide (0 < z) <;> cases decide (z < 0) <;> simp
  have := hsg ((corner d (k + 1)).1 - (corner d k).1)
  have := hsg ((corner d (k + 1)).2.1 - (corner d k).2.1)
  have := hsg ((corner d (k + 1)).2.2 - (corner d k).2.2)
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- A valid layout has tables of polynomial length. -/
theorem exists_length_code_ofLayout_le : ∃ q : Polynomial ℕ, ∀ (D : UnorientedDiagram)
    (P : D.Layout), P.IsValid → (code (ofLayout P)).length ≤ q.eval D.numCrossings := by
  refine ⟨2 * (4 * Polynomial.X * (10 * Polynomial.X + 1)) + 1 +
    (2 * (Polynomial.X * 11) + 1 + (2 * (Polynomial.X * (10 * Polynomial.X + 1)) + 1 +
      4 * Polynomial.X * (10 * Polynomial.X + 1))), fun D P hP => ?_⟩
  have key : ∀ (l : List ℕ) (C m : ℕ), l.length = m → (∀ v ∈ l, v ≤ C) →
      (code l).length ≤ m * (2 * C + 1) := fun l C m hm hl => hm ▸
    length_code_list_le fun v hv => by rw [length_code_nat]; exact hl v hv
  have h₁ := key ((slots D.numCrossings).map P.column) (5 * D.numCrossings) (4 * D.numCrossings)
    (by simp [length_slots, Nat.mul_comm]) fun v hv => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
      have := hP.column_lt x
      omega
  have h₂ := key (List.ofFn fun c => (P.first c : ℕ)) 5 D.numCrossings (by simp) fun v hv => by
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hv
    have := (P.first c).isLt
    omega
  have h₃ := key (List.ofFn P.birth) (5 * D.numCrossings) D.numCrossings (by simp) fun v hv => by
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hv
    have := hP.birth_lt_cap (c, 0)
    have := hP.cap_lt (c, 0)
    dsimp only at *
    omega
  have h₄ := key ((slots D.numCrossings).map P.cap) (5 * D.numCrossings) (4 * D.numCrossings)
    (by simp [length_slots, Nat.mul_comm]) fun v hv => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
      exact (hP.cap_lt x).le
  simp only [ofLayout, length_code_prod, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  rw [show 2 * (5 * D.numCrossings) + 1 = 10 * D.numCrossings + 1 by ring] at h₁ h₃ h₄
  omega

end Canon.Complexity.LayoutTable
