/-
A lattice with smooth boundary in the solid torus.
-/
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.Lemmas.FurtherNotions.BoundaryStrings.Region
import Canon.Lemmas.TopManifold.Basic
import Canon.Models.FurtherNotions.BoundaryStrings.TorusTetrahedra
import Canon.Models.FurtherNotions.WalkerWangBoundary.LongTorus

/-!
# A lattice in the solid torus

The hexagons and the round discs of a long solid torus are a lattice with smooth boundary: the
hexagons lie in the boundary torus, and the discs cut the inside into balls. Each ball is a cylinder
with eight octants of five tetrahedra. These are the flags of the ball, and the three-cell left over
faces the outside.

## Main definitions

* `FurtherNotions.BoundaryStrings.TorusLattice.flag`: the flag of a tetrahedron.
* `FurtherNotions.BoundaryStrings.TorusLattice.lattice`: the lattice.

## Main results

* `FurtherNotions.BoundaryStrings.TorusLattice.toCellulatedSpace_flag_eq_iff`: the balls are glued like
  the cylinders of the solid torus.
* `FurtherNotions.BoundaryStrings.TorusLattice.nonempty_homeomorph`: the region is the solid torus.
-/

namespace FurtherNotions.BoundaryStrings.TorusLattice

open CombinatorialMapB LatticeConjectures FurtherNotions.WalkerWang LongTorus

/-! ### The flags of one row -/

/-- The flags of one row, which is left aside. -/
abbrev RowFlag : Type := {x : Point false // x.2.1 = false} × Bool

variable {n : ℕ}

variable (n) in
/-- The curves of the hexagons and of the discs. -/
abbrev curves : PlaquetteCurves (hexagons n) (ZMod (n + 3) × Fin 3) := ofSystem (discs n)

/-- A flag of the row `j`. -/
def flagAt (j : ZMod (n + 3)) (x : RowFlag) : (curves n).Flag := (⟨place j x.1.1, x.1.2⟩, x.2)

/-- The other flag of a row with the same vertex, edge and three-cell. -/
def rowCell : RowFlag → RowFlag
  | (⟨⟨d, false, top, i⟩, _⟩, true) =>
    if h : (i : ℕ) + 1 < pointsOn false (edgeOf d) top then
      (⟨⟨d, false, top, ⟨i + 1, h⟩⟩, rfl⟩, false)
    else if h' : 0 < pointsOn false (edgeOf d) (!top) then
      (⟨⟨d, false, !top, ⟨pointsOn false (edgeOf d) (!top) - 1, Nat.sub_lt h' Nat.one_pos⟩⟩, rfl⟩,
        true)
    else (⟨⟨d, false, top, ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩⟩, rfl⟩, false)
  | (⟨⟨d, false, top, i⟩, _⟩, false) =>
    if 0 < (i : ℕ) then
      (⟨⟨d, false, top, ⟨i - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩⟩, rfl⟩, true)
    else if h' : 0 < pointsOn false (edgeOf d) (!top) then
      (⟨⟨d, false, !top, ⟨0, h'⟩⟩, rfl⟩, false)
    else
      (⟨⟨d, false, top, ⟨pointsOn false (edgeOf d) top - 1,
        Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) Nat.one_pos⟩⟩, rfl⟩, true)
  | (⟨⟨_, true, _, i⟩, _⟩, _) => i.elim0

/-- The other end of an edge is on its middle as well. -/
theorem join_mid (x : Point false) (h : x.2.1 = false) : (join x).2.1 = false := by
  obtain ⟨d, _ | _, top, i⟩ := x
  · rfl
  · exact i.elim0

/-- The changes of the flags of one row, and how many rows further they lead. -/
def rowChange (i : Fin 4) (x : RowFlag) : ℤ × RowFlag :=
  ![(shift x.1.1.1, ⟨join x.1.1, join_mid x.1.1 x.1.2⟩, !x.2),
    (0, ⟨partner false x.1.1, rfl⟩, !x.2), (0, rowCell x), (0, x.1, !x.2)] i

/-- The change of the two-cell stays in the row. -/
theorem otherCell_flagAt (j : ZMod (n + 3)) (x : RowFlag) :
    (curves n).otherCell (flagAt j x) = flagAt j (rowCell x) := by
  obtain ⟨⟨⟨⟨a, b, k⟩, _ | _, top, i⟩, h⟩, s⟩ := x
  · fin_cases k <;> cases a <;> cases b <;> cases top <;> cases s <;> fin_cases i <;> rfl
  · exact i.elim0

/-- The changes of flags are those of the rows. -/
theorem change_flagAt (i : Fin 4) (j : ZMod (n + 3)) (x : RowFlag) :
    (curves n).change i (flagAt j x) =
      flagAt (j + (rowChange i x).1 : ZMod (n + 3)) (rowChange i x).2 := by
  have h0 : j + ((0 : ℤ) : ZMod (n + 3)) = j := by simp
  fin_cases i
  · obtain ⟨⟨⟨d, _ | _, top, i⟩, h⟩, s⟩ := x
    · exact Prod.ext (Subtype.ext (joinPoint_place j (⟨d, false, top, i⟩ : Point false))) rfl
    · exact i.elim0
  · refine ((curves n).otherEdge_eq (k := 0) _ (fun j hj => absurd hj j.not_lt_zero) rfl).trans ?_
    change _ = flagAt (j + ((0 : ℤ) : ZMod (n + 3))) _
    rw [h0]
    rfl
  · change _ = flagAt (j + ((0 : ℤ) : ZMod (n + 3))) (rowCell _)
    rw [h0]
    exact otherCell_flagAt j x
  · change _ = flagAt (j + ((0 : ℤ) : ZMod (n + 3))) _
    rw [h0]
    rfl

/-! ### Flags and tetrahedra -/

/-- The leg of a tetrahedron. -/
abbrev legOf : Cell → Leg
  | (a, b, c, k) =>
    let s := (a == b) == c
    if k = 0 ∨ k = 2 then (xor a !c, !c, if s then 0 else 1)
    else (b, c, if k = 4 then 2 else if s then 0 else 1)

/-- The side of the curve on which a tetrahedron lies. -/
abbrev sideOf : Cell → Bool
  | (a, b, c, k) => xor ((a == b) == c) (k = 1 ∨ k = 3)

/-- The number of the point of a tetrahedron is small enough. -/
theorem sideOf_lt : ∀ c : Cell, (bif decide (2 ≤ c.2.2.2) && sideOf c then 1 else 0) <
    pointsOn false (edgeOf (legOf c)) (2 ≤ c.2.2.2) := by
  decide

/-- The flag of a tetrahedron in its row. -/
def rowFlag (c : Cell) : RowFlag :=
  (⟨⟨legOf c, false, decide (2 ≤ c.2.2.2), ⟨_, sideOf_lt c⟩⟩, rfl⟩, sideOf c)

/-- The bottom of a cylinder is in its row, the top in the next one. -/
abbrev up (c : Cell) : ℤ := bif c.2.2.1 then 0 else 1

/-- The flag of a tetrahedron of the cylinder `b`. -/
def flag (b : ZMod (n + 3)) (c : Cell) : (curves n).Flag :=
  flagAt (b + (up c : ZMod (n + 3))) (rowFlag c)

set_option synthInstance.maxSize 4000 in
/-- The changes of the flags of tetrahedra within a ball. -/
theorem rowChange_rowFlag : ∀ (i : Fin 3) (c : Cell),
    up c + (rowChange i.castSucc (rowFlag c)).1 = up (turn i c) ∧
      (rowChange i.castSucc (rowFlag c)).2 = rowFlag (turn i c) := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- The change of the ball across the bottom or the top. -/
theorem rowChange_three_rowFlag : ∀ c : Cell, c.2.2.2 ≤ 1 →
    up c + (rowChange 3 (rowFlag c)).1 = (glue c).1 + up (glue c).2 ∧
      (rowChange 3 (rowFlag c)).2 = rowFlag (glue c).2 := by
  decide +kernel

/-- The tetrahedra of one ball are neighbours as in the cylinder. -/
theorem change_flag (i : Fin 3) (b : ZMod (n + 3)) (c : Cell) :
    (curves n).change i.castSucc (flag b c) = flag b (turn i c) := by
  obtain ⟨h₁, h₂⟩ := rowChange_rowFlag i c
  rw [flag, flag, change_flagAt, h₂, ← h₁, Int.cast_add, add_assoc]

/-- The tetrahedra on the discs are neighbours as those on the bottoms and tops of the cylinders. -/
theorem change_three_flag (b : ZMod (n + 3)) {c : Cell} (hc : c.2.2.2 ≤ 1) :
    (curves n).change 3 (flag b c) = flag (b + ((glue c).1 : ZMod (n + 3))) (glue c).2 := by
  obtain ⟨h₁, h₂⟩ := rowChange_three_rowFlag c hc
  have h := congrArg (Int.cast : ℤ → ZMod (n + 3)) h₁
  rw [Int.cast_add, Int.cast_add] at h
  rw [flag, flag, change_flagAt, h₂, add_assoc, add_assoc, h]

/-- Whether the three-cell of a flag is outside. -/
abbrev isOuter (x : RowFlag) : Bool := x.1.1.2.2.1 && (xor ((x.1.1.2.2.2 : ℕ) = 1) x.2)

/-- The tetrahedron of a flag in a ball and, for a flag outside, that on the other side of the
two-cell; how many rows further the ball is. -/
def cellOf (x : RowFlag) : ℤ × Cell :=
  let d := x.1.1.1
  let top := x.1.1.2.2.1
  let side := bif top then decide ((x.1.1.2.2.2 : ℕ) = 1) else x.2
  let s : Bool := d.2.2 = 0
  if d.2.2 = 2 then (bif d.2.1 then 0 else -1, d.1 == (side == d.2.1), d.1, d.2.1, 4)
  else if side = s then
    (bif d.2.1 then -1 else 0, xor d.1 d.2.1, (xor d.1 d.2.1) == (s == !d.2.1), !d.2.1,
      if top then 2 else 0)
  else (bif d.2.1 then 0 else -1, d.1 == (s == d.2.1), d.1, d.2.1, if top then 3 else 1)

set_option synthInstance.maxSize 4000 in
/-- The flags in the balls are those of tetrahedra. -/
theorem rowFlag_cellOf : ∀ x : RowFlag, isOuter x = false →
    (cellOf x).1 + up (cellOf x).2 = 0 ∧ rowFlag (cellOf x).2 = x := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- The flags of tetrahedra lie in the balls, and the tetrahedra can be read off from them. -/
theorem cellOf_rowFlag : ∀ c : Cell, up c + (cellOf (rowFlag c)).1 = 0 ∧
    (cellOf (rowFlag c)).2 = c ∧ isOuter (rowFlag c) = false := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- The tetrahedra of neighbouring flags. -/
theorem cellOf_rowChange : ∀ (i : Fin 4) (x : RowFlag),
    ((rowChange i x).1 + (cellOf (rowChange i x).2).1, (cellOf (rowChange i x).2).2) =
      if h : (i : ℕ) < 3 then
        if i = 2 ∧ isOuter x ∧ (cellOf x).2.2.2.2 ≠ 4 then
          ((cellOf x).1 + (glue (turn 2 (cellOf x).2)).1, turn 2 (glue (turn 2 (cellOf x).2)).2)
        else ((cellOf x).1, turn ⟨i, h⟩ (cellOf x).2)
      else if (cellOf x).2.2.2.2 ≤ 1 then
        ((cellOf x).1 + (glue (cellOf x).2).1, (glue (cellOf x).2).2)
      else cellOf x := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- Only a change of the three-cell can lead outside. -/
theorem isOuter_rowChange : ∀ (i : Fin 4) (x : RowFlag), i ≠ 3 →
    isOuter (rowChange i x).2 = isOuter x := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- Only hexagons face the outside. -/
theorem two_le_of_isOuter : ∀ x : RowFlag, isOuter x = true → 2 ≤ (cellOf x).2.2.2.2 := by
  decide +kernel

/-- The flag of a row. -/
def rowOf (f : (curves n).Flag) : RowFlag := (⟨inRow f.1.1, f.1.2⟩, f.2)

/-- The place of a point of the tetrahedron of a flag. Of the tetrahedra outside only the facet
opposite to the last vertex has its place. -/
noncomputable def position (f : (curves n).Flag) (t : Fin 4 → ℝ) : ℂ × Circle :=
  placeAt (f.1.1.1.1 + ((cellOf (rowOf f)).1 : ZMod (n + 3))) (coords (cellOf (rowOf f)).2 t)

/-- For the tetrahedra in the balls it is the place in the solid torus. -/
theorem position_flag (b : ZMod (n + 3)) (c : Cell) (t : Fin 4 → ℝ) :
    position (flag b c) t = placeAt b (coords c t) := by
  obtain ⟨h₁, h₂, -⟩ := cellOf_rowFlag c
  have h := congrArg (Int.cast : ℤ → ZMod (n + 3)) h₁
  rw [Int.cast_add, Int.cast_zero] at h
  change placeAt (b + (up c : ZMod (n + 3)) + ((cellOf (rowFlag c)).1 : ZMod (n + 3)))
    (coords (cellOf (rowFlag c)).2 t) = _
  rw [add_assoc, h, add_zero, h₂]

/-- Neighbouring tetrahedra have the same places on their common facet, except that outside this
holds only on the two-cells. -/
theorem position_change {i : Fin 4} {f : (curves n).Flag} {t : Fin 4 → ℝ}
    (ht : t ∈ stdSimplex ℝ (Fin 4)) (hi : t i = 0)
    (h3 : i = 2 → isOuter (rowOf f) = true → t 3 = 0) :
    position ((curves n).change i f) t = position f t := by
  obtain ⟨j, x, rfl⟩ : ∃ j x, f = flagAt j x := ⟨f.1.1.1.1, rowOf f, rfl⟩
  change i = 2 → isOuter x = true → _ at h3
  rw [change_flagAt]
  change placeAt (j + ((rowChange i x).1 : ZMod (n + 3)) +
    ((cellOf (rowChange i x).2).1 : ZMod (n + 3))) (coords (cellOf (rowChange i x).2).2 t) =
      placeAt (j + ((cellOf x).1 : ZMod (n + 3))) (coords (cellOf x).2 t)
  rw [add_assoc, ← Int.cast_add]
  have h := cellOf_rowChange i x
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  dsimp only at h₁ h₂
  rw [h₁, h₂]
  split_ifs with hlt hout hk
  · obtain ⟨rfl, hx, h4⟩ := hout
    have hk : (turn 2 (cellOf x).2).2.2.2 ≤ 1 :=
      (by decide : ∀ c : Cell, 2 ≤ c.2.2.2 → c.2.2.2 ≠ 4 → (turn 2 c).2.2.2 ≤ 1) _
        (two_le_of_isOuter x hx) h4
    rw [coords_turn (i := 2) hi, Int.cast_add, ← add_assoc, placeAt_glue _ hk ht (h3 rfl hx),
      coords_turn (i := 2) hi]
  · exact congrArg _ (coords_turn (i := ⟨i, hlt⟩) hi _)
  · obtain rfl : i = 3 := by omega
    rw [Int.cast_add, ← add_assoc]
    exact placeAt_glue _ hk ht hi
  · rfl

/-! ### The region -/

/-- Tetrahedra share facets. -/
theorem toCellulatedSpace_turn {i : Fin 3} {t : stdSimplex ℝ (Fin 4)} (hi : t.1 i.castSucc = 0)
    (b : ZMod (n + 3)) (c : Cell) : (curves n).toCellulatedSpace (flag b (turn i c)) t =
      (curves n).toCellulatedSpace (flag b c) t :=
  (Quot.sound ⟨i.castSucc, (change_flag i b c).symm, rfl, hi⟩).symm

/-- Points of tetrahedra of one ball with the same coordinates are equal. -/
theorem toCellulatedSpace_eq_of_coords_eq (b : ZMod (n + 3)) {c d : Cell}
    {s t : stdSimplex ℝ (Fin 4)} (h : coords c s.1 = coords d t.1) :
    (curves n).toCellulatedSpace (flag b c) s = (curves n).toCellulatedSpace (flag b d) t := by
  obtain ⟨hst, hφ⟩ := eq_of_coords_eq (A := (curves n).cellulatedSpace) s.2 t.2 h
  obtain rfl := Subtype.ext hst
  exact hφ (fun c => (curves n).toCellulatedSpace (flag b c) s)
    fun i c hi => toCellulatedSpace_turn hi b c

/-- A point on the top of a ball is the same one on the bottom of the next. -/
theorem toCellulatedSpace_eq_of_top (b : ZMod (n + 3)) {c d : Cell} {s t : stdSimplex ℝ (Fin 4)}
    (h : coords c s.1 2 = 1) (h' : coords d t.1 = ![coords c s.1 1, -coords c s.1 0, -1]) :
    (curves n).toCellulatedSpace (flag b c) s =
      (curves n).toCellulatedSpace (flag (b + 1) d) t := by
  obtain ⟨h3, e, he, he', hes⟩ := exists_coords_eq_of_top s.2 h
  have hg := coords_glue he he' s.2 h3
  have h1 : (glue e).1 = 1 := by
    obtain ⟨x, y, z, k⟩ := e
    obtain rfl : z = false := he'
    rfl
  refine (toCellulatedSpace_eq_of_coords_eq b hes.symm).trans (Eq.trans ?_
    (toCellulatedSpace_eq_of_coords_eq (c := (glue e).2) (s := s) (b + 1) (by rw [hg.2, hes, h'])))
  have hc := change_three_flag b he
  rw [h1, Int.cast_one] at hc
  exact Quot.sound ⟨3, hc.symm, rfl, h3⟩

/-- Points of tetrahedra in the balls agree exactly when they have the same place. -/
theorem toCellulatedSpace_flag_eq_iff (b b' : ZMod (n + 3)) (c c' : Cell)
    (s t : stdSimplex ℝ (Fin 4)) :
    (curves n).toCellulatedSpace (flag b c) s = (curves n).toCellulatedSpace (flag b' c') t ↔
      placeAt b (coords c s.1) = placeAt b' (coords c' t.1) := by
  constructor
  · intro h
    obtain ⟨rfl, hS⟩ := ((curves n).toCellulatedSpace_eq_iff _ _ _ _).1 h
    rw [← position_flag, ← position_flag]
    by_cases h3 : s.1 3 = 0
    · exact SimplexGluing.changeSetoid_induction (curves n).change (position · s.1)
        (fun i hi f => position_change s.2 hi fun _ _ => h3) hS
    · have h := SimplexGluing.changeSetoid_induction (curves n).change
        (fun f => if isOuter (rowOf f) then ((0 : ℂ), (1 : Circle)) else position f s.1)
        (fun i hi f => ?_) hS
      · have hin (b : ZMod (n + 3)) (c : Cell) : isOuter (rowOf (flag b c)) = false :=
          (cellOf_rowFlag c).2.2
        simpa [hin] using h
      · have hi3 : i ≠ 3 := by
          rintro rfl
          exact h3 hi
        have hout : isOuter (rowOf ((curves n).change i f)) = isOuter (rowOf f) := by
          obtain ⟨j, x, rfl⟩ : ∃ j x, f = flagAt j x := ⟨f.1.1.1.1, rowOf f, rfl⟩
          rw [change_flagAt]
          exact isOuter_rowChange i x hi3
        simp only [hout]
        split_ifs with hf
        · rfl
        · exact position_change s.2 hi fun _ h => absurd h hf
  · intro h
    obtain ⟨rfl, h₁⟩ | ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ :=
      placeAt_eq_placeAt (abs_coords_le c s.2).2 (abs_coords_le c' t.2).2 h
    · exact toCellulatedSpace_eq_of_coords_eq b h₁
    · exact toCellulatedSpace_eq_of_top b h₁ h₂
    · exact (toCellulatedSpace_eq_of_top b' h₁ h₂).symm

variable (n) in
/-- The piece that faces the outside. -/
def outside : Set (Quot (curves n).AreAdjacent) :=
  {q | Quot.lift pieceOf pieceOf_eq_of_areAdjacent q = none}

/-- In one row, the gap of a flag belongs to this piece exactly when the flag is outside. -/
theorem pieceRow_eq_none_iff : ∀ x : RowFlag, pieceRow false x.1.1.1 x.1.1.2.1 x.1.1.2.2.1
    ((if x.2 then x.1.1.2.2.2.succ else x.1.1.2.2.2.castSucc : Fin _) : ℕ) = none ↔
      isOuter x = true := by
  decide +kernel

/-- The outer piece is that of the flags outside. -/
theorem flagCell_mem_outside_iff (f : (curves n).Flag) :
    flagCell (curves n) f ∈ outside n ↔ isOuter (rowOf f) = true := by
  refine Iff.trans ?_ (pieceRow_eq_none_iff (rowOf f))
  exact Option.map_eq_none_iff

/-- A flag whose three-cell is a ball is that of a tetrahedron. -/
theorem exists_flag_eq {f : (curves n).Flag} (hf : isOuter (rowOf f) = false) :
    ∃ b c, flag b c = f := by
  obtain ⟨h₁, h₂⟩ := rowFlag_cellOf (rowOf f) hf
  have h := congrArg (Int.cast : ℤ → ZMod (n + 3)) h₁
  rw [Int.cast_add, Int.cast_zero] at h
  refine ⟨f.1.1.1.1 + ((cellOf (rowOf f)).1 : ZMod (n + 3)), (cellOf (rowOf f)).2, ?_⟩
  rw [flag, add_assoc, h, add_zero, h₂]
  rfl

/-- Only one side of a curve is outside. -/
theorem isOuter_not : ∀ x : RowFlag, isOuter x = true → isOuter (x.1, !x.2) = false := by
  decide +kernel

/-- The region is the union of the tetrahedra of the balls. -/
theorem mem_region_iff (y : (curves n).cellulatedSpace) : y ∈ region (curves n) (outside n) ↔
    ∃ b c t, (curves n).toCellulatedSpace (flag b c) t = y := by
  constructor
  · rintro ⟨f, t, rfl, ht⟩
    rw [flagCell_mem_outside_iff] at ht
    rcases hf : isOuter (rowOf f) with _ | _
    · obtain ⟨b, c, rfl⟩ := exists_flag_eq hf
      exact ⟨b, c, t, rfl⟩
    · have hf' : isOuter (rowOf ((curves n).change 3 f)) = false := isOuter_not _ hf
      obtain ⟨b, c, h⟩ := exists_flag_eq hf'
      exact ⟨b, c, t, (Quot.sound ⟨3, h, rfl, ht hf⟩).symm⟩
  · rintro ⟨b, c, t, rfl⟩
    refine ⟨_, t, rfl, fun h => absurd ((flagCell_mem_outside_iff _).1 h) ?_⟩
    exact Bool.eq_false_iff.1 (cellOf_rowFlag c).2.2

variable (n) in
/-- The region is a solid torus. -/
theorem nonempty_homeomorph : Nonempty (Metric.closedBall (0 : ℂ) 1 × Circle ≃ₜ
    region (curves n) (outside n)) := by
  let A := Σ _ : ZMod (n + 3) × Cell, stdSimplex ℝ (Fin 4)
  let g : A → Metric.closedBall (0 : ℂ) 1 × Circle := fun a =>
    (⟨(placeAt a.1.1 (coords a.1.2 a.2.1)).1, by
      rw [mem_closedBall_zero_iff, norm_placeAt]
      exact (abs_coords_le a.1.2 a.2.2).1⟩, (placeAt a.1.1 (coords a.1.2 a.2.1)).2)
  let h : A → region (curves n) (outside n) := fun a =>
    ⟨(curves n).toCellulatedSpace (flag a.1.1 a.1.2) a.2, (mem_region_iff _).2 ⟨_, _, _, rfl⟩⟩
  have hg : Continuous g := by
    refine continuous_sigma fun a => ?_
    have h : Continuous fun t : stdSimplex ℝ (Fin 4) => placeAt a.1 (coords a.2 t.1) :=
      (continuous_placeAt a.1).comp ((continuous_coords a.2).comp continuous_subtype_val)
    exact ((continuous_fst.comp h).subtype_mk _).prodMk (continuous_snd.comp h)
  have hh : Continuous h := (continuous_sigma fun a =>
    SimplexGluing.continuous_mk (curves n).change (flag a.1 a.2)).subtype_mk _
  have hgs : Function.Surjective g := by
    rintro ⟨⟨z, hz⟩, u⟩
    obtain ⟨b, p, hp, hp2, hpz⟩ := exists_placeAt_eq (N := n + 3) (mem_closedBall_zero_iff.1 hz) u
    obtain ⟨c, t, ht, rfl⟩ := exists_coords_eq hp hp2
    exact ⟨⟨(b, c), t, ht⟩,
      Prod.ext (Subtype.ext (congrArg Prod.fst hpz)) (congrArg Prod.snd hpz :)⟩
  have hhs : Function.Surjective h := by
    rintro ⟨y, hy⟩
    obtain ⟨b, c, t, rfl⟩ := (mem_region_iff y).1 hy
    exact ⟨⟨(b, c), t⟩, rfl⟩
  have hker : Setoid.ker g = Setoid.ker h := by
    ext a a'
    rw [Setoid.ker_def, Setoid.ker_def, Subtype.ext_iff]
    refine Iff.trans ?_ (toCellulatedSpace_flag_eq_iff _ _ _ _ _ _).symm
    rw [Prod.ext_iff, Prod.ext_iff, Subtype.ext_iff]
  have e := Topology.IsQuotientMap.homeomorph (f := ⟨g, hg⟩) (hg.isClosedMap.isQuotientMap hg hgs)
  have e' := Topology.IsQuotientMap.homeomorph (f := ⟨h, hh⟩) (hh.isClosedMap.isQuotientMap hh hhs)
  change Quotient (Setoid.ker g) ≃ₜ _ at e
  rw [hker] at e
  exact ⟨e.symm.trans e'⟩

/-- The solid torus over the disc in the Euclidean plane and over that in the complex plane. -/
noncomputable def solidTorusHomeomorph : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
    Circle ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle :=
  (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.subtype fun x => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    exact iff_of_eq (congrArg (· ≤ 1)
      (Complex.orthonormalBasisOneI.repr.symm.norm_map x).symm)).prodCongr (Homeomorph.refl _)

variable (n) in
/-- The hexagons on the torus and the round discs are a lattice with smooth boundary in the solid
torus. -/
def lattice :
    LatticeIn (curves n) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle) where
  outside := outside n
  isManifold := (TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1
    (TopManifold.isTopologicalManifold_solidTorus.of_homeomorph solidTorusHomeomorph.symm)).2.2
  fills := (nonempty_homeomorph n).map solidTorusHomeomorph.trans
  hasPassage := hasPassage
  once p x hx y hy := by
    obtain ⟨m, rfl⟩ := (curves n).mem_loop_iff_iterate.1 hx
    obtain ⟨l, rfl⟩ := (curves n).mem_loop_iff_iterate.1 hy
    exact (discs n).once p m l

end FurtherNotions.BoundaryStrings.TorusLattice
