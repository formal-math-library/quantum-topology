import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Cells
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Routes
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.SideInduction

/-!
# The regions of a layout and the corners at its crossings

Along an edge the regions on its two sides stay the same, so the region at a corner is that of
the corner that follows it round its face. Both squares at a drawn side lie in regions of
corners, and so does every square. In an alternating code the regions of the white corners are
constant on the white faces and those of the black corners on the black ones.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.sameRegion_sector`: the corners along an edge.
* `Canon.UnorientedDiagram.Layout.IsValid.exists_sameRegion_sector`: every region has a corner.
* `Canon.UnorientedDiagram.Layout.IsValid.sameRegion_whiteSquare`,
  `Canon.UnorientedDiagram.Layout.IsValid.sameRegion_blackSquare`: the regions along faces.
-/

namespace Canon.UnorientedDiagram.Layout

open Canon.Flyping
open scoped Fin.NatCast

variable {D : UnorientedDiagram} {P : D.Layout}

/-- The far end of a side sees the squares of the near end the other way round. -/
theorem squareAt_add (v : ℤ × ℤ) (d : Fin 4) :
    squareAt (v + axisVector d) (d + 1) = squareAt v d ∧
      squareAt (v + axisVector d) (d + 2) = squareAt v (d - 1) := by
  fin_cases d <;> simp [squareAt, axisVector, add_assoc, Prod.mk_zero_zero]

/-- Being in one region is symmetric. -/
theorem SameRegion.symm {a b : ℤ × ℤ} (h : P.SameRegion a b) : P.SameRegion b a :=
  Relation.EqvGen.symm a b h

/-- Being in one region is transitive. -/
theorem SameRegion.trans {a b c : ℤ × ℤ} (h : P.SameRegion a b) (h' : P.SameRegion b c) :
    P.SameRegion a c :=
  Relation.EqvGen.trans a b c h h'

/-- A square is in its own region. -/
theorem SameRegion.refl (a : ℤ × ℤ) : P.SameRegion a a := Relation.EqvGen.refl a

/-- Squares at a point with no drawn side between them are in one region. -/
theorem sameRegion_arc (v : ℤ × ℤ) (q : Fin 4) :
    ∀ k : ℕ, (∀ j < k, ¬P.IsSide v (q - (j : Fin 4))) →
      P.SameRegion (squareAt v q) (squareAt v (q - (k : Fin 4)))
  | 0, _ => by simpa using SameRegion.refl _
  | k + 1, h => (sameRegion_arc v q k fun j hj => h j (hj.trans k.lt_succ_self)).trans <|
      .rel _ _ ⟨v, _, h k k.lt_succ_self, rfl, by rw [Nat.cast_succ, sub_sub]⟩

/-- Where just two drawn sides meet, the square after the one is in the region of that before the
other. -/
theorem sameRegion_turn {v : ℤ × ℤ} {d e : Fin 4} (hde : d ≠ e)
    (h : ∀ k, P.IsSide v k → k = d ∨ k = e) :
    P.SameRegion (squareAt v (d - 1)) (squareAt v e) := by
  have key := sameRegion_arc (P := P) v (d - 1) (d - 1 - e : Fin 4).val fun j hj hs => by
    have h1 : ∀ (a b : Fin 4) (j : Fin 4), a ≠ b → j.val < (a - 1 - b).val →
        ¬(a - 1 - j = a ∨ a - 1 - j = b) := by decide
    exact h1 d e (j : Fin 4) hde (by rw [Fin.val_natCast, Nat.mod_eq_of_lt (hj.trans (Fin.is_lt _))]
                                     exact hj) (h _ hs)
  rwa [Fin.cast_val_eq_self, sub_sub_cancel] at key

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- Where a route passes, just the sides by which it comes and leaves are drawn. -/
theorem eq_or_eq_of_isSide {v : ℤ × ℤ} {d e k : Fin 4} (hc : ∀ c, v ≠ P.crossingPoint c)
    (hde : d ≠ e) (hd : P.IsSide v d) (he : P.IsSide v e) (hk : P.IsSide v k) :
    k = d ∨ k = e := by
  rcases hP.sides_cases v with h | ⟨a, b, -, h⟩ | ⟨c, h⟩
  · exact absurd hd (h d)
  · rw [h] at hd he hk
    omega
  · exact absurd h (hc c)

/-- The regions on both sides of a route stay the same. -/
theorem sameRegion_route {v w : ℤ × ℤ} {l : List (Fin 4)} (h : P.IsRoute v l w) :
    ∀ d ∈ l.head?, ∀ e ∈ l.getLast?, P.SameRegion (squareAt v d) (squareAt w (e + 1)) ∧
      P.SameRegion (squareAt v (d - 1)) (squareAt w (e + 2)) := by
  induction h with
  | @single v d hs =>
    rintro a ha b hb
    obtain rfl : d = a := Option.some.inj ha
    obtain rfl : d = b := Option.some.inj hb
    rw [(squareAt_add v d).1, (squareAt_add v d).2]
    exact ⟨.refl _, .refl _⟩
  | @cons v w d e l hs hc hne hl ih =>
    rintro a ha b hb
    obtain rfl : d = a := Option.some.inj ha
    obtain ⟨h1, h2⟩ := ih e rfl b (by simpa using hb)
    have he : P.IsSide (v + axisVector d) e := by cases hl <;> assumption
    have hd := (isSide_add v d).2 hs
    have hex := fun k => hP.eq_or_eq_of_isSide (k := k) hc hne.symm hd he
    refine ⟨.trans ?_ h1, .trans ?_ h2⟩
    · have := sameRegion_turn (P := P) hne.symm hex
      rwa [show d + 2 - 1 = d + 1 by omega, (squareAt_add v d).1] at this
    · have := (sameRegion_turn (P := P) hne fun k hk => (hex k hk).symm).symm
      rwa [(squareAt_add v d).2] at this

/-- The first step from a crossing is along the arm. -/
theorem head?_routeDirections (x : Fin D.numCrossings × Fin 4) :
    (P.routeDirections x).head? = some (P.armDirection x) := by
  obtain ⟨c, s⟩ := x
  obtain ⟨o1, o2, o3⟩ := hP.column_order c
  obtain ⟨b1, b2, b3, b4⟩ := P.bottom_slots c
  have ht := hP.bottom_lt_top (c, s)
  suffices h : (P.halfDirections (c, s)).head? = some (P.armDirection (c, s)) by
    rw [routeDirections, List.append_assoc, List.head?_append, h]; rfl
  rcases P.slot_cases (c, s) with e | e | e | e <;>
    simp only [Prod.mk.injEq, true_and] at e <;> subst e <;>
    simp only [halfDirections, stubRow, armDirection, left_eq_add, add_right_inj, add_eq_left,
      Fin.reduceEq, ↓reduceIte, crossingPoint, abscissa, sub_self, Int.toNat_zero,
      List.replicate_zero, List.nil_append, Int.natAbs_zero, b1, b2, b3, b4, List.head?_append,
      List.head?_replicate, add_sub_cancel_left, Fin.reduceAdd, zero_add] at ht ⊢ <;>
    split_ifs <;> first | rfl | omega

/-- The last step into the crossing at the other end runs against its arm. -/
theorem getLast?_routeDirections (x : Fin D.numCrossings × Fin 4) :
    (P.routeDirections x).getLast? = some (P.armDirection (D.edge x) + 2) := by
  have h := head?_routeDirections hP (D.edge x)
  rw [routeDirections, List.append_assoc, List.head?_append] at h
  rw [routeDirections, List.getLast?_append, List.getLast?_map, List.getLast?_reverse]
  have hne : P.halfDirections (D.edge x) ≠ [] := (hP.isRoute_halfDirections _).ne_nil
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
  rw [hal] at h ⊢
  simp only [List.head?_cons, Option.some_or, Option.some.injEq] at h
  simp [h]

/-- **The corner after a slot is in the region of the corner before the other end of its edge.** -/
theorem sameRegion_sector (x : Fin D.numCrossings × Fin 4) :
    P.SameRegion (P.sectorSquare x)
      (P.sectorSquare ((D.edge x).1, (D.edge x).2 - 1)) := by
  have h := (sameRegion_route hP (hP.isRoute_routeDirections x) _ (hP.head?_routeDirections x) _
    (hP.getLast?_routeDirections x)).1
  simp only [sectorSquare, armDirection] at h ⊢
  rwa [show (D.edge x).2 - 1 - P.first (D.edge x).1 + 2 =
    (D.edge x).2 - P.first (D.edge x).1 + 2 + 2 + 1 by omega]

omit hP in
/-- A square is in the region of a white corner. -/
def HasWhite (P : D.Layout) (s : ℤ × ℤ) : Prop := ∃ k, P.SameRegion s (P.whiteSquare k)

omit hP in
/-- A square is in the region of a black corner. -/
def HasBlack (P : D.Layout) (s : ℤ × ℤ) : Prop := ∃ k, P.SameRegion s (P.blackSquare k)

omit hP in
/-- The square on one side of a side is in the region of a white corner and that on the other in
the region of a black one. -/
def HasCorners (P : D.Layout) (v : ℤ × ℤ) (d : Fin 4) : Prop :=
  HasWhite P (squareAt v d) ∧ HasBlack P (squareAt v (d - 1)) ∨
    HasBlack P (squareAt v d) ∧ HasWhite P (squareAt v (d - 1))

omit hP in
/-- The colours alternate round a crossing. -/
private theorem hasCorners_crossing (c : Fin D.numCrossings) (q : Fin 4) :
    HasCorners P (P.crossingPoint c) q := by
  have key : ∀ r : Fin 4, squareAt (P.crossingPoint c) r =
      P.sectorSquare (c, r + P.first c + 2) := fun r => by
    simp only [sectorSquare, armDirection]
    rw [show r + P.first c + 2 - P.first c + 2 = r by omega]
  rw [HasCorners, key, key, show q - 1 + P.first c + 2 = q + P.first c + 2 - 1 by omega]
  generalize q + P.first c + 2 = x
  fin_cases x
  exacts [.inr ⟨⟨(c, false), .refl _⟩, ⟨(c, false), .refl _⟩⟩,
    .inl ⟨⟨(c, true), .refl _⟩, ⟨(c, false), .refl _⟩⟩,
    .inr ⟨⟨(c, true), .refl _⟩, ⟨(c, true), .refl _⟩⟩,
    .inl ⟨⟨(c, false), .refl _⟩, ⟨(c, true), .refl _⟩⟩]

omit hP in
/-- Corners pass along a side. -/
private theorem hasCorners_add (v : ℤ × ℤ) (d : Fin 4) :
    HasCorners P (v + axisVector d) (d + 2) ↔ HasCorners P v d := by
  rw [HasCorners, show d + 2 - 1 = d + 1 by omega, (squareAt_add v d).1, (squareAt_add v d).2]
  exact ⟨fun h => h.symm.imp And.symm And.symm, fun h => h.symm.imp And.symm And.symm⟩

/-- Corners pass from one drawn side at a point to another. -/
private theorem hasCorners_turn {v : ℤ × ℤ} {d e : Fin 4} (hd : P.IsSide v d) (he : P.IsSide v e)
    (h : HasCorners P v d) : HasCorners P v e := by
  by_cases hc : ∃ c, v = P.crossingPoint c
  · obtain ⟨c, rfl⟩ := hc
    exact hasCorners_crossing c _
  rcases eq_or_ne d e with rfl | hde
  · exact h
  have hex := fun k => hP.eq_or_eq_of_isSide (k := k) (fun c h => hc ⟨c, h⟩) hde hd he
  have h1 := sameRegion_turn (P := P) hde hex
  have h2 := sameRegion_turn (P := P) hde.symm fun k hk => (hex k hk).symm
  exact h.symm.imp (fun g => ⟨g.2.imp fun _ hx => h1.symm.trans hx,
      g.1.imp fun _ hx => h2.trans hx⟩)
    fun g => ⟨g.2.imp fun _ hx => h1.symm.trans hx, g.1.imp fun _ hx => h2.trans hx⟩

/-- Both squares at a drawn side have corners. -/
theorem hasCorners_of_isSide {v : ℤ × ℤ} {d : Fin 4} (h : P.IsSide v d) : HasCorners P v d :=
  hP.side_induction hasCorners_crossing hasCorners_add
    (fun _ _ _ _ _ hd he => hasCorners_turn hP hd he) h

/-- **Every region has a corner.** -/
theorem exists_sameRegion_sector (hn : 0 < D.numCrossings) (s : ℤ × ℤ) :
    ∃ x, P.SameRegion s (P.sectorSquare x) := by
  let C : ℤ × ℤ → Prop := fun s => ∃ x, P.SameRegion s (P.sectorSquare x)
  have ofWhite : ∀ s, HasWhite P s → C s := fun s ⟨k, hk⟩ => ⟨_, hk⟩
  have ofBlack : ∀ s, HasBlack P s → C s := fun s ⟨k, hk⟩ => ⟨_, hk⟩
  have step : ∀ v d, C (squareAt v d) ↔ C (squareAt v (d - 1)) := fun v d => by
    by_cases hs : P.IsSide v d
    · rcases hasCorners_of_isSide hP hs with ⟨a, b⟩ | ⟨a, b⟩
      · exact iff_of_true (ofWhite _ a) (ofBlack _ b)
      · exact iff_of_true (ofBlack _ a) (ofWhite _ b)
    · have h : P.SameRegion (squareAt v d) (squareAt v (d - 1)) := .rel _ _ ⟨v, d, hs, rfl, rfl⟩
      exact ⟨fun g => g.imp fun _ hx => h.symm.trans hx, fun g => g.imp fun _ hx => h.trans hx⟩
  have hx : ∀ a b : ℤ, C (a + 1, b) ↔ C (a, b) := fun a b => by
    simpa [squareAt] using (step (a + 1, b) 1).symm
  have hy : ∀ a b : ℤ, C (a, b + 1) ↔ C (a, b) := fun a b => by
    simpa [squareAt] using step (a, b + 1) 0
  have hconst : ∀ a b : ℤ, C (a, b) ↔ C (0, 0) := by
    intro a b
    trans C (a, 0)
    · induction b using Int.induction_on with
      | zero => exact Iff.rfl
      | succ i ih => exact (hy a i).trans ih
      | pred i ih => exact ((hy a (-i - 1)).symm.trans (by rw [sub_add_cancel])).trans ih
    · induction a using Int.induction_on with
      | zero => exact Iff.rfl
      | succ i ih => exact (hx i 0).trans ih
      | pred i ih => exact ((hx (-i - 1) 0).symm.trans (by rw [sub_add_cancel])).trans ih
  have h0 : C (squareAt (P.crossingPoint ⟨0, hn⟩) 0) := by
    rcases hasCorners_crossing (P := P) ⟨0, hn⟩ 0 with ⟨a, -⟩ | ⟨a, -⟩
    · exact ofWhite _ a
    · exact ofBlack _ a
  exact (hconst s.1 s.2).2 ((hconst _ _).1 h0)

variable (h : D.IsAlternating)

/-- The white corners of one face are in one region. -/
theorem sameRegion_whiteSquare {k l : Fin D.numCrossings × Bool}
    (hkl : Relation.EqvGen (fun a b => (Frame.ofDiagram h).whiteNext a = b) k l) :
    P.SameRegion (P.whiteSquare k) (P.whiteSquare l) := by
  induction hkl with
  | rel a b hab =>
    subst hab
    set e := (Frame.ofDiagram h).under.symm a with he
    have ha : (Frame.ofDiagram h).under e = a := Equiv.apply_symm_apply _ _
    have hx := sameRegion_sector hP (Frame.overSlot e)
    rw [Frame.edge_ofDiagram h, ha] at hx
    refine SameRegion.symm ?_
    convert hx using 2
    · simp only [whiteSquare, Frame.whiteNext, Equiv.trans_apply, ← he, Frame.flip_apply,
        Frame.overSlot]
      cases e.2 <;> rfl
    · simp only [whiteSquare, Frame.underSlot]
      cases a.2 <;> rfl
  | refl a => exact .refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- The black corners of one face are in one region. -/
theorem sameRegion_blackSquare {k l : Fin D.numCrossings × Bool}
    (hkl : Relation.EqvGen (fun a b => (Frame.ofDiagram h).under a = b) k l) :
    P.SameRegion (P.blackSquare k) (P.blackSquare l) := by
  induction hkl with
  | rel a b hab =>
    subst hab
    have hx := sameRegion_sector hP (D.edge (Frame.overSlot a))
    rw [D.edge_edge, Frame.edge_ofDiagram h] at hx
    refine SameRegion.symm ?_
    convert hx using 2
    · simp only [blackSquare, Frame.underSlot]
    · simp only [blackSquare, Frame.overSlot]
      cases a.2 <;> rfl
  | refl a => exact .refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

omit hP in
/-- The two colours take up every corner. -/
theorem exists_corner_square (x : Fin D.numCrossings × Fin 4) :
    ∃ k, P.sectorSquare x = P.whiteSquare k ∨ P.sectorSquare x = P.blackSquare k := by
  obtain ⟨c, s⟩ := x
  fin_cases s
  exacts [⟨(c, false), .inr rfl⟩, ⟨(c, true), .inl rfl⟩, ⟨(c, true), .inr rfl⟩,
    ⟨(c, false), .inl rfl⟩]

end IsValid

end Canon.UnorientedDiagram.Layout
