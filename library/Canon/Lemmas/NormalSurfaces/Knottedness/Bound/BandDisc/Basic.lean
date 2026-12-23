/-
Open discs of a two-sided surface whose rims lie beside parallel sheets.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.InwardGap
import Canon.Lemmas.NormalSurfaces.Knottedness.NormalCarrier

/-!
# Band discs

A set of whole curves of a two-sided surface is an open piece of it: its inner points are those with
all their sides in the set, and the sides between two of its curves join them. A band disc is such a
piece, connected and of open Euler characteristic one, beside whose frontier sides runs a strip, on
the upper side, to the sheet above. The sheet above is disjoint from the piece at the rim, and the
piece meets the lakes in few arcs and marks: twice the arcs and the inner crossings are at most
three. Pushing such a piece into the gap gives a disc of the cut complex.

## Main definitions

* `PatternedComplex.Pattern.upperGap`: the gap to which a point turns its upper side.
* `PatternedComplex.Pattern.IsInner`, `IsRim`, `IsFrontier`: points of a set of curves.
* `PatternedComplex.Pattern.openEuler`: the open Euler characteristic of a set of curves.
* `PatternedComplex.Pattern.IsBandDisc`: the band discs.
* `PatternedComplex.Pattern.HasParallelAbove`: a neighbour of the same type on the upper side.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool)

/-- The gap on the upper side of a point: after it where the dart crosses upwards, else before. -/
def upperGap (p : Point P.count) : Place P.count :=
  if s p then p.place else P.gapBefore p

variable (A : Point P.count → Prop)

/-- The point of the surface has all its sides in the set. -/
def IsInner (p : Point P.count) : Prop :=
  ∀ q, circleSetoid P.flipPoint P.gluePoint p q → A q

/-- The point of the surface has sides in the set and sides outside it. -/
def IsRim (p : Point P.count) : Prop :=
  (∃ q, circleSetoid P.flipPoint P.gluePoint p q ∧ A q) ∧
    ∃ q, circleSetoid P.flipPoint P.gluePoint p q ∧ ¬ A q

/-- A side in the set whose other side is outside. -/
def IsFrontier (p : Point P.count) : Prop :=
  A p ∧ ¬ A (P.gluePoint p)

/-- Inner points, less the sides between two curves of the set, plus its curves; the lake sides
and their points are left out. -/
noncomputable def openEuler : ℤ :=
  (Nat.card (Quotient ((circleSetoid P.flipPoint P.gluePoint).comap
      (Subtype.val : {p // A p ∧ P.IsInner A p ∧
        ∀ q, circleSetoid P.flipPoint P.gluePoint p q → C.kind q.1 = .glued} → _))) : ℤ) -
    Nat.card (Quotient ((circleSetoid P.arc P.gluePoint).comap
      (Subtype.val : {p // A p ∧ C.kind p.1 = .glued ∧ A (P.gluePoint p)} → _))) +
    Nat.card (Quotient ((circleSetoid P.arc P.flipPoint).comap (Subtype.val : {p // A p} → _)))

/-- One step inside the set: along a curve, or to the other side of a side within it. -/
def IsPieceStep (p q : Point P.count) : Prop :=
  A p ∧ A q ∧ (q = P.arc p ∨ q = P.flipPoint p ∨ q = P.gluePoint p)

/-- Twice the arcs of the set in the lakes: the ends of its lake sides on the rim. -/
noncomputable def lakeEnds : ℕ :=
  Nat.card {p // A p ∧ C.kind p.1 = .lake ∧ P.IsRim A p}

/-- The marks crossed inside the set, each seen from two lakes. -/
noncomputable def innerMarks : ℕ :=
  Nat.card {p // A p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner A p} / 2

/-- A band disc on the upper side. -/
structure IsBandDisc : Prop where
  /-- Whole curves: the set follows the arcs. -/
  arc : ∀ p, A (P.arc p) ↔ A p
  /-- Whole curves: the set follows the flips. -/
  flip : ∀ p, A (P.flipPoint p) ↔ A p
  /-- The set has a frontier. -/
  exists_frontier : ∃ p, P.IsFrontier A p
  /-- The piece is connected. -/
  connected : ∀ p q, A p → A q → Relation.EqvGen (P.IsPieceStep A) p q
  /-- The open piece has Euler characteristic one. -/
  openEuler_eq : P.openEuler A = 1
  /-- Beside a frontier side runs a strip on the upper side. -/
  strip : ∀ p, P.IsFrontier A p → P.IsStrip (P.upperGap s p)
  /-- The sheet above the rim does not face the piece. -/
  apart : ∀ p q, P.IsRim A p → A q → P.upperGap s p = P.upperGap s q → q = p
  /-- Few arcs in the lakes and few marks crossed. -/
  crossings_le : P.lakeEnds A + P.innerMarks A ≤ 3

/-- The neighbour on the upper side is there and has the type of the point: the surface runs
parallel there. -/
def HasParallelAbove (p : Point P.count) : Prop :=
  ∃ q, q ≠ p ∧ (q.place = P.upperGap s p ∨ P.gapBefore q = P.upperGap s p) ∧
    P.curveType q = P.curveType p

variable {P s A}

/-- A point of the set is inner or on the rim. -/
theorem isInner_or_isRim {p : Point P.count} (hp : A p) : P.IsInner A p ∨ P.IsRim A p :=
  Classical.or_iff_not_imp_left.2 fun h =>
    ⟨⟨p, Setoid.refl' _ p, hp⟩, by simpa [IsInner] using h⟩

/-- An inner point is not on the rim. -/
theorem IsInner.not_isRim {p : Point P.count} (h : P.IsInner A p) : ¬ P.IsRim A p :=
  fun ⟨_, q, hq, hn⟩ => hn (h q hq)

/-- Being inner belongs to the point of the surface. -/
theorem isInner_congr {p q : Point P.count} (h : circleSetoid P.flipPoint P.gluePoint p q) :
    P.IsInner A p ↔ P.IsInner A q :=
  ⟨fun e w hw => e w (Setoid.trans' _ h hw),
    fun e w hw => e w (Setoid.trans' _ (Setoid.symm' _ h) hw)⟩

/-- What flips and gluing keep holds of all sides at a point of the surface. -/
theorem of_circleSetoid_of_step {T : Point P.count → Prop}
    (step : ∀ x, T x → T (P.flipPoint x) ∧ T (P.gluePoint x)) {p q : Point P.count}
    (h : circleSetoid P.flipPoint P.gluePoint p q) (hp : T p) : T q :=
  (Iff.of_eq (circleSetoid_le (r := Setoid.ker T)
    (fun x => propext ⟨fun e => (step x e).1,
      fun e => P.flipPoint_flipPoint x ▸ (step _ e).1⟩)
    (fun x => propext ⟨fun e => (step x e).2,
      fun e => P.gluePoint_gluePoint x ▸ (step _ e).2⟩) h)).1 hp

/-- Being on the rim belongs to the point of the surface. -/
theorem isRim_congr {p q : Point P.count} (h : circleSetoid P.flipPoint P.gluePoint p q) :
    P.IsRim A p ↔ P.IsRim A q :=
  ⟨fun ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ =>
      ⟨⟨a, Setoid.trans' _ (Setoid.symm' _ h) ha, ha'⟩, b,
        Setoid.trans' _ (Setoid.symm' _ h) hb, hb'⟩,
    fun ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ =>
      ⟨⟨a, Setoid.trans' _ h ha, ha'⟩, b, Setoid.trans' _ h hb, hb'⟩⟩

/-- A frontier side is in a glued region. -/
theorem IsFrontier.kind_eq {p : Point P.count} (h : P.IsFrontier A p) : C.kind p.1 = .glued := by
  by_contra hk
  exact h.2 (by rw [P.gluePoint_eq_self hk]; exact h.1)

/-- The end of a frontier side is on the rim. -/
theorem IsFrontier.isRim {p : Point P.count} (h : P.IsFrontier A p) : P.IsRim A p :=
  ⟨⟨p, Setoid.refl' _ p, h.1⟩, _, circleSetoid_right _ _ p, h.2⟩

/-- The upper side of a point that the dart crosses upwards is the gap after it. -/
theorem upperGap_of_up {p : Point P.count} (h : s p = true) : P.upperGap s p = p.place :=
  if_pos h

/-- The upper side of a point that the dart crosses downwards is the gap before it. -/
theorem upperGap_of_down {p : Point P.count} (h : s p = false) : P.upperGap s p = P.gapBefore p :=
  if_neg (by simp [h])

/-- The upper side of a point is on its dart. -/
theorem fst_upperGap (p : Point P.count) : (P.upperGap s p).1 = p.1 := by
  cases h : s p
  · rw [upperGap_of_down h]; rfl
  · rw [upperGap_of_up h]; rfl

/-- A point is told by its upper gap and its direction. -/
theorem eq_of_upperGap {p q : Point P.count} (he : P.upperGap s p = P.upperGap s q)
    (hd : s p = s q) : p = q := by
  cases h : s p
  · rw [upperGap_of_down h, upperGap_of_down (hd ▸ h)] at he
    obtain ⟨h1, h2⟩ := (P.gapBefore_eq_iff).1 he
    exact Point.ext_val (h1.trans rfl) h2
  · rw [upperGap_of_up h, upperGap_of_up (hd ▸ h)] at he
    exact Point.ext_val (congrArg (·.1) he)
      (by simpa [Point.place] using congrArg (fun x : Place P.count => x.2.1) he)

/-- The upper side of a point seen from the other end of its edge. -/
theorem upperGap_flipPoint (hs : P.IsCoorientation s) (p : Point P.count) :
    P.upperGap s (P.flipPoint p) = P.flipGap (P.upperGap s p) := by
  cases h : s p
  · rw [upperGap_of_down h, upperGap_of_up (by rw [hs.flip, h]; rfl), flipGap_gapBefore]
  · rw [upperGap_of_up h, upperGap_of_down (by rw [hs.flip, h]; rfl), flipGap_place]

/-- The upper side of a point seen from the glued region. -/
theorem upperGap_gluePoint (hs : P.IsCoorientation s) {p : Point P.count}
    (hp : C.kind p.1 = .glued) : P.upperGap s (P.gluePoint p) = P.glueGap (P.upperGap s p) := by
  have h1 := p.2.2
  have h2 : P.count (C.glue p.1) = P.count p.1 := P.count_glue _
  cases h : s p
  · rw [upperGap_of_down h, upperGap_of_up (by rw [hs.glue p hp, h]; rfl)]
    refine Place.ext_val (by simp [Point.place, gapBefore]) ?_
    simp only [glueGap, reverseGap, gapBefore, Point.place, Fin.val_castSucc, Fin.val_succ,
      P.val_gluePoint hp]
    omega
  · rw [upperGap_of_up h, upperGap_of_down (by rw [hs.glue p hp, h]; rfl)]
    refine Place.ext_val (by simp [Point.place, gapBefore]) ?_
    simp only [glueGap, reverseGap, gapBefore, Point.place, Fin.val_castSucc, Fin.val_succ,
      P.val_gluePoint hp]
    omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
