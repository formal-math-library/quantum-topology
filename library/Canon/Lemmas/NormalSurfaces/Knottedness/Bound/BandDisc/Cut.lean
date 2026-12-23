/-
Band discs that may be cut along some of their own sides.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Basic
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered

/-!
# Cut band discs

A piece of a two-sided surface may be cut along some sides between two of its curves. Such a side is
a frontier side seen from both curves. The piece is then given by its curves and by the sides that
it keeps, which it holds whole. Cut out, it is a surface with boundary; it is a cut band disc when
that surface is a disc and the rest of a band disc holds. A side in a lake that is not kept has a
strip in the lake and is a frontier side too.

## Main definitions

* `PatternedComplex.Pattern.pieceGlue`: the gluing of the cut out piece.
* `PatternedComplex.Pattern.pieceEuler`: its Euler characteristic.
* `PatternedComplex.Pattern.IsCutRim`, `PatternedComplex.Pattern.IsCutBandDisc`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool)
  (A I : Point P.count → Prop)

open Classical in
/-- The gluing of the cut out piece: only the sides kept are glued. -/
noncomputable def pieceGlue (p : Point P.count) : Point P.count :=
  if I p then P.gluePoint p else p

/-- The Euler characteristic of the cut out piece, its boundary included. -/
noncomputable def pieceEuler : ℤ :=
  (Nat.card (Quotient ((circleSetoid P.flipPoint (P.pieceGlue I)).comap
      (Subtype.val : {p // A p} → _))) : ℤ) -
    Nat.card (Quotient ((circleSetoid P.arc (P.pieceGlue I)).comap
      (Subtype.val : {p // A p} → _))) +
    Nat.card (Quotient ((circleSetoid P.arc P.flipPoint).comap (Subtype.val : {p // A p} → _)))

/-- The point of the surface is an end of a side at which the piece is cut out. -/
def IsCutRim (p : Point P.count) : Prop :=
  ∃ q, circleSetoid P.flipPoint P.gluePoint p q ∧ A q ∧ ¬ I q

/-- A band disc on the upper side, perhaps cut along sides of its own. -/
structure IsCutBandDisc : Prop where
  /-- Whole curves: the set follows the arcs. -/
  arc : ∀ p, A (P.arc p) ↔ A p
  /-- Whole curves: the set follows the flips. -/
  flip : ∀ p, A (P.flipPoint p) ↔ A p
  /-- A side kept lies between curves of the piece. -/
  mem : ∀ p, I p → A p ∧ A (P.gluePoint p)
  /-- A side is kept whole. -/
  side_arc : ∀ p, I (P.arc p) ↔ I p
  /-- A side is kept from both curves. -/
  side_glue : ∀ p, I (P.gluePoint p) ↔ I p
  /-- The piece has a frontier. -/
  exists_frontier : ∃ p, A p ∧ ¬ I p
  /-- The cut out piece is connected. -/
  connected : ∀ p q, A p → A q → Relation.EqvGen
    (fun a b => A a ∧ (b = P.arc a ∨ b = P.flipPoint a ∨ b = P.pieceGlue I a)) p q
  /-- The cut out piece has Euler characteristic one. -/
  pieceEuler_eq : P.pieceEuler A I = 1
  /-- Beside a frontier side runs a strip on the upper side. -/
  strip : ∀ p, A p → ¬ I p → P.IsStrip (P.upperGap s p)
  /-- The sheet above the rim does not face the piece. -/
  apart : ∀ p q, A p → P.IsCutRim A I p → A q → P.upperGap s p = P.upperGap s q → q = p
  /-- Few arcs in the lakes and few marks crossed: the kept lake ends on the rim and half the
  marked ones off it are at most three. -/
  crossings_le : Nat.card {p // A p ∧ C.kind p.1 = .lake ∧ I p ∧ P.IsCutRim A I p} +
    Nat.card {p // A p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ ¬ P.IsCutRim A I p} / 2 ≤ 3

variable {P s A I}

/-- Being on the rim belongs to the point of the surface. -/
theorem isCutRim_congr {p q : Point P.count} (h : circleSetoid P.flipPoint P.gluePoint p q) :
    P.IsCutRim A I p ↔ P.IsCutRim A I q :=
  ⟨fun ⟨a, ha, ha'⟩ => ⟨a, Setoid.trans' _ (Setoid.symm' _ h) ha, ha'⟩,
    fun ⟨a, ha, ha'⟩ => ⟨a, Setoid.trans' _ h ha, ha'⟩⟩

namespace IsCutBandDisc

variable (h : P.IsCutBandDisc s A I)
include h

/-- The two ends of a frontier side are frontier. -/
theorem frontier_arc {p : Point P.count} (hp : A p ∧ ¬ I p) : A (P.arc p) ∧ ¬ I (P.arc p) :=
  ⟨(h.arc p).2 hp.1, fun e => hp.2 ((h.side_arc p).1 e)⟩

/-- Off the rim all sides at a point of the piece are kept. -/
theorem side_of_not_isCutRim {p : Point P.count} (hA : A p) (hp : ¬ P.IsCutRim A I p)
    {q : Point P.count} (hq : circleSetoid P.flipPoint P.gluePoint p q) : I q := by
  have key : ∀ a b, circleSetoid P.flipPoint P.gluePoint a b →
      circleSetoid P.flipPoint P.gluePoint p a → (A a ↔ A b) := by
    intro a b hab
    induction hab with
    | rel a b e =>
      intro hpa
      rcases e with rfl | rfl
      · exact (h.flip a).symm
      · refine ⟨fun ha => (h.mem a (by_contra fun hn => hp ⟨a, hpa, ha, hn⟩)).2, fun hb => ?_⟩
        exact (h.mem a ((h.side_glue a).1 (by_contra fun hn =>
          hp ⟨_, Setoid.trans' _ hpa (circleSetoid_right _ _ a), hb, hn⟩))).1
    | refl a => exact fun _ => Iff.rfl
    | symm a b hab ih =>
      exact fun hpb => (ih (Setoid.trans' _ hpb (Setoid.symm' _ hab))).symm
    | trans a b c hab _ ih ih' =>
      exact fun hpa => (ih hpa).trans (ih' (Setoid.trans' _ hpa hab))
  exact by_contra fun hn => hp ⟨q, hq, (key p q hq (Setoid.refl' _ p)).1 hA, hn⟩

end IsCutBandDisc

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
