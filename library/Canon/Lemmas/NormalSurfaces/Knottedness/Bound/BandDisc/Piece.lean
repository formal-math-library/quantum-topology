/-
The surface with boundary cut out by a band disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent
import Canon.Lemmas.NormalSurfaces.Knottedness.CutSphere

/-!
# The cut out piece of a band disc

The curves of a cut band disc, glued along the sides that it keeps, are a connected surface with
boundary of Euler characteristic one. Its boundary consists of the frontier sides and the sides in
the lakes.

## Main definitions

* `PatternedComplex.Pattern.IsCutBandDisc.gluePerm`: the gluing along the sides kept.
* `PatternedComplex.Pattern.IsCutBandDisc.pieceArc`, `pieceFlip`, `pieceCross`: the three
  involutions on the points of the piece.

## Main results

* `PatternedComplex.Pattern.IsCutBandDisc.isBorderedSurface_piece`, `isConnected_piece`,
  `eulerChar_piece`, `pieceCross_eq_self_iff`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A I : Point P.count → Prop}

namespace IsCutBandDisc

variable (h : P.IsCutBandDisc s A I)
include h

/-- Gluing twice along the sides kept does nothing. -/
theorem pieceGlue_pieceGlue (p : Point P.count) : P.pieceGlue I (P.pieceGlue I p) = p := by
  by_cases hp : I p
  · simp [pieceGlue, hp, (h.side_glue p).2 hp, P.gluePoint_gluePoint]
  · simp [pieceGlue, hp]

/-- The gluing along the sides kept, as a permutation of the points. -/
noncomputable def gluePerm : Perm (Point P.count) :=
  Function.Involutive.toPerm (P.pieceGlue I) h.pieceGlue_pieceGlue

/-- The gluing along the sides kept keeps the piece. -/
theorem gluePerm_mem_iff (p : Point P.count) : A (h.gluePerm p) ↔ A p := by
  show A (P.pieceGlue I p) ↔ A p
  by_cases hp : I p
  · simp [pieceGlue, hp, (h.mem p hp).1, (h.mem p hp).2]
  · simp [pieceGlue, hp]

/-- Changing the end within the piece. -/
noncomputable def pieceArc : Perm {p : Point P.count // A p} :=
  P.arc.subtypePerm (p := fun x => x ∈ {p | A p}) h.arc

/-- Changing the side within the piece. -/
noncomputable def pieceFlip : Perm {p : Point P.count // A p} :=
  P.flipPoint.subtypePerm (p := fun x => x ∈ {p | A p}) h.flip

/-- Changing the curve within the piece, across the sides kept. -/
noncomputable def pieceCross : Perm {p : Point P.count // A p} :=
  h.gluePerm.subtypePerm (p := fun x => x ∈ {p | A p}) h.gluePerm_mem_iff

/-- Changing the curve, on a point. -/
theorem coe_pieceCross (p : {p // A p}) : (h.pieceCross p).1 = P.pieceGlue I p.1 :=
  rfl

/-- The boundary of the piece: the frontier sides and the sides in the lakes. -/
theorem pieceCross_eq_self_iff (p : {p // A p}) :
    h.pieceCross p = p ↔ ¬ I p.1 ∨ C.kind p.1.1 = .lake := by
  rw [Subtype.ext_iff, coe_pieceCross]
  by_cases hp : I p.1
  · simp only [pieceGlue, hp, if_true, not_true, false_or]
    constructor
    · intro e
      cases hk : C.kind p.1.1 with
      | glued => exact absurd (congrArg Sigma.fst e) (by simpa using (C.glue_ne_iff _).2 hk)
      | lake => rfl
      | cap =>
        have := P.count_eq_zero_of_cap p.1.1 hk
        have := p.1.2.2
        omega
    · exact fun hk => P.gluePoint_eq_self (by rw [hk]; decide)
  · simp [pieceGlue, hp]

/-- **The cut out piece is a surface with boundary.** -/
theorem isBorderedSurface_piece :
    IsBorderedSurface h.pieceArc h.pieceFlip h.pieceCross := by
  have hb : IsBorderedSurface P.arc P.flipPoint h.gluePerm :=
    { P.isBorderedSurface with
      invol₂ := h.pieceGlue_pieceGlue
      comm := fun p => by
        show P.arc (P.pieceGlue I p) = P.pieceGlue I (P.arc p)
        by_cases hp : I p
        · simp [pieceGlue, hp, (h.side_arc p).2 hp, P.arc_gluePoint]
        · simp [pieceGlue, hp, mt (h.side_arc p).1 hp]
      ne₀₂ := fun p => by
        show P.arc p ≠ P.pieceGlue I p
        by_cases hp : I p
        · simp only [pieceGlue, if_pos hp]
          exact P.isBorderedSurface.ne₀₂ p
        · simp only [pieceGlue, if_neg hp]
          exact P.arc_ne p }
  exact hb.subtypePerm _ _ _

/-- **The cut out piece is connected.** -/
theorem isConnected_piece :
    FlagSurface.IsConnected h.pieceArc h.pieceFlip h.pieceCross := by
  intro u v
  have key : ∀ a b, Relation.EqvGen
      (fun a b => A a ∧ (b = P.arc a ∨ b = P.flipPoint a ∨ b = P.pieceGlue I a)) a b →
      (A a ↔ A b) ∧ ∀ (ha : A a) (hb : A b),
        flagSetoid h.pieceArc h.pieceFlip h.pieceCross ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b hab
    induction hab with
    | rel a b e =>
      obtain ⟨ha, rfl | rfl | rfl⟩ := e
      · exact ⟨iff_of_true ha ((h.arc a).2 ha), fun ha _ =>
          flagSetoid_apply₀ h.pieceArc h.pieceFlip h.pieceCross ⟨a, ha⟩⟩
      · exact ⟨iff_of_true ha ((h.flip a).2 ha), fun ha _ =>
          flagSetoid_apply₁ h.pieceArc h.pieceFlip h.pieceCross ⟨a, ha⟩⟩
      · exact ⟨iff_of_true ha ((h.gluePerm_mem_iff a).2 ha), fun ha _ =>
          flagSetoid_apply₂ h.pieceArc h.pieceFlip h.pieceCross ⟨a, ha⟩⟩
    | refl a => exact ⟨Iff.rfl, fun _ _ => Setoid.refl' _ _⟩
    | symm a b _ ih => exact ⟨ih.1.symm, fun hb ha => Setoid.symm' _ (ih.2 ha hb)⟩
    | trans a b c _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun ha hc =>
        Setoid.trans' _ (ih.2 ha (ih.1.1 ha)) (ih'.2 (ih.1.1 ha) hc)⟩
  exact (key _ _ (h.connected u.1 v.1 u.2 v.2)).2 u.2 v.2

/-- **The cut out piece has Euler characteristic one.** -/
theorem eulerChar_piece : FlagSurface.eulerChar h.pieceArc h.pieceFlip h.pieceCross = 1 := by
  have e₁ : circleSetoid h.pieceFlip h.pieceCross =
      (circleSetoid P.flipPoint (P.pieceGlue I)).comap Subtype.val :=
    FlagMove.circleSetoid_subtypePerm _ h.gluePerm_mem_iff
  have e₂ : circleSetoid h.pieceArc h.pieceCross =
      (circleSetoid P.arc (P.pieceGlue I)).comap Subtype.val :=
    FlagMove.circleSetoid_subtypePerm _ h.gluePerm_mem_iff
  have e₃ : circleSetoid h.pieceArc h.pieceFlip =
      (circleSetoid P.arc P.flipPoint).comap Subtype.val :=
    FlagMove.circleSetoid_subtypePerm _ _
  simp only [FlagSurface.eulerChar, numCircles, e₁, e₂, e₃]
  exact h.pieceEuler_eq

end IsCutBandDisc

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
