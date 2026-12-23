/-
The boundary of a complex with the boundary of a surface drawn on it.
-/
import Canon.Lemmas.Links5.Proofs.SideSurface

/-!
# The boundary with a curve drawn on it

The arcs of a surface in the lakes are drawn on the boundary of the complex and cut it into pieces.
Glued along the segments of the edges and along the arcs the pieces are the boundary again.

## Main definitions

* `Links5.DrawnSurface`: the pieces of the lakes glued along segments and arcs.

## Main results

* `Links5.isFlagSurface_drawn`: it is a closed surface.
-/

open Equiv StateCircles FlagSurface
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

variable {C : PatternedComplex} (P : C.Pattern)

/-- The sides of the pieces of the lakes: segments, and arcs seen from one side. -/
def InLake : P.CutDart → Prop
  | .seg x => C.kind x.1 = .lake
  | .along p => C.kind p.1 = .lake
  | .beside _ => False

/-- The other segment of an edge at a segment, and the other side of an arc. -/
noncomputable def drawnMate : P.CutDart → P.CutDart
  | .seg x => .seg (P.mateGap x)
  | .along p => .along (P.arc p)
  | .beside p => .beside p

variable {P}

/-- Going across twice returns. -/
theorem drawnMate_drawnMate (u : P.CutDart) : drawnMate P (drawnMate P u) = u := by
  rcases u with x | p | p
  · exact congrArg CutDart.seg (P.mateGap_mateGap x)
  · exact congrArg CutDart.along (P.arc_arc p)
  · rfl

/-- The next side of a piece is in a lake. -/
theorem inLake_cutNext_iff (u : P.CutDart) : InLake P (P.cutNext u) ↔ InLake P u := by
  rcases u with x | p | p
  · by_cases h : x.2.1 < P.count x.1
    · rw [cutNext, dif_pos h]
      exact Iff.rfl
    · rw [cutNext, dif_neg h]
      exact Iff.of_eq (congrArg (· = RegionKind.lake) (C.kind_next x.1))
  · exact Iff.of_eq (congrArg (· = RegionKind.lake) (P.kind_arc p))
  · exact Iff.rfl

/-- The side across a side is in a lake. -/
theorem inLake_drawnMate_iff (hsep : C.HasSeparateCaps) (u : P.CutDart) :
    InLake P (drawnMate P u) ↔ InLake P u := by
  rcases u with x | p | p
  · refine ⟨fun h => ?_, fun h => hsep _ h⟩
    have := hsep _ h
    rwa [fst_mateGap, boundaryMate_boundaryMate] at this
  · exact Iff.of_eq (congrArg (· = RegionKind.lake) (P.kind_arc p))
  · exact Iff.rfl

variable (P) in
/-- The sides of the pieces of the lakes. -/
abbrev LakeSide : Type := {u // InLake P u}

/-- The next side of a piece of a lake. -/
def nextLake : Perm (LakeSide P) :=
  (P.cutRot * P.cutFlipPerm).subtypePerm fun u => by
    show InLake P (P.cutNext (P.cutFlip (P.cutFlip u))) ↔ _
    rw [P.cutFlip_cutFlip, inLake_cutNext_iff]

variable (hsep : C.HasSeparateCaps)

/-- The side across a side. -/
noncomputable def mateLake : Perm (LakeSide P) :=
  (Function.Involutive.toPerm _ drawnMate_drawnMate).subtypePerm (inLake_drawnMate_iff hsep)

/-- The next side of a piece, in the complex cut along the surface. -/
@[simp]
theorem val_nextLake (u : LakeSide P) : (nextLake u).1 = P.cutNext u.1 :=
  congrArg P.cutNext (P.cutFlip_cutFlip u.1)

/-- The side across, in the complex cut along the surface. -/
@[simp]
theorem val_mateLake (u : LakeSide P) : (mateLake hsep u).1 = drawnMate P u.1 := rfl

/-- Going across twice returns. -/
theorem mateLake_mateLake (u : LakeSide P) : mateLake hsep (mateLake hsep u) = u :=
  Subtype.ext (drawnMate_drawnMate u.1)

/-- A side is glued to another one. -/
theorem mateLake_ne (u : LakeSide P) : mateLake hsep u ≠ u := by
  rintro e
  replace e := congrArg Subtype.val e
  obtain ⟨x | p | p, h⟩ := u
  · exact boundaryMate_ne (by rw [show C.kind x.1 = .lake from h]; decide)
      (congrArg Sigma.fst (CutDart.seg.inj e))
  · exact P.arc_ne p (CutDart.along.inj e)
  · exact h.elim

/-- The changes of the flags of the pieces of the lakes. -/
noncomputable def drawnChanges : Fin 3 → Perm (LakeSide P × Bool) :=
  ![endChange _, cornerChange nextLake, mateChange _ (mateLake_mateLake hsep)]

variable (P) in
/-- The boundary of the complex with the boundary of the surface drawn on it. -/
abbrev DrawnSurface : Type := FlagSpace (drawnChanges (P := P) hsep)

/-- **The pieces of the lakes make a closed surface.** -/
theorem isFlagSurface_drawn : IsFlagSurface (endChange (LakeSide P)) (cornerChange nextLake)
    (mateChange _ (mateLake_mateLake hsep)) where
  __ := isBorderedSurface_darts (mateLake_mateLake hsep)
  ne₂ φ e := mateLake_ne hsep φ.1 ((mateChange_eq_self_iff _).1 e)

end Links5
