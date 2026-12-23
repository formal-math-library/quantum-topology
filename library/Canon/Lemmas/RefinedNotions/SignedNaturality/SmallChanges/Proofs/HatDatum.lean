/-
Paths over marked surfaces without discs of low index for the hat flavour, and curves of them.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.RegularTheory
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.PositiveLimits
import Canon.StatementNotions.SignedPerturbation

/-!
# Curves of paths without low discs

The small changes of the analytic choices of a vertex lead through paths that need not be regular.
For the hat flavour only those discs of such a path have positive index into which a strip that
avoids the basepoint can break.  Two of these paths are joined when they are the ends of a finite
sequence of continuous curves of such paths, each with one choice of the data.

## Main definitions

* `RefinedNotions.SignedNaturality.HasNoLowHatDiscs`: the condition on a path over a marked surface.
* `RefinedNotions.SignedNaturality.HatDatum`: such a path, with data.
* `RefinedNotions.SignedNaturality.HatDatum.IsStep`: one curve, or a change of the data.
* `RefinedNotions.SignedNaturality.HatDatum.IsJoined`: a sequence of steps.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality StatementNotions
open FurtherProofs.FloerNaturality

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} (S : Set D.Generator) (m : Fin D.k)

/-- Between the generators in `S` the path over a marked surface has no low discs into which a strip
can break that avoids the basepoint with the number `m`. -/
def HasNoLowHatDiscs (Z : MarkedSurface D.Surface) (P : SurfacePath D Z) : Prop :=
  HasNoLowDiscs .hat (range ∘ (markedDiagram D Z).lower) (range ∘ (markedDiagram D Z).upper)
    ((markedDiagram D Z).w m) (Subtype.val '' (markedGenerator D Z '' S)) P

variable {S m} in
/-- Paths whose discs have positive index have no low discs. -/
theorem HasNoLowHatDiscs.of_isPositivePath {Z : MarkedSurface D.Surface} {P : SurfacePath D Z}
    (h : IsPositivePath (D := markedDiagram D Z) (markedGenerator D Z '' S) P) :
    HasNoLowHatDiscs S m Z P := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ μ hμ₀ hμ - u hu
  by_contra! ⟨z, hz⟩
  exact absurd (h.one_le x hx y hy φ μ hμ u hu ⟨z, StripPath.bottomPoint, fun e =>
    hz (e.trans (hu.2.choose.1 _ rfl))⟩) (not_le.2 (hμ₀.trans_lt one_pos))

/-- A path over a marked surface without low discs for the hat flavour. -/
structure HatDatum where
  /-- The marked surface. -/
  surface : MarkedSurface D.Surface
  /-- The data. -/
  data : AnalyticData D
  /-- The path. -/
  path : SurfacePath D surface
  /-- It is a path of the data. -/
  isPath : (markedData surface data).IsPath path
  /-- It has no low discs. -/
  hasNoLowHatDiscs : HasNoLowHatDiscs S m surface path

namespace HatDatum

variable {S m}

/-- The two are members of one continuous curve, or one path for two choices of the data. -/
inductive IsStep : HatDatum S m → HatDatum S m → Prop
  /-- Two members of a continuous curve, if the members between them have no low discs. -/
  | curve (c : ℝ → MarkedSurface D.Surface) (A : AnalyticData D) (P : ∀ t, SurfacePath D (c t))
      (hP : ∀ t₀, IsContinuousCurve A.nearDiagonal (fun t => c (t₀ + t)) fun t => P (t₀ + t))
      (hA : ∀ t, (markedData (c t) A).IsPath (P t)) (t t' : ℝ)
      (h : ∀ s ∈ uIcc t t', HasNoLowHatDiscs S m (c s) (P s)) :
      IsStep ⟨c t, A, P t, hA t, h t left_mem_uIcc⟩ ⟨c t', A, P t', hA t', h t' right_mem_uIcc⟩
  /-- One path with other data. -/
  | data (Z : MarkedSurface D.Surface) (A A' : AnalyticData D) (P : SurfacePath D Z)
      (hA : (markedData Z A).IsPath P) (hA' : (markedData Z A').IsPath P)
      (h : HasNoLowHatDiscs S m Z P) : IsStep ⟨Z, A, P, hA, h⟩ ⟨Z, A', P, hA', h⟩

/-- They are joined by steps. -/
def IsJoined (p q : HatDatum S m) : Prop := Relation.ReflTransGen IsStep p q

/-- Steps can be reversed. -/
theorem IsStep.symm {p q : HatDatum S m} (h : IsStep p q) : IsStep q p := by
  cases h with
  | curve c A P hP hA t t' h => exact .curve c A P hP hA t' t fun s hs => h s (uIcc_comm t' t ▸ hs)
  | data Z A A' P hA hA' h => exact .data Z A' A P hA' hA h

/-- Joined paths are joined in the other order. -/
theorem IsJoined.symm {p q : HatDatum S m} (h : p.IsJoined q) : q.IsJoined p :=
  have : Std.Symm (IsStep (S := S) (m := m)) := ⟨fun _ _ => IsStep.symm⟩
  Std.Symm.symm (r := Relation.ReflTransGen IsStep) _ _ h

end HatDatum

end RefinedNotions.SignedNaturality

end
