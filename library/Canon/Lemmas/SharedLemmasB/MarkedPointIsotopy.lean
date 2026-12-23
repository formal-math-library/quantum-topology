/-
Marked surfaces, with chosen marked points and with marked points up to isotopy.
-/
import Canon.Skein.OrientedMarkedSurface

/-!
# Marked points up to isotopy

A marked surface (`Skein.MarkedSurface`) has a chosen set of marked points; for Fock and Goncharov
(`OrientedMarkedSurface`) this set counts up to isotopy only, and the surface is compact and
connected.  On a compact connected surface the second notion is the quotient of the first by the
isotopies of the marked points.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB.MarkedPointIsotopy

universe u

variable {F : Type u} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [CompactSpace F]

/-- The marked surface up to isotopy of its marked points, for a compact connected surface. -/
def ofMarked [h : ConnectedSpace F] (M : Σ B : Set F, Skein.MarkedSurface F B) :
    OrientedMarkedSurface F :=
  .ofRepresentative (B := M.1) ⟨M.2, h⟩

variable [ConnectedSpace F]

/-- Every marked surface of Fock and Goncharov is given by a chosen set of marked points. -/
theorem ofMarked_surjective : Function.Surjective (ofMarked (F := F)) := by
  rintro ⟨o, q, -, -⟩
  induction q using Quotient.inductionOn with
  | h B => exact ⟨⟨B.1, o, B.2.1, B.2.2⟩, rfl⟩

/-- **Two marked surfaces agree up to isotopy of the marked points exactly when their orientations
agree and an isotopy of the surface carries the marked points of one onto those of the other.** -/
theorem ofMarked_eq_iff {M M' : Σ B : Set F, Skein.MarkedSurface F B} :
    ofMarked M = ofMarked M' ↔
      M.2.orientation = M'.2.orientation ∧ Skein.AmbientIsotopic (𝓡∂ 2) M.1 M'.1 := by
  unfold ofMarked OrientedMarkedSurface.ofRepresentative
  rw [OrientedMarkedSurface.mk.injEq, Quotient.eq]
  rfl

end SharedLemmasB.MarkedPointIsotopy
