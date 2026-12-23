import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Inclusion

/-!
# The inclusion of chord diagrams into closed Jacobi diagrams

A chord diagram is a closed Jacobi diagram without internal vertices, and the four-term relations
follow from STU. So the spaces of framed chord diagrams map into the spaces of closed diagrams.

## Main definitions

* `Canon.FiniteType.FramedChordSpace.toClosedJacobiSpace`: the map `λ : A_n(X) → C_n(X)`.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram

variable (R : Type*) [CommRing R] {X : Skeleton} {n : ℕ}

/-- The class of a chord diagram among the closed Jacobi diagrams: its chord ends are the vertices
on the skeleton, its chords the edges, and there are no internal vertices. -/
def ChordDiagram.toClosedJacobiSpace (D : ChordDiagram X n) : ClosedJacobiSpace R X :=
  Quotient.liftOn D
    (fun w => JacobiModule.mk w.toJacobiDiagram w.hasNoClosedComponent_toJacobiDiagram)
    fun _ _ h => h.nonempty_iso.elim (JacobiModule.mk_eq_of_iso _ _)

namespace ChordDiagram

variable {R}

theorem toClosedJacobiSpace_mk (w : ChordWord X (Fin n)) :
    (mk w).toClosedJacobiSpace R = JacobiSpace.cls R w.toJacobiDiagram :=
  (JacobiSpace.cls_of _).symm

theorem satisfiesFourTerm_toClosedJacobiSpace :
    SatisfiesFourTerm (toClosedJacobiSpace R : ChordDiagram X n → ClosedJacobiSpace R X) :=
  fun T => by
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (JacobiSpace.sum_fixedEnds_cls_eq_zero R T)
    exact congrArg₂ (· - ·) (toClosedJacobiSpace_mk _) (toClosedJacobiSpace_mk _)

end ChordDiagram

namespace FramedChordSpace

/-- The linear map `λ` from the space of framed chord diagrams with `n` chords on `X` to the space
of closed Jacobi diagrams on `X` that reads a chord diagram as a closed Jacobi diagram.


-/
def toClosedJacobiSpace : FramedChordSpace R X n →ₗ[R] ClosedJacobiSpace R X :=
  lift (ChordDiagram.toClosedJacobiSpace R) ChordDiagram.satisfiesFourTerm_toClosedJacobiSpace

end FramedChordSpace

end Canon.FiniteType
