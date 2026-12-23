import Canon.Other.Proofs.FiniteType.Jacobi.TrivalentAlgebra
import Canon.Other.Proofs.FiniteType.LMO.Forest
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Family
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Pairing

/-!
# Replacing the solid circles of one Jacobi diagram

The graph left when the circles of a diagram are removed is joined, circle by circle, to the
forests `T^n_m`, a circle without vertices being worth `-2n`.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram LeggedGraph

variable {k : ℕ}

/-- The points on circles, without the empty list of intervals. -/
def Skeleton.circlePointsEquiv (m : (Skeleton.circles k).Component → ℕ) :
    (Σ x, Fin (m x)) ≃ Σ i : Fin k, Fin (m (.inl i)) where
  toFun
    | ⟨.inl i, p⟩ => ⟨i, p⟩
    | ⟨.inr i, _⟩ => i.elim0
  invFun q := ⟨.inl q.1, q.2⟩
  left_inv := by
    rintro ⟨i | i, p⟩
    · rfl
    · exact i.elim0
  right_inv _ := rfl

namespace JacobiDiagram

variable (D : JacobiDiagram (Skeleton.circles k) Empty)

/-- The ends of a diagram on circles without legs, as ports with the points on circles as legs. -/
def skeletonPorts : D.Ends ≃
    LeggedPort (Fin D.numVertices) (Σ i : Fin k, Fin (D.numPoints (.inl i))) :=
  haveI : IsEmpty (Fin D.numLegs) := Function.isEmpty D.colour
  (Equiv.refl _).sumCongr
    ((Equiv.sumEmpty _ _).trans (Skeleton.circlePointsEquiv D.numPoints))

/-- The dashed graph of a diagram on circles: the circles are removed and their points are its
legs. -/
def skeletonGraph :
    LeggedGraph (Fin D.numVertices) (Σ i : Fin k, Fin (D.numPoints (.inl i))) where
  mate := D.skeletonPorts.permCongr ⟨D.mate, D.mate, D.mate_mate, D.mate_mate⟩
  mate_mate p := by simp [Equiv.permCongr_apply]
  mate_ne p hp := D.mate_ne (D.skeletonPorts.symm p)
    (D.skeletonPorts.injective (by simpa [Equiv.permCongr_apply] using hp))

end JacobiDiagram

namespace LMO

variable (R : Type) [CommRing R] [Algebra ℚ R] (n : ℕ)

/-- The disjoint union of one forest `T^n_m` for each circle with `m` points, the points of the
circles numbering its legs. For one circle it is `T^n_m` itself.


-/
def circleForests (m : Fin k → ℕ) : LeggedSpace R (Σ i, Fin (m i)) :=
  familyCls R (fun i => Fin (m i)) fun i => forest R n (m i)

/-- The replacement rule that `ι_n` extends linearly: each solid circle with `m` points is
replaced by `T^n_m`, the points being numbered from `0`, and each circle without vertices so
formed counts as `-2n`. -/
def iotaDiagram (D : JacobiDiagram (Skeleton.circles k) Empty) : TrivalentSpace R :=
  TrivalentSpace.ofLegged (pairCls (-(2 * n : R)) (cls R D.skeletonGraph)
    (circleForests R n fun i => D.numPoints (.inl i)))

end LMO

end Canon.FiniteType
