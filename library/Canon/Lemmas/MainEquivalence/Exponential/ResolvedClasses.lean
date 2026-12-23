import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ResolutionClasses
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.StandardModels

/-!
# Classes of cycles of a resolution

The algebra of connected components of the resolution of an algebra is the algebra. The component of
a cycle of degree zero is its image in the algebra.

## Main results

* `DerivedGeometry.resolvedPiZeroIso_cycleClass`
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- The class of a cycle of a resolution, in the algebra. -/
theorem resolvedPiZeroIso_cycleClass (A : CommAlgCat.{u} k)
    (x : CommDGAlgCat.zeroCycles (resolvedObj k A).1) :
    ((resolvedPiZeroIso k).hom.app A).hom (RanContractible.cycleClass (resolvedObj k A) x) =
      (resolutionProj ((degreeZeroAlgebras k).obj A)).hom.toAlgHom x.1 := by
  refine (congrArg (resolutionProj ((degreeZeroAlgebras k).obj A)).hom.toAlgHom
    (RanContractible.pointEval_constants _ _)).trans ?_
  exact congrArg (fun z : CommDGAlgCat.zeroCycles (resolvedObj k A).1 =>
    (resolutionProj ((degreeZeroAlgebras k).obj A)).hom.toAlgHom z.1)
      (MvPolynomial.aeval_X (fun _ : Fin 1 => x) (0 : Fin 1))

end DerivedGeometry

end
