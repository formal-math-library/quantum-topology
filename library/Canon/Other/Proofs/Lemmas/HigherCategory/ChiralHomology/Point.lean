import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.BordismVertices
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.PointComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.EquivalentObjects

/-!
# The value at the point

A composite algebra given by chiral homology on the point lies in the component of the algebra to
which the algebra over little discs restricts.

## Main results

* `Canon.DiscAlgebra.exists_object_of_isChiralHomologyOfBordism`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

open Bordism

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

/-- A composite algebra given by chiral homology of `D` on the point is in the component of the
object whose algebra is the one to which `D` restricts. -/
theorem DiscAlgebra.exists_object_of_isChiralHomologyOfBordism (D : DiscAlgebra n S)
    (A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1))) (hA : D.RestrictsTo A)
    (x : ((S.moritaGamma n).level 1).Object)
    (hx : D.IsChiralHomologyOfBordism (fun _ ↦ ⦋0⦌) (PBordFr.point n) x) :
    ∃ y, EnAlgebra.ofObject (F := S.gridDiagram n) y = A ∧
      SSet.π₀.mk x = SSet.π₀.mk y := by
  obtain ⟨H, hH, h⟩ := hx.exists_atVertex
  exact EnAlgebra.exists_object_π₀_eq_of_isEquivalentTo (fun _ _ ↦ S.isQuasicategory _) x A
    (D.isEquivalentTo_algebra_point hA x hH (h 0))

end Canon
