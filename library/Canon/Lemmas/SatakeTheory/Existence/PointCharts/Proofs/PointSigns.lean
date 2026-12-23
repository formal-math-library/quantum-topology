import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsTheory.Grassmannian.RootSign
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LocalTwistKept
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus
import Canon.Lemmas.SatakeTheory.LocalHecke.StepNodes

/-!
# The change of sign on the Grassmannian with roots

The root of a point of the Grassmannian has a sign.  Its change is a natural involution of the
points over the identity of their algebras.

## Main definitions and results

* `SatakeTheory.grassmannianSign`: the involution.
* `SatakeTheory.grassmannianSign_mul_self`, `SatakeTheory.isNegation_grassmannianSign`.
* `SatakeTheory.pointSign`: the involution of the points at a rational point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry
open LanglandsTheory (markNeg_naturality_of_operation hasMark_of_hom_eq_id)
open LanglandsTheory.Hecke (markNeg markNeg_comp_self isNegation_markNeg)

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

variable (k H X) in
/-- **The change of the sign of the root** of the points of the Grassmannian. -/
def grassmannianSign (n : ℕ) : (grassmannianGerbe k H X n).baseCenter :=
  ⟨{ app A := ObjectProperty.homMk
        ⟨markNeg A.obj.point 0, rfl, RootedGrassmannianPoint.frame_eq_id A.obj⟩
     naturality A B f := ObjectProperty.hom_ext _ <| RootedGrassmannianPoint.Hom.ext <| Eq.symm <|
        markNeg_naturality_of_operation f.hom.hom A.obj.operation_eq B.obj.operation_eq (𝟙 _)
          (f.hom.operation_eq.trans (by simp)) (a := (0 : Fin 1)) (a' := (0 : Fin 1)) rfl rfl },
    fun _ => rfl⟩

theorem grassmannianSign_mul_self (n : ℕ) :
    grassmannianSign k H X n * grassmannianSign k H X n = 1 :=
  Subtype.ext <| NatTrans.ext <| funext fun A => ObjectProperty.hom_ext _ <|
    RootedGrassmannianPoint.Hom.ext (markNeg_comp_self A.obj.point 0)

/-- It changes the root and nothing else. -/
theorem isNegation_grassmannianSign {n : ℕ} (A : (grassmannianGerbe k H X n).obj) :
    RootedChainPoint.IsNegation ((grassmannianSign k H X n).1.app A).hom.hom := by
  have : Subsingleton (RootSet A.obj.point.chain.operation) := by
    rw [A.obj.operation_eq]
    exact LocalHecke.subsingleton_rootSet fun a _ b _ => Subsingleton.elim (α := Fin 1) a b
  exact isNegation_markNeg (LanglandsTheory.Grassmannian.nonempty_rootSet A.obj)
    (hasMark_of_hom_eq_id A.obj.operation_eq)

variable (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- The change of the sign of the root of the points at a rational point. -/
def pointSign : (grassmannianGerbeAt (H := H) x).baseCenter :=
  restrictCentre (P := grassmannianGerbe k H X 0) RootedGrassmannianPoint.IsAt.of_hom
    (grassmannianSign k H X 0)

theorem pointSign_mul_self : pointSign (H := H) x * pointSign x = 1 :=
  Subtype.ext <| NatTrans.ext <| funext fun A => ObjectProperty.hom_ext _ <|
    congrArg (fun β : (grassmannianGerbe k H X 0).baseCenter => β.1.app A.obj)
      (grassmannianSign_mul_self 0)

end SatakeTheory

end
