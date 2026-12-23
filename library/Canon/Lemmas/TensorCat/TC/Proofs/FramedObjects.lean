import Canon.FusionFieldTheory.Framed.Proofs.Assembly
import Canon.FusionFieldTheory.Framed.Proofs.Converse.Main
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Main
import Canon.Lemmas.TensorCat.TC.Proofs.SourceLabels

/-!
# Finite tensor categories that are values of framed field theories

The 3-category of finite tensor categories is the part on these of the Morita category of finitely
cocomplete linear categories.  The finite tensor categories that are values at the point of framed
field theories in it, as objects of this Morita category, are the separable ones.

## Main result

* `ComparisonTheorems.TCPresentation.exists_framed_fieldTheory_isObjectOf_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat TensorCat FusionFieldTheory

namespace ComparisonTheorems.TCPresentation

variable {k : Type} [Field k] {Y C : SegalGamma ⥤ NUpleSimplicialSpace.{2} (1 + 1 + 1)}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : Y ⟶ rowsAmbient (rows (RexOp.{0} k)) 1}
  {j : tensorPart ι ⋙ underlyingSegal (1 + 1 + 1) ⟶ C}
  {a : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{2, 0} ⟶ C}

/-- **Framed three-dimensional field theories with values in finite tensor categories.** Let `A` be
the 3-category of finite tensor categories over an algebraically closed field, described by `ι`, `j`
and `a` as a part of the Morita category of finitely cocomplete linear categories. A finite tensor
category is the value at the point of a framed three-dimensional field theory in `A` if and only if
it is separable. -/
theorem exists_framed_fieldTheory_isObjectOf_iff [IsAlgClosed k]
    (hι : IsAlgRowsEmbedding (rexProj k) ι) (hj : ∀ m, IsCompletion (j.app m))
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (ha : ∀ m K, IsWeakEquivalence ((a.app m).app K)) (D : FinTensorCat.{0, 0, 1} k) :
    (∃ Z : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj,
      IsObjectOf ι j a D ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z)) ↔
        IsSeparable k D.carrier := by
  obtain ⟨P, hP, -⟩ := exists_presentation_isMorphismOf hι hj kA ha
  refine Iff.trans (exists_congr fun Z => ?_) ((framedTheory_clauses P.monoidal P fun B =>
    ⟨isSeparable_of_isFullyDualizable P B,
      fun hB => Dualizable.isFullyDualizable_obj_of_isSeparable P P.monoidal hB⟩).1 D).1
  exact (hP _ _).symm.trans ⟨IsEquivalentObj.symm, IsEquivalentObj.symm⟩

end ComparisonTheorems.TCPresentation
