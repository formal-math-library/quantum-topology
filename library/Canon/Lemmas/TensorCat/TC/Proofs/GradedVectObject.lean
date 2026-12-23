import Canon.Lemmas.TensorCat.TC.Proofs.GradedVect
import Canon.Lemmas.TensorCat.TC.Proofs.SourceLabels

/-!
# Graded vector spaces are homotopy fixed points of the rotation group

The 3-category of finite tensor categories is the part on these of the Morita category of finitely
cocomplete linear categories.  The category of graded vector spaces of a finite group, as an object
of this Morita category, is the value at the point of a homotopy fixed point of the rotation group.

## Main result

* `ComparisonTheorems.TCPresentation.exists_homotopyFixedPoint_isObjectOf`
-/

open CategoryTheory Simplicial Opposite HigherCat TensorCat FusionFieldTheory

namespace ComparisonTheorems.TCPresentation

variable {k : Type} [Field k] {Y C : SegalGamma ⥤ NUpleSimplicialSpace.{2} (1 + 1 + 1)}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : Y ⟶ rowsAmbient (rows (RexOp.{0} k)) 1}
  {j : tensorPart ι ⋙ underlyingSegal (1 + 1 + 1) ⟶ C}
  {a : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{2, 0} ⟶ C}

/-- **Graded vector spaces are `SO(3)` homotopy fixed points.** Let `A` be the 3-category of finite
tensor categories over a field `k` of characteristic zero, described by `ι`, `j` and `a` as a part
of the Morita category of finitely cocomplete linear categories, and let `SO(3)` act through its
inclusion in `O(3)` on the space of 3-framed field theories with values in `A`. For every finite
group `G`, some homotopy fixed point of `SO(3)` in this space has the category of `G`-graded vector
spaces as its value at the point. -/
theorem exists_homotopyFixedPoint_isObjectOf [CharZero k] (hι : IsAlgRowsEmbedding (rexProj k) ι)
    (hj : ∀ m, IsCompletion (j.app m)) (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (ha : ∀ m K, IsWeakEquivalence ((a.app m).app K)) (G : Type) [Group G] [Finite G] :
    letI := HigherBord.PBordFrGamma.symmMonoidalFunModObj.compHom 3 A
      (Matrix.rotationGroup.inclusion 3)
    ∃ h : (homotopyFixedPoints
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
        (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).core) _⦋0⦌,
      IsObjectOf ι j a (gradedVect k G) ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
        ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h)) := by
  obtain ⟨P, hP, -⟩ := exists_presentation_isMorphismOf hι hj kA ha
  obtain ⟨D, ι', d, hC, hι', harr, hD, hd, hdx, hreg, helb⟩ := exists_separableTarget P P.monoidal G
  obtain ⟨-, ⟨h, hh⟩, -⟩ := HasRotationFixedPoint.clauses (by norm_num) P.monoidal.1 P.monoidal.2
    (hasRotationFixedPoint_of_part A P.monoidal P 1 ι' d hC
      (Dualizable.generatedEdges_subset (Dualizable.isClosedEdges_separableEdges P)
        (Dualizable.adjointEdges_subset P)) hι' harr hD hd hdx hreg helb)
  exact ⟨h, (hP _ _).1 (IsEquivalentObj.symm hh)⟩

end ComparisonTheorems.TCPresentation
