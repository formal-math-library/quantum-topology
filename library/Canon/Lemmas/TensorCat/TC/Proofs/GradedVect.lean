import Canon.FusionFieldTheory.GradedVect
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.Reduction
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedPoint
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SeparableTarget
import Canon.Lemmas.TensorCat.TC.Proofs.OfIsTC

/-!
# Graded vector spaces in the 3-category of finite tensor categories

The 3-category of finite tensor categories is the part on these of the Morita category of finitely
cocomplete linear categories.  It has presentations, and in each of them the category of graded
vector spaces of a finite group is a homotopy fixed point of the rotation group.  So this holds
for this 3-category.

## Main results

* `TensorCat.TCPresentation.exists_homotopyFixedPoint_gradedVect_of_isTC`: the homotopy fixed point
  and the oriented field theories with this value.
-/

open CategoryTheory Simplicial Opposite HigherCat FusionFieldTheory
open ComparisonTheorems.TCPresentation (IsTC)

namespace TensorCat.TCPresentation

/-- **Graded vector spaces are `SO(3)` homotopy fixed points.** Let `k` be a field of characteristic
zero and `G` a finite group. The 3-category of finite tensor categories over `k` exists, as a part
of the Morita category of finitely cocomplete linear categories. Let `A` be this 3-category, and let
`SO(3)` act through its inclusion in `O(3)` on the space of 3-framed field theories with values in
`A`. There is a presentation of `A`, and for every presentation `P`:

* the object of the category of `G`-graded vector spaces is fully dualizable in `A`;
* some homotopy fixed point of `SO(3)` in this space has at the point a value equivalent to this
  object;
* for every such fixed point `h` and every classifying pair of the inclusion, with its principal
  bundle `Q`, some oriented field theory is a field theory of `h` and has a value equivalent to this
  object at the point framed by the image of any point of `Q`. -/
theorem exists_homotopyFixedPoint_gradedVect_of_isTC (k : Type) [Field k] [CharZero k] (G : Type)
    [Group G] [Finite G] :
    (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsTC k A) ∧
      ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsTC k A →
        Nonempty (TCPresentation k A) ∧ ∀ P : TCPresentation k A,
          letI := HigherBord.PBordFrGamma.symmMonoidalFunModObj.compHom 3 A
            (Matrix.rotationGroup.inclusion 3)
          IsFullyDualizable A (P.obj (gradedVect k G)) ∧
          (∃ h : (homotopyFixedPoints
                (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
                (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).core) _⦋0⦌,
              IsEquivalentObj (A.obj (1 : ℕ))
                ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
                  ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h))
                (P.obj (gradedVect k G))) ∧
            ∀ h : (homotopyFixedPoints
                (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
                (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).core) _⦋0⦌,
              IsEquivalentObj (A.obj (1 : ℕ))
                  ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
                    ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h))
                  (P.obj (gradedVect k G)) →
                ∀ {X Q : Type} [TopologicalSpace X] [T2Space X]
                  [Topology.CWComplex (Set.univ : Set X)] [TopologicalSpace Q]
                  [MulAction (Matrix.rotationGroup 3) Q]
                  [ContinuousSMul (Matrix.rotationGroup 3) Q]
                  (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
                  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
                  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E]
                  [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
                  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
                  (pr : Q → X) (φ : Q → (Bundle.orthonormalFrameBundle 3 E).TotalSpace)
                  (hφ : Bundle.IsClassifyingReduction
                    (Matrix.rotationGroup.inclusion 3 :
                      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ),
                    ∃ Z : (symmMonoidalFun
                        (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) A).Obj,
                      HigherBord.PBordStrGamma.IsTheoryOfFixedPoint
                          (Matrix.rotationGroup.inclusion 3) E hφ Z h ∧
                        ∀ q : Q,
                          IsEquivalentObj (A.obj (1 : ℕ))
                            ((HigherBord.PBordStrGamma.evalPoint
                              ((Bundle.orthonormalFrameBundle 3 E).proj (φ q)) (φ q).snd A).app
                              (op ⦋0⦌) Z)
                            (P.obj (gradedVect k G)) :=
  ⟨Supplements.exists_isTC k, fun A hA => ⟨nonempty_of_isTC hA, fun P => by
    obtain ⟨D, ι, d, hC, hι, harr, hD, hd, hdx, hreg, helb⟩ := exists_separableTarget P P.monoidal G
    exact HasRotationFixedPoint.clauses (by norm_num) P.monoidal.1 P.monoidal.2
      (hasRotationFixedPoint_of_part A P.monoidal P 1 ι d hC
        (Dualizable.generatedEdges_subset (Dualizable.isClosedEdges_separableEdges P)
          (Dualizable.adjointEdges_subset P)) hι harr hD hd hdx hreg helb)⟩⟩

end TensorCat.TCPresentation
