import Canon.FusionFieldTheory.GradedVect.Proofs.Main.Reduction
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.TwistedStep
import Canon.Lemmas.TensorCat.TC.Proofs.OfIsTC
import Canon.TensorCat.TwistedGroupCategory

/-!
# Twisted gauge theories with values in the 3-category of finite tensor categories

The 3-category of finite tensor categories is the part on these of the Morita category of finitely
cocomplete linear categories.  For every level of a finite group it has an oriented field theory in
dimension three whose value at the point is the twisted group category of the level.

## Main result

* `TensorCat.TCPresentation.exists_oriented_fieldTheory_of_isTC`
-/

open CategoryTheory Simplicial Opposite HigherCat
open ComparisonTheorems.TCPresentation (IsTC)

namespace TensorCat.TCPresentation

/-- **The twisted gauge theory of a finite group.** Let `τ` be a 2-cocycle on a finite group with
values in hermitian lines. The 3-category of finite tensor categories over `ℂ` exists, as a part of
the Morita category of finitely cocomplete linear categories. Let `A` be this 3-category. It has a
presentation, and for every presentation and every classifying pair of the rotation group there is
an oriented three-dimensional field theory in `A` whose value at the point, with any of its frames,
is equivalent to the object of the twisted group category of `τ`. -/
theorem exists_oriented_fieldTheory_of_isTC (G : Type) [Group G] [Finite G]
    (τ : groupCohomology.HermitianLineCocycle G) :
    (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsTC ℂ A) ∧
      ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsTC ℂ A →
        Nonempty (TCPresentation ℂ A) ∧ ∀ P : TCPresentation ℂ A,
          ∀ {X Q : Type} [TopologicalSpace X] [T2Space X]
            [Topology.CWComplex (Set.univ : Set X)] [TopologicalSpace Q]
            [MulAction (Matrix.rotationGroup 3) Q] [ContinuousSMul (Matrix.rotationGroup 3) Q]
            (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
            [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
            [FiberBundle (EuclideanSpace ℝ (Fin 3)) E]
            [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
            [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
            (pr : Q → X) (φ : Q → (Bundle.orthonormalFrameBundle 3 E).TotalSpace),
            Bundle.IsClassifyingReduction
                (Matrix.rotationGroup.inclusion 3 :
                  Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ →
              ∃ Z : (symmMonoidalFun
                  (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) A).Obj,
                ∀ q : Q,
                  IsEquivalentObj (A.obj (1 : ℕ))
                    ((HigherBord.PBordStrGamma.evalPoint
                      ((Bundle.orthonormalFrameBundle 3 E).proj (φ q)) (φ q).snd A).app
                      (op ⦋0⦌) Z)
                    (P.obj (twistedGroupCategory τ)) :=
  ⟨Supplements.exists_isTC ℂ, fun _ hA =>
    ⟨nonempty_of_isTC hA, fun P _ _ _ _ _ _ _ _ E _ _ _ _ _ _ pr φ hφ =>
      FusionFieldTheory.exists_orientedTheory_of_exists_fixedPoint P.monoidal.1 P.monoidal.2
        (FusionFieldTheory.hasRotationFixedPoint_twisted P.monoidal P _) E pr φ hφ⟩⟩

end TensorCat.TCPresentation
