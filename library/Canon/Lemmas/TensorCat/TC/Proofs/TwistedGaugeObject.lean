import Canon.FusionFieldTheory.GradedVect.Proofs.Main.Reduction
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.TwistedStep
import Canon.Lemmas.TensorCat.TC.Proofs.SourceLabels
import Canon.TensorCat.TwistedGroupCategory

/-!
# Twisted gauge theories assign the twisted group category to the point

The 3-category of finite tensor categories is the part on these of the Morita category of finitely
cocomplete linear categories.  The twisted gauge theory of a finite group is an oriented field
theory in it whose value at the point is the twisted group category, as an object of this Morita
category.

## Main result

* `ComparisonTheorems.TCPresentation.exists_oriented_fieldTheory_isObjectOf`
-/

open CategoryTheory Simplicial Opposite HigherCat TensorCat

namespace ComparisonTheorems.TCPresentation

variable {Y C : SegalGamma ⥤ NUpleSimplicialSpace.{2} (1 + 1 + 1)}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : Y ⟶ rowsAmbient (rows (RexOp.{0} ℂ)) 1}
  {j : tensorPart ι ⋙ underlyingSegal (1 + 1 + 1) ⟶ C}
  {a : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{2, 0} ⟶ C}

/-- **The twisted gauge theory of a finite group.** Let `τ` be a 2-cocycle on a finite group with
values in hermitian lines, and let `A` be the 3-category of finite tensor categories over `ℂ`,
described by `ι`, `j` and `a` as a part of the Morita category of finitely cocomplete linear
categories. For every classifying pair of the rotation group there is an oriented three-dimensional
field theory in `A` whose value at the point, with any of its frames, is the twisted group category
of `τ`. -/
theorem exists_oriented_fieldTheory_isObjectOf (hι : IsAlgRowsEmbedding (rexProj ℂ) ι)
    (hj : ∀ m, IsCompletion (j.app m)) (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (ha : ∀ m K, IsWeakEquivalence ((a.app m).app K)) {G : Type} [Group G] [Finite G]
    (τ : groupCohomology.HermitianLineCocycle G)
    {X Q : Type} [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] [TopologicalSpace Q]
    [MulAction (Matrix.rotationGroup 3) Q] [ContinuousSMul (Matrix.rotationGroup 3) Q]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
    (pr : Q → X) (φ : Q → (Bundle.orthonormalFrameBundle 3 E).TotalSpace)
    (hφ : Bundle.IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ) :
    ∃ Z : (symmMonoidalFun (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) A).Obj,
      ∀ q : Q, IsObjectOf ι j a (twistedGroupCategory τ)
        ((HigherBord.PBordStrGamma.evalPoint ((Bundle.orthonormalFrameBundle 3 E).proj (φ q))
          (φ q).snd A).app (op ⦋0⦌) Z) := by
  obtain ⟨P, hP, -⟩ := exists_presentation_isMorphismOf hι hj kA ha
  have h : FusionFieldTheory.HasRotationFixedPoint A (P.obj (twistedGroupCategory τ)) :=
    FusionFieldTheory.hasRotationFixedPoint_twisted P.monoidal P _
  obtain ⟨Z, hZ⟩ := FusionFieldTheory.exists_orientedTheory_of_exists_fixedPoint P.monoidal.1
    P.monoidal.2 h E pr φ hφ
  exact ⟨Z, fun q => (hP _ _).1 (IsEquivalentObj.symm (hZ q))⟩

end ComparisonTheorems.TCPresentation
