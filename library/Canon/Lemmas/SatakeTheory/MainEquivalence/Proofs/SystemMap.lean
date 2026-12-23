/-
The map from torsors with connection to the stack of local systems.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.Proofs.FieldPointsEquivalence
import Canon.ClassicalLanglands.Curve

/-!
# Local systems and torsors with connection

Over ordinary algebras the points of the stack of local systems on a curve are the torsors with
connection.

## Main definitions and results

* `SatakeTheory.MainEquivalence.SystemMap`: maps from torsors with connection to the stack.
* `SatakeTheory.MainEquivalence.IsSystemMap`: those which classify the torsors.
* `SatakeTheory.MainEquivalence.exists_isSystemMap`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits Opposite ClassicalLanglands
  LanglandsStatement DerivedGeometry InfinityCat SSet.ArrowRetraction

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}

variable (X BG H) in
/-- Maps from the torsors with connection on `X` to the stack of local systems, over algebras. -/
abbrev SystemMap : Type _ :=
  Over.mk (nerveMap (propertyAlgebras
      (⊤ : ObjectProperty (LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))))) ≫
    animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj

/-- The map classifies torsors with connection. -/
def IsSystemMap (η : classifyingPoints k H ⟶ BG.obj) (φ : SystemMap H X BG) : Prop :=
  ∃ (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
    (ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left)
    (hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)),
    AreNaturallyEquivalentOver BG.obj.hom
        (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left ∧
      constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
        pullback.fst (schemeDeRham X).obj.hom (𝟙 _) ∧
      (∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
        (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
          (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
          (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
          ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
          ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) ∧
      IsClassifyingFamily (propertyAlgebras ⊤) (ReductionPoint.forget X) ψ ρ hρ
        (classicalPointsMap X) (propertyTorsors ⊤) φ

/-- **There is a map which classifies torsors with connection.** -/
theorem exists_isSystemMap [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η) :
    ∃ φ : SystemMap H X BG, IsSystemMap η φ := by
  have hT := isEquivalence_toAnimated k
  obtain ⟨ψ, hψη, hψ⟩ := exists_torsorsMap_fibrewise hT hη
    (ProjectiveLine.isInitialOver_torsorArrows_of_isClassifyingStack hT hH
      exists_generalLinear_loops hη)
  obtain ⟨ρ, hρ, hρc⟩ := mappingFibration.exists_transport (schemeDeRham X).property
  obtain ⟨φ, hφ, -⟩ := exists_classifyingFamily_connectionTorsors ⊤ ψ hψ ρ hρ hρc
  exact ⟨φ, ψ, ρ, hρ, hψη, hρc, hψ, hφ⟩

end SatakeTheory.MainEquivalence
