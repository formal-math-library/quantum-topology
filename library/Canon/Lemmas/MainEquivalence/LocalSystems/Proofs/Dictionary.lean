import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.Proofs.FieldPointsEquivalence

/-!
# Bundles with connection as points of the stack of local systems

The bundles with connection over ordinary algebras are the points over these algebras of the stack
of local systems.  A *dictionary* is a map that sends each bundle with connection to its point.  It
exists, so that statements about points may fix one.

## Main definitions and results

* `LanglandsStatement.IsLocalSystemDictionary`: dictionaries.
* `LanglandsStatement.exists_isLocalSystemDictionary`: their existence.
* `LanglandsStatement.localSystemPoint`: the point of a bundle with connection.
* `LanglandsStatement.localSystemMap`: the map from its affine scheme to the stack.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry ClassicalLanglands DerivedGeometry
  InfinityCat InfinityCat.mappingFibration SSet SSet.ArrowRetraction

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {BG : Prestack k}

variable (X H) in
/-- The algebras of all bundles with connection. -/
abbrev localSystemAlgebras :=
  propertyAlgebras (⊤ : ObjectProperty (LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))))

/-- **A dictionary** of bundles with connection and points of the stack of local systems: it
classifies the torsors of the bundles at the classical points of the curve, in terms of the given
classifying map `η`, and is an equivalence over every ordinary algebra. -/
def IsLocalSystemDictionary (η : classifyingPoints k H ⟶ BG.obj)
    (f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems X BG).obj) : Prop :=
  (∃ (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
      (ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left)
      (hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)),
    AreNaturallyEquivalentOver BG.obj.hom
        (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left ∧
      constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
          pullback.fst (schemeDeRham X).obj.hom (𝟙 _) ∧
      IsClassifyingFamily (localSystemAlgebras X H) (ReductionPoint.forget X) ψ ρ hρ
        (classicalPointsMap X) (propertyTorsors ⊤) f) ∧
    ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence (familyAt (localSystemAlgebras X H) R
      Functor.Fiber.fiberInclusion Functor.Fiber.fiberInclusion_comp_eq_const f)

/-- **Dictionaries exist.** -/
theorem exists_isLocalSystemDictionary [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) :
    ∃ f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems X BG).obj, IsLocalSystemDictionary η f := by
  obtain ⟨ψ, h, hψ⟩ := exists_torsorsMap_fibrewise (isEquivalence_toAnimated k) hη
    (ProjectiveLine.isInitialOver_torsorArrows_of_isClassifyingStack (isEquivalence_toAnimated k) hG
      exists_generalLinear_loops hη)
  obtain ⟨ρ, hρ, hρc⟩ := exists_transport (schemeDeRham X).property
  obtain ⟨f, hf, hfR⟩ :=
    exists_classifyingFamily_connectionTorsors (H := H) (X := X) ⊤ ψ hψ ρ hρ hρc
  exact ⟨f, ⟨ψ, ρ, hρ, h, hρc, hf⟩, fun R => hfR R fun _ _ => trivial⟩

variable (f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj)
  (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))

/-- The point of a bundle with connection in the stack of local systems. -/
def localSystemPoint : DiscretePoint (localSystems X BG).proj where
  pt := f.left.app _ (nerveEquiv.symm ⟨A, trivial⟩)
  R := A.toBunPoint.algebra
  over := congrArg (fun g => g.app (op ⦋0⦌) (nerveEquiv.symm ⟨A, trivial⟩)) (Over.w f)

/-- The map to the stack of local systems from the affine scheme of a bundle with connection. -/
abbrev localSystemMap :
    Prestack.pointSlice (localSystems X BG) (localSystemPoint f A).pt ⟶ localSystems X BG :=
  Prestack.pointSlice.toBase _ _

end LanglandsStatement

end
