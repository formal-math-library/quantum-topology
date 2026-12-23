import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.DenseOrbitPart

/-!
# The invertible matrices up to pairs are dense

Pairs of invertible matrices act on all matrices.  Sections of vector bundles on the quotient are
determined on the part of the invertible matrices, which is the classifying stack of the general
linear group.

## Main result

* `MainEquivalence.IsGeneralLinear.exists_densePart`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack FDComod HopfAlgebra
open LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations SatakeTheory.MainEquivalence
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {B Z : Prestack k} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {η : classifyingPoints k H ⟶ B.obj} {n : ℕ}
  {u : Fin n → Fin n → H} {f : Z ⟶ prod B B}

attribute [local instance] preadditiveColours

/-- **The invertible part of the matrices up to pairs is dense**, and every section of the
line of the determinant that is not zero splits exactly there. -/
theorem IsGeneralLinear.exists_densePart [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)
    (hu : IsGeneralLinear (k := k) u)
    {ζ : (ClassicalPrestack.quotient (affineAction hu.coaction)).animatedPoints ⟶ Z.obj}
    (h : IsAffineQuotient (productClassifyingMap η η) hu.coaction ζ f) :
    ∃ (J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z))
      (S : Set (Z.points _⦋0⦌)) (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
      (t : B ⟶ subprestack Z hS),
      (∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : Edge z z'),
        (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z') ∧
      (∀ z, z ∈ S ↔ J z = ⊤) ∧ InfinityCat.IsEquivalence (Hom.points t) ∧
      t ≫ subprestackMap Z hS ≫ f = prod.lift (𝟙 B) (𝟙 B) ∧
      IsAffineMorphism (Hom.points (t ≫ subprestackMap Z hS)) ∧
      (∀ {V : FDComod.{u, u} k (H ⊗[k] H)} {E : ColoursQCoh hm (prod B B)},
        IsRepresentationClass (productClassifyingMap η η) (degreeZero V) (toSkeleton E) →
        ∀ κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj E,
          (pullbackColourMap hm (t ≫ subprestackMap Z hS)).map κ = 0 → κ = 0) ∧
      ∀ {O : ColoursQCoh hm (prod B B)}, IsRepresentationClass (productClassifyingMap η η)
          (degreeZero (characterComodule _ hu.isGroupLikeElem_determinantRatio)) (toSkeleton O) →
        ∀ κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O, κ ≠ 0 →
          ∀ z, z ∈ S ↔ IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z z)).map κ) := by
  have : Algebra.FiniteType k (H ⊗[k] H) := .trans (S := H) inferInstance inferInstance
  have : Algebra.Smooth k H := hH.1
  obtain ⟨hH', _⟩ := isReductive_tensorProduct hH hH
  obtain ⟨ν, hν⟩ := hH.exists_isNormalizedIntegral
  exact hu.isOpenOrbit.exists_densePart hH' (isClassifyingStack_productClassifyingMap hη hη) hη
    hu.isGroupLikeElem_determinantRatio hu.coaction_det hν (isInducedClassifyingMap_diagonal η) h

end MainEquivalence
