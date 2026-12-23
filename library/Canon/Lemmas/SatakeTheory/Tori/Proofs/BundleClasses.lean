import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.TransformCoefficient
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.Proofs.PuncturedCurveClasses
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.TrivialisedPoints
import Canon.Lemmas.SatakeTheory.Tori.BundleCoordinates

/-!
# Poincaré bundles along characters of bundles

The line bundle of a bundle along a character of a second group is that of the induced bundle, and
Poincaré bundles are trivial at the line bundles of the trivial bundle.

## Main results

* `SatakeTheory.Tori.pullbackClass_bunCharacter_comp`: characters of a second group.
* `SatakeTheory.Tori.pullbackClass_bunCharacter_trivialBundle`: the trivial bundle.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry DerivedGeometry.ClassicalPrestack HopfAlgebra LanglandsTheory
  LanglandsTheory.BunPicard LanglandsStatement LanglandsStatement.RankOne
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open DerivedGeometry.Prestack (sheafClass pullbackClass SheafClasses)

namespace SatakeTheory.Tori

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] {H H₁ : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] (X : Over (Spec (CommRingCat.of k)))

/-- **Inducing in two steps**, for homomorphisms given on functions. -/
theorem nonempty_bunHopfMap_comp [Algebra.FiniteType k H₁] {H₂ : Type u} [CommRing H₂]
    [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] (π : H₁ →ₐc[k] H) (ρ : H₂ →ₐc[k] H₁) :
    Nonempty ((bunHopfMap X π).comp (bunHopfMap X ρ) ⟶ bunHopfMap X (π.comp ρ)) := by
  have : IsAffineHom (hopfGroup k H₂).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have : IsAffineHom (hopfGroup k H₁).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have := BorelTorus.isMonHom_algHomEquivSpec π
  have := BorelTorus.isMonHom_algHomEquivSpec ρ
  have key : ∀ {σ : hopfGroup k H ⟶ hopfGroup k H₂} (_ : algHomEquivSpec (π : H₁ →ₐ[k] H) ≫
      algHomEquivSpec (ρ : H₂ →ₐ[k] H₁) = σ) [IsMonHom σ],
      Nonempty ((bunHopfMap X π).comp (bunHopfMap X ρ) ⟶ bunStackMap X σ) := by
    rintro _ rfl _
    exact nonempty_bunStackMap_comp X _ _
  exact @key _ (algHomEquivSpec_comp _ _).symm (BorelTorus.isMonHom_algHomEquivSpec (π.comp ρ))

/-- **The line bundle along a character of a second group** is that of the induced bundle. -/
theorem nonempty_bunCharacter_comp [Algebra.FiniteType k H₁] (π : H₁ →ₐc[k] H)
    (ρ : AddMonoidAlgebra k ℤ →ₐc[k] H₁) :
    Nonempty (((bunHopfMap X π).comp (bunHopfMap X ρ)).comp (bunLineMap X) ⟶
      bunCharacter X (π.comp ρ)) :=
  (nonempty_bunHopfMap_comp X π ρ).map fun α => BasedCategory.whiskerRight α (bunLineMap X)

/-- **Classes along characters of a second group** are those along the composite characters. -/
theorem pullbackClass_bunCharacter_comp [CharZero k] [Algebra.FiniteType k H₁] (π : H₁ →ₐc[k] H)
    (ρ : AddMonoidAlgebra k ℤ →ₐc[k] H₁) (S : Prestack k)
    (c : SheafClasses (Prestack.prod S (picardPrestack X).deRham)) :
    pullbackClass (Prestack.prod.map (𝟙 S)
        (deRhamMap (bunHopfMap X π) ≫ deRhamMap (bunCharacter X ρ))) c =
      pullbackClass (Prestack.prod.map (𝟙 S) (deRhamMap (bunCharacter X (π.comp ρ)))) c := by
  obtain ⟨α⟩ := nonempty_bunCharacter_comp X π ρ
  obtain ⟨T, rfl⟩ := Prestack.exists_sheafClass_eq c
  have e : deRhamMap (bunHopfMap X π) ≫ deRhamMap (bunCharacter X ρ) =
      deRhamMap (((bunHopfMap X π).comp (bunHopfMap X ρ)).comp (bunLineMap X)) :=
    (congrArg (_ ≫ ·) (ClassicalPrestack.deRhamMap_comp _ _)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (ClassicalPrestack.deRhamMap_comp _ _).symm).trans
          (ClassicalPrestack.deRhamMap_comp _ _).symm))
  rw [e]
  exact LanglandsSpectral.RK1.pullbackClass_prodMap_eq_of_natTrans α T

/-- The trivial bundle has the line bundle of the trivial torsor along every character. -/
theorem nonempty_trivialBundle_bunCharacter [Algebra.FiniteType k H]
    (χ : AddMonoidAlgebra k ℤ →ₐc[k] H) :
    Nonempty ((trivialBundle X (hopfGroup k (AddMonoidAlgebra k ℤ))).comp (bunLineMap X) ⟶
      ((trivialBundle X (hopfGroup k H)).comp (bunHopfMap X χ)).comp (bunLineMap X)) := by
  have : IsAffineHom (hopfGroup k (AddMonoidAlgebra k ℤ)).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have := BorelTorus.isMonHom_algHomEquivSpec χ
  exact (nonempty_trivialBundle_comp_bunStackMap X
    (algHomEquivSpec (χ : AddMonoidAlgebra k ℤ →ₐ[k] H))).map
      fun α => BasedCategory.whiskerRight α (bunLineMap X)

/-- The line of a trivial torsor has the trivial class. -/
theorem mk_characterLine_trivial (Y : Over (Spec (CommRingCat.of k))) :
    Scheme.LineClass.mk _
      (SchemeTorsor.trivial (multiplicativeGroup k) Y).isInvertible_characterLine = 1 :=
  (Scheme.LineClass.pullback_id _).symm.trans
    (LanglandsSpectral.RankOne.along_mk_characterLine_eq_one_of_point
      (SchemeTorsor.trivial (multiplicativeGroup k) Y) (𝟙 Y)
      (lift (𝟙 Y) (toUnit Y ≫ MonObj.one)) (lift_fst _ _))

/-- The trivial bundle gives a family of line bundles over `Spec k` with trivial classes. -/
theorem classAt_trivialBundle (z : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).obj) :
    classAt ((schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toFinal.comp
      ((trivialBundle X (hopfGroup k (AddMonoidAlgebra k ℤ))).comp (bunLineMap X))) z = 1 := by
  refine (congrArg (Scheme.LineClass.along _) ?_).trans (Scheme.LineClass.along_one _)
  exact mk_characterLine_trivial _

/-- Isomorphic families at a point of the base have one class. -/
theorem pullbackClass_lift_eq_of_natTrans [CharZero k] {Y : ClassicalPrestack k} {S : Prestack k}
    {F G : (base k).toBasedCategory ⥤ᵇ Y.toBasedCategory} (α : F ⟶ G)
    (s : S ⟶ (base k).deRham) (c : SheafClasses (Prestack.prod S Y.deRham)) :
    pullbackClass (Prestack.prod.lift (𝟙 S) (s ≫ deRhamMap F)) c =
      pullbackClass (Prestack.prod.lift (𝟙 S) (s ≫ deRhamMap G)) c := by
  obtain ⟨T, rfl⟩ := Prestack.exists_sheafClass_eq c
  have h := congrArg (pullbackClass (Prestack.prod.lift (𝟙 S) s))
    (LanglandsSpectral.RK1.pullbackClass_prodMap_eq_of_natTrans α T)
  rwa [Prestack.pullbackClass_pullbackClass, Prestack.pullbackClass_pullbackClass,
    Prestack.prod.lift_map, Prestack.prod.lift_map, Category.comp_id] at h

/-- **Poincaré bundles are trivial at the line bundles of the trivial bundle.** -/
theorem pullbackClass_bunCharacter_trivialBundle [IsAlgClosed k] [CharZero k]
    [IsSmoothProjectiveCurve X.hom] [Algebra.FiniteType k H]
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) {Z : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
      SSet.{u + 1}) _⦋0⦌} (hP : HasPoincareLaws L a m P)
    (χ : AddMonoidAlgebra k ℤ →ₐc[k] H) (s : Prestack.point k ⟶ (base k).deRham) :
    pullbackClass (Prestack.prod.lift (𝟙 (localSystems X Z)) (Prestack.toPoint (localSystems X Z) ≫
      (s ≫ deRhamMap (trivialBundle X (hopfGroup k H))) ≫ deRhamMap (bunCharacter X χ)))
        (sheafClass P) = 1 := by
  obtain ⟨α⟩ := nonempty_trivialBundle_bunCharacter X χ
  have h := pullbackClass_lift_eq_of_natTrans α (Prestack.toPoint (localSystems X Z) ≫ s)
    (sheafClass P)
  have h' := pullbackClass_unitPoint_eq_one hm (classAt_trivialBundle X) hP
  have e₁ : Prestack.toPoint (localSystems X Z) ≫
      (s ≫ deRhamMap (trivialBundle X (hopfGroup k H))) ≫ deRhamMap (bunCharacter X χ) =
      (Prestack.toPoint (localSystems X Z) ≫ s) ≫ deRhamMap
        (((trivialBundle X (hopfGroup k H)).comp (bunHopfMap X χ)).comp (bunLineMap X)) := by
    rw [ClassicalPrestack.deRhamMap_comp, ClassicalPrestack.deRhamMap_comp, bunCharacter,
      ClassicalPrestack.deRhamMap_comp]
    simp only [Category.assoc]
  have e₂ : Prestack.toPoint (localSystems X Z) ≫ BasePoint.baseSection k ≫ deRhamMap
      ((schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toFinal.comp
        ((trivialBundle X (hopfGroup k (AddMonoidAlgebra k ℤ))).comp (bunLineMap X))) =
      (Prestack.toPoint (localSystems X Z) ≫ s) ≫ deRhamMap
        ((trivialBundle X (hopfGroup k (AddMonoidAlgebra k ℤ))).comp (bunLineMap X)) :=
    (congrArg (_ ≫ _ ≫ ·) (ClassicalPrestack.deRhamMap_comp _ _)).trans
      ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (hom_deRham_base_ext (BasePoint.baseSection k ≫ deRhamMap _) s)))).trans
          (Category.assoc _ _ _).symm)
  rw [e₁, ← h, ← e₂, h']

end SatakeTheory.Tori

end
