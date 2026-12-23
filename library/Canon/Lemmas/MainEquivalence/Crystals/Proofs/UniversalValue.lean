import Canon.Lemmas.MainEquivalence.Covectors.TwistedFunctors
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ModuleCrystals
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.UniversalPoint
import Canon.Lemmas.MainEquivalence.Crystals.UnitMultiples
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ChartValues

/-!
# The crystal of the operators and modules at the universal point

In coordinates the crystal of the operators of a smooth algebra, as a module over themselves,
corepresents the modules of crystals at the universal point, and right multiplication by functions
on it is multiplication on the modules.

## Main result

* `SatakeTheory.CoarseFunctor.Joint.exists_universal_valueFunctor`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory InfinityCat AlgebraicGeometry
open SSet.Truncated (HomotopyCategory)

/-- The functor of a composite on homotopy categories. -/
def SSet.hoMapIso {U V W : SSet.{u}} {a : U ⟶ V} {b : V ⟶ W} {c : U ⟶ W} (h : a ≫ b = c) :
    (hoFunctor.map a).toFunctor ⋙ (hoFunctor.map b).toFunctor ≅ (hoFunctor.map c).toFunctor :=
  eqToIso (congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp a b).symm.trans
    (congrArg hoFunctor.map h)))

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- Restriction of sections followed by the value at a vertex is the value at its image. -/
theorem underlyingMap_restrictTo_valueAt {K K' : SSet.{u + 1}} {g : K ⟶ DGAlgebra k}
    {g₁ : K' ⟶ DGAlgebra k} (a : K' ⟶ K)
    (h : a ▷ NFin.{u + 1} ≫ g ▷ NFin.{u + 1} = g₁ ▷ NFin.{u + 1}) {z : K' _⦋0⦌} {w : K _⦋0⦌}
    (hw : a.app _ z = w) {v : (DGAlgebra k) _⦋0⦌} (h₁ : g₁.app _ z = v) (h₂ : g.app _ w = v) :
    InfinityCat.underlyingMap (coCartesianSectionsRestrictTo (moduleFamilyProj k) a h)
        (coCartesianSectionsRestrictTo_proj a h) ≫ moduleSectionsValueAt g₁ z h₁ =
      moduleSectionsValueAt g w h₂ := by
  subst hw
  rw [← cancel_mono ((underlying (modProj v)).ι ≫ (Mod v).ι), Category.assoc,
    moduleSectionsValueAt_ι, moduleSectionsValueAt_ι, InfinityCat.underlyingMap_ι_assoc,
    coCartesianSectionsRestrictTo_comp_eval]

/-- The value of sheaves at a dg point is that of sections of modules. -/
theorem moduleSectionsValueAt_eq_pointValue {Y : Prestack k}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra Y).app _ y = algebraVertex R) :
    moduleSectionsValueAt (Prestack.dgPoints.algebra Y) y hy = Prestack.pointValue hy := by
  refine (cancel_mono (moduleCategoryIncl R)).1 ((moduleSectionsValueAt_ι _ _ _).trans
    (Eq.trans ?_ (Prestack.pointValue_incl hy).symm))
  ext d z
  rfl

open SmoothCrystals

attribute [local instance] functionsModule

namespace SmoothCrystals.PointModels

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] {Q : PointModels k R}

/-- **The crystal of the operators corepresents the value at the universal point**, and functions
act on both sides. -/
theorem exists_universal_evalUniversal (hQ : Q.IsResolved) (hC : CorepresentsEvaluation hQ)
    (n : ℤ) :
    ∃ (U : hoFunctor.obj (moduleCategory Q.universalAlg))
      (u : U ⟶ (hoFunctor.map Q.evalUniversal).toFunctor.obj
        ((nerveToHo ⋙ (hoFunctor.map (crystalSections hQ)).toFunctor).obj (operatorsComplex n))),
      (∀ M, Function.Bijective fun g : (nerveToHo ⋙ (hoFunctor.map
        (crystalSections hQ)).toFunctor).obj (operatorsComplex n) ⟶ M =>
          u ≫ (hoFunctor.map Q.evalUniversal).toFunctor.map g) ∧
      ∀ (φ : operatorsComplex n ⟶ operatorsComplex n) (r : R),
        (φ.f (-n)).hom (ModuleCat.singleRingOne (differentialOperators k R) (-n)) =
          functionsHom k R r • ModuleCat.singleRingOne (differentialOperators k R) (-n) →
        ∃ a : U ⟶ U, a ≫ u = u ≫ (hoFunctor.map Q.evalUniversal).toFunctor.map
          ((nerveToHo ⋙ (hoFunctor.map (crystalSections hQ)).toFunctor).map φ) := by
  obtain ⟨f, hf⟩ := Q.exists_isUnitCycle n
  refine ⟨_, moduleClass (R := Q.universalAlg) f ≫ eqToHom (congrArg LeftClass.hoObj
    (Q.evalUniversal_crystalSections hQ (operatorsComplex n)).symm), fun M => ?_, fun φ r h => ?_⟩
  · obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective M
    refine (congrArg Function.Bijective (funext fun g => ?_)).mp (hC n f hf b)
    exact (Category.assoc _ _ _).symm
  · obtain ⟨x, rfl⟩ : ∃ x : CommDGAlgCat.zeroCycles Q.universalAlg.1, Q.zeroCyclesAug x = r := by
      obtain ⟨y, rfl⟩ := (bijective_zeroHomologyAug hQ).2 r
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨x, rfl⟩
    refine ⟨moduleClass (R := Q.universalAlg) (SemifreeModule.unitShiftScalar n x), ?_⟩
    have h₁ : moduleClass (R := Q.universalAlg) (f ≫ (Q.universalModules.map
        (𝟙 (operatorsComplex n))).hom) = moduleClass (R := Q.universalAlg) f :=
      congrArg (moduleClass (R := Q.universalAlg)) ((congrArg
        (fun g => f ≫ InducedCategory.Hom.hom g) (Q.universalModules.map_id _)).trans
          (Category.comp_id f))
    have h₂ : moduleClass (R := Q.universalAlg) (SemifreeModule.unitShiftScalar n x) ≫
        moduleClass (R := Q.universalAlg) f = moduleClass (R := Q.universalAlg) f ≫
          moduleClass (R := Q.universalAlg) (Q.universalModules.map φ).hom :=
      (congrArg (_ ≫ ·) h₁.symm).trans
        ((moduleClass_unitShiftScalar_comp hf x (φ := 𝟙 _) (ψ := φ) h).trans
          (moduleClass_comp _ _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
    refine (comp_eqToHom_comp_conj _ _ _ _).symm.trans (congrArg (_ ≫ ·) ?_)
    exact (classesMap_evalUniversal_crystalSections hQ φ).symm

end SmoothCrystals.PointModels

section Point

variable (k) (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R]

/-- The value at the universal point, over the points of finite type. -/
abbrev finiteTypeValue := moduleSectionsValueAt
  (nerveMap (finiteTypePoints k R).ι ≫ (PointModels.standard k R).pointAlgebras)
    (universalFiniteType k R) (pointAlgebras_universalFiniteType k R)

/-- Over the points of finite type it is the value of sections at the universal point. -/
theorem restrictFiniteType_value :
    restrictFiniteType k R ≫ finiteTypeValue k R = (PointModels.standard k R).evalUniversal :=
  (underlyingMap_restrictTo_valueAt (nerveMap (finiteTypePoints k R).ι)
    (comp_whiskerRight _ (PointModels.standard k R).pointAlgebras NFin.{u + 1}).symm
      (show (nerveMap (finiteTypePoints k R).ι).app _ (universalFiniteType k R) =
        PointModels.universalVertex from ComposableArrows.ext₀ rfl) _
          (PointModels.standard k R).pointAlgebras_universalVertex).trans
    (PointModels.standard k R).evalUniversal_eq_moduleSectionsValueAt.symm

/-- On the de Rham prestack it is the value at the universal dg point. -/
theorem restrictSchemeDeRham_value :
    restrictSchemeDeRham (𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)))) ≫
      finiteTypeValue k R = Prestack.pointValue (universalDGPoint_algebra k R) :=
  (underlyingMap_restrictTo_valueAt _
      (whiskerRight_schemeDeRhamPoints_algebra
        (𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R))))) rfl _
          (universalDGPoint_algebra k R)).trans (moduleSectionsValueAt_eq_pointValue _)

end Point

end DerivedGeometry

namespace SatakeTheory.CoarseFunctor.Joint

open DerivedGeometry DerivedGeometry.SmoothCrystals DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]

/-- The crystals of complexes on the de Rham prestack and on the classical points agree. -/
theorem IsCrystalFunctor.nonempty_restrict_iso
    {E : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
      AlgSheaves (deRhamSpec k) R} (hE : IsCrystalFunctor E) :
    Nonempty ((DerivedCategory.Q ⋙ E) ⋙ (hoFunctor.map (restrictSchemeDeRham
        (𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)))))).toFunctor ≅
      (nerveToHo ⋙ (hoFunctor.map (PointModels.crystalSections
        (PointModels.isResolved_standard k R))).toFunctor) ⋙
          (hoFunctor.map (restrictFiniteType k R)).toFunctor) := by
  obtain ⟨b, -, hb, ⟨e⟩⟩ := hE
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin (DGAlgebra k)
  have Ei : InfinityCat.IsEquivalence (restrictFiniteType k R) :=
    isEquivalence_underlyingMap_restrictTo (isCoCartesianFibration_moduleFamilyProj k) _
      (comp_whiskerRight _ (PointModels.standard k R).pointAlgebras NFin.{u + 1}).symm
      (isEquivalence_restrict_finiteTypePoints (PointModels.standard k R))
  have := Ei.2.1
  obtain ⟨θ⟩ := hb.nonempty_iso_hoFunctor
  exact ⟨Functor.isoWhiskerRight e _ ≪≫
    Functor.isoWhiskerLeft nerveToHo (hoMapIso rfl ≪≫ θ ≪≫ (hoMapIso rfl).symm)⟩

/-- **In coordinates the crystal of the operators corepresents the modules at the universal
point**, with the action of functions. -/
theorem exists_universal_valueFunctor {n : ℕ} (c : CoordinateSystem k R (Fin n)) :
    ∃ (U : hoFunctor.obj (moduleCategory (PointModels.standard k R).universalAlg))
      (u : U ⟶ (valueFunctor (universalDGPoint_algebra k R)).obj
        ((moduleCrystal k R).obj (DerivedCategory.freeObject (differentialOperators k R)))),
      (∀ M, Function.Bijective fun g : (moduleCrystal k R).obj (DerivedCategory.freeObject _) ⟶ M =>
        u ≫ (valueFunctor (universalDGPoint_algebra k R)).map g) ∧
      ∀ r : R, ∃ a : U ⟶ U, a ≫ u = u ≫ (valueFunctor (universalDGPoint_algebra k R)).map
        ((moduleCrystal k R).map (DerivedCategory.scalarArrow (mulOperator r))) := by
  obtain ⟨σ, _, _, _, _⟩ := c.exists_formallyEtale
  let X := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R))
  have : LocallyOfFiniteType X.hom := locallyOfFiniteType_algSpec (CommAlgCat.of k R)
  have : IsSeparated X.hom := isSeparated_algSpec (CommAlgCat.of k R)
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin (DGAlgebra k)
  have hq := isCoCartesianFibration_moduleFamilyProj (k := k)
  have hQ := PointModels.isResolved_standard k R
  have : (hoFunctor.map (restrictFiniteType k R)).toFunctor.IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingMap_restrictTo hq _
      (comp_whiskerRight _ (PointModels.standard k R).pointAlgebras NFin.{u + 1}).symm
      (isEquivalence_restrict_finiteTypePoints (PointModels.standard k R)))
  have : (hoFunctor.map (restrictSchemeDeRham (𝟙 X))).toFunctor.IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingMap_restrictTo hq _
      (whiskerRight_schemeDeRhamPoints_algebra (𝟙 X))
      (ClassicalPoint.isEquivalence_restrict_schemeDeRham (𝟙 X) (isEquivalence_toAnimated k)))
  obtain ⟨Ω⟩ := (isCrystalFunctor_moduleCrystal k R c).nonempty_restrict_iso
  obtain ⟨U, u, hu, hr⟩ := PointModels.exists_universal_evalUniversal hQ
    (PointModels.corepresentsEvaluation (σ := σ) hQ) 0
  obtain ⟨u', hu', h⟩ := exists_universal_of_isEquivalence (hoMapIso (restrictFiniteType_value k R))
    (hoMapIso (restrictSchemeDeRham_value k R)) Ω hu
  refine ⟨U, u', hu', fun r => ?_⟩
  obtain ⟨a, ha⟩ := hr ((CochainComplex.singleFunctor _ 0).map
    (FilteredAlgebra.rightScalar (MulOpposite.op (mulOperator r)))) r
    (ModuleCat.single_map_rightScalar_one (-0) (mulOperator r))
  exact ⟨a, h _ a ha⟩

end SatakeTheory.CoarseFunctor.Joint

end
