import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.TensorShift
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityProjection

/-!
# Duality commutes with smooth inverse images of classes

A transformation of contravariant functors of complexes, with an exact functor on one side, gives a
transformation of the functors of derived categories, which commutes with shifts if the first one
does.  So the comparison of the inverse image of the dual with the dual of the inverse image along
a smooth map carries the transposes of classes of extensions to each other.

## Main definitions

* `DerivedCategory.dualComparison`: the transformation of the functors of derived categories.

## Main results

* `DerivedCategory.isIso_dualComparison_app`: it is invertible where that of complexes is a
  quasi-isomorphism.
* `ClassicalLanglands.exists_dualityPullback`: duality commutes with smooth inverse images, shifts
  included, on bounded complexes with coherent cohomology.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry Pretriangulated.Opposite
  DerivedCategory

namespace DerivedCategory

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {F : A ⥤ B} [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]
  {P : (CochainComplex A ℤ)ᵒᵖ ⥤ CochainComplex A ℤ}
  {P' : (CochainComplex B ℤ)ᵒᵖ ⥤ CochainComplex B ℤ}
  {D : (DerivedCategory A)ᵒᵖ ⥤ DerivedCategory A} {D' : (DerivedCategory B)ᵒᵖ ⥤ DerivedCategory B}
  (e : Q.op ⋙ D ≅ P ⋙ Q) (e' : Q.op ⋙ D' ≅ P' ⋙ Q)
  (τ : P ⋙ F.mapHomologicalComplex _ ⟶ (F.mapHomologicalComplex _).op ⋙ P')

/-- The transformation before localizing. -/
def dualComparisonQ : Q.op ⋙ D ⋙ F.mapDerivedCategory ⟶ Q.op ⋙ F.mapDerivedCategory.op ⋙ D' :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight e.hom _ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ F.mapDerivedCategoryFactors.hom ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight τ Q ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ e'.inv ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight ((Functor.opComp _ _).inv ≫ NatTrans.op F.mapDerivedCategoryFactors.hom ≫
      (Functor.opComp _ _).hom) D' ≫ (Functor.associator _ _ _).hom

/-- **The transformation of the functors of derived categories** given by one of the functors of
complexes. -/
def dualComparison : D ⋙ F.mapDerivedCategory ⟶ F.mapDerivedCategory.op ⋙ D' :=
  Localization.liftNatTrans Q.op (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).op
    (Q.op ⋙ D ⋙ F.mapDerivedCategory) (Q.op ⋙ F.mapDerivedCategory.op ⋙ D') _ _
    (dualComparisonQ e e' τ)

theorem whiskerLeft_dualComparison :
    Functor.whiskerLeft Q.op (dualComparison e e' τ) = dualComparisonQ e e' τ := by
  ext K
  exact (Localization.liftNatTrans_app _ _ _ _ _ _ _ K).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- The transformation is invertible where that of complexes is a quasi-isomorphism. -/
theorem isIso_dualComparison_app {K : CochainComplex A ℤ} (hK : QuasiIso (τ.app (op K))) :
    IsIso ((dualComparison e e' τ).app (op (Q.obj K))) := by
  have : IsIso (Q.map (τ.app (op K))) := inferInstance
  have h : IsIso ((dualComparisonQ e e' τ).app (op K)) := by
    unfold dualComparisonQ
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    infer_instance
  rw [← whiskerLeft_dualComparison] at h
  exact h

variable [P.CommShift ℤ] [P'.CommShift ℤ] [D.CommShift ℤ] [D'.CommShift ℤ]
  [NatTrans.CommShift e.hom ℤ] [NatTrans.CommShift e'.hom ℤ] [NatTrans.CommShift τ ℤ]

instance commShift_dualComparison : NatTrans.CommShift (dualComparison e e' τ) ℤ := by
  have h₁ : NatTrans.CommShift (Functor.whiskerRight τ Q) ℤ := inferInstance
  have h₂ : NatTrans.CommShift ((Functor.opComp _ _).inv ≫
      NatTrans.op F.mapDerivedCategoryFactors.hom ≫ (Functor.opComp _ _).hom) ℤ := inferInstance
  have : NatTrans.CommShift (dualComparisonQ e e' τ) ℤ := by
    unfold dualComparisonQ
    infer_instance
  have : NatTrans.CommShift (Functor.whiskerLeft Q.op (dualComparison e e' τ)) ℤ := by
    rw [whiskerLeft_dualComparison]
    infer_instance
  exact NatTrans.commShift_of_whiskerLeft Q.op
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).op _

open ClassicalLanglands.RelativeBimodule in
private theorem isIso_dualComparison_app_of_isQuasiIsoOn {A B : Type (u + 1)} [Category.{u} A]
    [Category.{u} B] [Abelian A] [Abelian B] [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]
    {F : A ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {P : (CochainComplex A ℤ)ᵒᵖ ⥤ CochainComplex A ℤ}
    {P' : (CochainComplex B ℤ)ᵒᵖ ⥤ CochainComplex B ℤ}
    {D : (DerivedCategory A)ᵒᵖ ⥤ DerivedCategory A} {D' : (DerivedCategory B)ᵒᵖ ⥤ DerivedCategory B}
    (e : Q.op ⋙ D ≅ P ⋙ Q) (e' : Q.op ⋙ D' ≅ P' ⋙ Q)
    {τ : P ⋙ onComplexes F ⟶ (onComplexes F).op ⋙ P'} {S : ObjectProperty (DerivedCategory A)}
    [S.IsClosedUnderIsomorphisms] (hτ : IsQuasiIsoOn (fun K => S (Q.obj K)) τ)
    (M : DerivedCategory A) (hM : S M) : IsIso ((dualComparison e e' τ).app (op M)) :=
  (NatTrans.isIso_app_iff_of_iso _ (Q.objObjPreimageIso M).op).2 (isIso_dualComparison_app _ _ _
    (hτ _ (S.prop_of_iso (Q.objObjPreimageIso M).symm hM)))

end DerivedCategory

namespace ClassicalLanglands

namespace RelativeBimodule

open TopologicalSpace SheafHomComplex

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f A.obj R.obj)
  {K : Type u} [CommRing K] {α : CentralConstants K R} {γ : CentralConstants K A}
  {hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf}
  (hc : (T.overInverseImage hT).HasConstants γ (α.pullback f))
  {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₀ ψ₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ ψ : R ⟶ E}
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ ψ₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hψ : ψ.hom = ψ₀ ≫ toE)
  {Q' : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {φ₀' ψ₀' : A.obj ⟶ Q'} {toE' : Q' ⟶ E'.obj} {φ' ψ' : A ⟶ E'}
  (h' : IsTensorPair γ.toRingHom γ.toRingHom φ₀' ψ₀')
  (hφ' : φ'.hom = φ₀' ≫ toE') (hψ' : ψ'.hom = ψ₀' ≫ toE')
  (hcomm : ∀ W r s, φ.hom.app W r * ψ.hom.app W s = ψ.hom.app W s * φ.hom.app W r)
  (hcomm' : ∀ W r s, φ'.hom.app W r * ψ'.hom.app W s = ψ'.hom.app W s * φ'.hom.app W r)
  {J : CochainComplex (SheafOfModules.{u} E) ℤ} {I : CochainComplex (SheafOfModules.{u} E') ℤ}

/-- A quasi-isomorphism of lifts gives a pairing whose map is a quasi-isomorphism at the free
module of rank one. -/
theorem exists_quasiIso_tensorDualApp (g : (onComplexes (T.liftTensor @hc h hφ hψ)).obj J ⟶
      (onComplexes (T.liftHom @hc h' hφ' hψ')).obj I) [QuasiIso g] :
    ∃ b : T.TensorPairing φ ψ φ' ψ' J I,
      QuasiIso ((b.tensorDual hcomm hcomm').app (op (unitComplex R))) :=
  ⟨_, T.quasiIso_tensorDual_app_unitComplex @hc h hφ hψ h' hφ' hψ' hcomm hcomm' g⟩

/-- A quasi-isomorphism of lifts gives a transformation of the functors of derived categories,
however the functors of complexes are written. -/
private theorem exists_dualComparison [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} A)] [PreservesFiniteLimits T.sheafTensorOnSheaves]
    [PreservesFiniteColimits T.sheafTensorOnSheaves] {P : ObjectProperty (SheafOfModules.{u} R)}
    [P.IsClosedUnderIsomorphisms] (hP : IsLocallyGenerated P) (hf : T.IsStalkFlat)
    (hJ : CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj J))
    (hI : CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ').mapHomologicalComplex (ComplexShape.up ℤ)).obj I))
    (hg : ∃ g : (onComplexes (T.liftTensor @hc h hφ hψ)).obj J ⟶
      (onComplexes (T.liftHom @hc h' hφ' hψ')).obj I, QuasiIso g)
    {F : (CochainComplex (SheafOfModules.{u} R) ℤ)ᵒᵖ ⥤ CochainComplex (SheafOfModules.{u} R) ℤ}
    [cF : F.CommShift ℤ] (hF : SheafHomComplex.functor hcomm J = F)
    (hcF : HEq (inferInstance : (SheafHomComplex.functor hcomm J).CommShift ℤ) cF)
    {F' : (CochainComplex (SheafOfModules.{u} A) ℤ)ᵒᵖ ⥤ CochainComplex (SheafOfModules.{u} A) ℤ}
    [cF' : F'.CommShift ℤ] (hF' : SheafHomComplex.functor hcomm' I = F')
    (hcF' : HEq (inferInstance : (SheafHomComplex.functor hcomm' I).CommShift ℤ) cF')
    {D : (DerivedCategory (SheafOfModules.{u} R))ᵒᵖ ⥤ DerivedCategory (SheafOfModules.{u} R)}
    [D.CommShift ℤ] (e : DerivedCategory.Q.op ⋙ D ≅ F ⋙ DerivedCategory.Q)
    (he : NatTrans.CommShift e.hom ℤ)
    {D' : (DerivedCategory (SheafOfModules.{u} A))ᵒᵖ ⥤ DerivedCategory (SheafOfModules.{u} A)}
    [D'.CommShift ℤ] (e' : DerivedCategory.Q.op ⋙ D' ≅ F' ⋙ DerivedCategory.Q)
    (he' : NatTrans.CommShift e'.hom ℤ) :
    ∃ τ : D ⋙ T.sheafTensorOnSheaves.mapDerivedCategory ⟶
        T.sheafTensorOnSheaves.mapDerivedCategory.op ⋙ D',
      NatTrans.CommShift τ ℤ ∧ ∀ A, boundedHomologyIn P A → IsIso (τ.app (op A)) := by
  subst hF hF'
  obtain rfl := eq_of_heq hcF
  obtain rfl := eq_of_heq hcF'
  obtain ⟨g, _⟩ := hg
  obtain ⟨b, hb⟩ := T.exists_quasiIso_tensorDualApp @hc h hφ hψ h' hφ' hψ' hcomm hcomm' g
  have := TensorPairing.commShift_tensorDual b hcomm hcomm'
  exact ⟨dualComparison e e' (b.tensorDual hcomm hcomm'), inferInstance,
    isIso_dualComparison_app_of_isQuasiIsoOn e e'
      (b.isQuasiIsoOn_tensorDual hcomm hcomm' hP hf hb)⟩

end RelativeBimodule

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (f : X ⟶ Y)
  [PreservesFiniteLimits (transferBimodule f).sheafTensorOnSheaves]
  [PreservesFiniteColimits (transferBimodule f).sheafTensorOnSheaves]

/-- **Duality commutes with the inverse image along a smooth map**, shifts included, on bounded
complexes with coherent cohomology. -/
theorem exists_dualityPullback [IsAlgClosed k] (d : ℕ) [SmoothOfRelativeDimension d f.left] :
    ∃ τ : duality Y ⋙ (transferBimodule f).sheafTensorOnSheaves.mapDerivedCategory ⟶
        (transferBimodule f).sheafTensorOnSheaves.mapDerivedCategory.op ⋙ duality X,
      NatTrans.CommShift τ ℤ ∧
        ∀ A, boundedHomologyIn (IsCoherentDModule (X := Y)) A → IsIso (τ.app (op A)) := by
  have : Smooth f.left := SmoothOfRelativeDimension.smooth d f.left
  exact (transferBimodule f).exists_dualComparison (hasConstants_transferBimodule f)
    (isTensorPair_biOperators Y) (toE := toBiOperatorSheaf Y) (φ := firstFactor Y)
    (ψ := secondFactor Y) rfl rfl (isTensorPair_biOperators X) (toE' := toBiOperatorSheaf X)
    (φ' := firstFactor X) (ψ' := secondFactor X) rfl rfl
    (RelativeBimodule.commuteWith_factors Y) (RelativeBimodule.commuteWith_factors X)
    (RelativeBimodule.isLocallyGenerated_isCoherentDModule Y) (isStalkFlat_transferBimodule f)
    (RelativeBimodule.isKInjective_congr (isKInjective_firstFactor Y (dualityResolution Y)) rfl)
    (RelativeBimodule.isKInjective_congr (isKInjective_firstFactor X (dualityResolution X)) rfl)
    (RelativeBimodule.exists_quasiIso_congr
      (exists_quasiIso_transferLiftTensor_transferLiftHom f d) rfl rfl)
    (cF := commShift_dualComplexFunctor Y (dualityResolution Y))
    (RelativeBimodule.functor_commuteWith_factors Y (dualityResolution Y)) HEq.rfl
    (cF' := commShift_dualComplexFunctor X (dualityResolution X))
    (RelativeBimodule.functor_commuteWith_factors X (dualityResolution X)) HEq.rfl
    (dualityQIso Y) (commShift_dualityQIso Y) (dualityQIso X) (commShift_dualityQIso X)

end ClassicalLanglands

end
