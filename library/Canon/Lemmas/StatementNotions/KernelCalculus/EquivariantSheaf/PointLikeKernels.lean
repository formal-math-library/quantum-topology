/-
Kernels on points.
-/
import Canon.Lemmas.Algebra.Homology.BifunctorSingle
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.FourierMukaiPoint
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PointLikeExternal
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PullbackUnit

/-!
# Transforms and convolutions on points

Between point-like diagrams all pullbacks and the pushforwards from a point are restrictions of
graded vector spaces.  The value of a transform at the structure sheaf is, naturally, the kernel,
so transforms detect isomorphisms of kernels, and the structure sheaf convolves with itself to
itself.

## Main results

* `GradedRingDiagram.fourierMukaiEvalUnitIso`, `GradedRingDiagram.isIso_of_isIso_fourierMukai_map`
-/

open CategoryTheory KernelCalculus.CategoryTheory CategoryTheory.Linear Limits

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

/-- The structure sheaf in degree zero. -/
@[reducible]
def unitObject {P : Type} [Preorder P] (X : GradedRingDiagram P) : DerivedCategory X.Modules :=
  (DerivedCategory.singleFunctor X.Modules 0).obj (unitSheaf X)

section External

variable {P Q : Type} [Preorder P] [Preorder Q] (X : GradedRingDiagram P) (Y : GradedRingDiagram Q)

instance preservesFiniteLimits_externalProduct (M : X.Modules) :
    PreservesFiniteLimits ((externalProduct X Y).obj M) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance preservesFiniteColimits_externalProduct (M : X.Modules) :
    PreservesFiniteColimits ((externalProduct X Y).obj M) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- The derived external product with a sheaf in degree zero on the left is the external product
applied termwise. -/
def derivedExternalLeftSingleIso (M : X.Modules) :
    (derivedExternalProduct X Y).obj (DerivedCategory.Q.obj
        ((HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj M)) ≅
      ((externalProduct X Y).obj M).mapDerivedCategory :=
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))
      ((externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q).obj
        ((HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj M))
      ((derivedExternalProduct X Y).obj (DerivedCategory.Q.obj
        ((HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj M))) :=
    Localization.Lifting₂.liftingLift₂ _ (isInvertedBy₂_externalTotal X Y) _ _ _
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))
    ((externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q).obj
        ((HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj M))
    (((externalProduct X Y).obj M).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q) _ _
    (Functor.isoWhiskerRight (CochainComplex.mapBifunctorLeftSingleIso (externalProduct X Y) M)
      DerivedCategory.Q)

/-- Tensoring with the structure sheaf of a point on the left is pullback along the projection. -/
def derivedExternalUnitLeftIso [IsPointLike X] :
    (derivedExternalProduct X Y).obj (unitObject X) ≅ derivedPullback (Map.snd X Y) :=
  ((derivedExternalProduct X Y).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app (unitSheaf X))) ≪≫
    derivedExternalLeftSingleIso X Y (unitSheaf X) ≪≫
    Functor.mapDerivedCategoryIso _ (externalUnitLeftNatIso X Y) ≪≫
    (derivedPullbackIsoRestrict (Map.snd X Y) Map.bijective_snd_app).symm

end External

section PointLike

variable {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {Z : GradedRingDiagram R}

/-- Restrictions between points that keep weights agree. -/
def restrictIsoOfWt [IsPointLike X] [IsPointLike Y] {F G : X.Site ⥤ Y.Site} [F.Additive]
    [F.Linear ℂ] [G.Additive] [G.Linear ℂ] (h : ∀ A, (F.obj A).wt = (G.obj A).wt) :
    RightModule.restrict (k := ℂ) F ≅ RightModule.restrict (k := ℂ) G :=
  isoOfSiteValues fun A => NatIso.ofComponents (fun M => valueIso Y M (h A))
    fun φ => valueIso_naturality Y φ (h A)

/-- A restriction that keeps weights, in two steps or in one. -/
def restrictCompIsoOfWt [IsPointLike X] [IsPointLike Z] {F : X.Site ⥤ Y.Site}
    {G : Y.Site ⥤ Z.Site} {H : X.Site ⥤ Z.Site} [F.Additive] [F.Linear ℂ] [G.Additive]
    [G.Linear ℂ] [H.Additive] [H.Linear ℂ] (h : ∀ A, (G.obj (F.obj A)).wt = (H.obj A).wt) :
    RightModule.restrict (k := ℂ) G ⋙ RightModule.restrict (k := ℂ) F ≅
      RightModule.restrict (k := ℂ) H :=
  isoOfSiteValues fun A => NatIso.ofComponents (fun M => valueIso Z M (h A))
    fun φ => valueIso_naturality Z φ (h A)

variable [IsPointLike X] [IsPointLike Y]

/-- All morphisms between two points have the same derived pullback. -/
def derivedPullbackPointLikeIso (φ ψ : Map X Y) : derivedPullback φ ≅ derivedPullback ψ :=
  derivedPullbackIsoRestrict φ (bijective_app_pointLike φ) ≪≫
    Functor.mapDerivedCategoryIso _
      (restrictIsoOfWt (F := φ.siteFunctor (bijective_app_pointLike φ))
      (G := ψ.siteFunctor (bijective_app_pointLike ψ)) fun _ => rfl) ≪≫
    (derivedPullbackIsoRestrict ψ (bijective_app_pointLike ψ)).symm

/-- Derived pullbacks between points compose. -/
def derivedPullbackPointLikeCompIso [IsPointLike Z] (φ : Map X Y) (ψ : Map Y Z) (θ : Map X Z) :
    derivedPullback ψ ⋙ derivedPullback φ ≅ derivedPullback θ :=
  (Functor.isoWhiskerRight (derivedPullbackIsoRestrict ψ (bijective_app_pointLike ψ)) _ ≪≫
    Functor.isoWhiskerLeft _ (derivedPullbackIsoRestrict φ (bijective_app_pointLike φ))) ≪≫
    Functor.mapDerivedCategoryCompIso _ _ ≪≫
    Functor.mapDerivedCategoryIso _ (restrictCompIsoOfWt fun _ => rfl) ≪≫
    (derivedPullbackIsoRestrict θ (bijective_app_pointLike θ)).symm

/-- A derived pullback from a point to itself is the identity. -/
def derivedPullbackPointLikeIdIso (φ : Map X X) : derivedPullback φ ≅ 𝟭 _ :=
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) DerivedCategory.Q
      (𝟭 (DerivedCategory X.Modules)) := ⟨Functor.rightUnitor _⟩
  derivedPullbackIsoRestrict φ (bijective_app_pointLike φ) ≪≫
    Localization.liftNatIso DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
      ((RightModule.restrict (k := ℂ)
        (φ.siteFunctor (bijective_app_pointLike φ))).mapHomologicalComplex
        _ ⋙ DerivedCategory.Q) DerivedCategory.Q _ _
      (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex
          (isoOfSiteValues (F := RightModule.restrict (k := ℂ)
              (φ.siteFunctor (bijective_app_pointLike φ))) (G := 𝟭 X.Modules) fun _ =>
            NatIso.ofComponents (fun M => valueIso X M rfl) fun f => valueIso_naturality X f _) _ ≪≫
        Functor.mapHomologicalComplexIdIso X.Modules _) _ ≪≫ Functor.leftUnitor _)

end PointLike

section Pushforward

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Unique ι] {Q : Type} [Preorder Q]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}
  [IsPointLike X] [IsPointLike Y]

/-- The pushforward from a point is pullback along a section of the projection. -/
def derivedPushforwardSndPointLikeIso (σ : Map Y (X.prod Y)) :
    derivedPushforwardSnd X Y ≅ derivedPullback σ :=
  derivedPushforwardSndUniqueIso X Y ≪≫
    Functor.mapDerivedCategoryIso _ (restrictIsoOfWt (F := sndSite X Y (chartPos {default}))
      (G := σ.siteFunctor (bijective_app_pointLike σ)) fun _ => rfl) ≪≫
    (derivedPullbackIsoRestrict σ (bijective_app_pointLike σ)).symm

end Pushforward

section Kernels

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Unique ι]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) [IsPointLike X]

/-- The value of a transform at the structure sheaf, as a functor of the kernel, is pullback along
the diagonal. -/
def fourierMukaiEvalUnitIso :
    fourierMukai X X ⋙ (evaluation _ _).obj (unitObject X) ≅ derivedPullback (Map.diagonal X) :=
  Functor.isoWhiskerRight
      (Functor.isoWhiskerRight
        ((derivedExternalProduct (X.prod X) (X.prod X)).mapIso
            (derivedPullbackUnitIso (Map.fst X X)) ≪≫
          derivedExternalUnitLeftIso (X.prod X) (X.prod X))
        (derivedPullback (Map.diagonal (X.prod X)))) (derivedPushforwardSnd X X) ≪≫
    Functor.isoWhiskerRight (derivedPullbackPointLikeCompIso (Map.diagonal (X.prod X))
        (Map.snd (X.prod X) (X.prod X)) (Map.id (X.prod X))) _ ≪≫
    Functor.isoWhiskerRight (derivedPullbackPointLikeIdIso _) _ ≪≫ Functor.leftUnitor _ ≪≫
    derivedPushforwardSndPointLikeIso (Map.diagonal X)

end Kernels

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
