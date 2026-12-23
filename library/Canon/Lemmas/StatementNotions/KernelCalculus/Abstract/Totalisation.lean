/-
Totalisations of functors to complexes on derived categories.
-/
import Canon.Lemmas.Algebra.Homology.TotalisationShortExact
import Canon.Lemmas.StatementNotions.KernelCalculus.Abstract.Pointwise

/-!
# Totalisations on derived categories

The arguments on derived functors given by totalisations are made here once, for arbitrary abelian
categories.
-/

universe w v v' u u'

open CategoryTheory Limits ComplexShape

noncomputable section

namespace KernelCalculus.HomologicalComplex₂

open _root_.HomologicalComplex₂

open KernelCalculus

variable {A : Type u'} [Category.{v'} A] [Abelian A] {B : Type u} [Category.{v} B] [Abelian B]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)] (Φ : A ⥤ CochainComplex B ℤ)
  [Φ.Additive]

section Lifting

variable [HasDerivedCategory B]
  (h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy
    (@totalisation A _ _ B _ _ _ Φ (Functor.preservesZeroMorphisms_of_additive Φ) ⋙
      DerivedCategory.Q))

variable [HasDerivedCategory A]

/-- The isomorphism `derivedTotalisationFactors` for the zero morphisms of complexes. -/
def derivedTotalisationIso :
    DerivedCategory.Q ⋙ derivedTotalisation Φ h ≅ totalisation Φ ⋙ DerivedCategory.Q :=
  derivedTotalisationFactors Φ h

/-- The composite of two exact functors with a functor given by a totalisation. -/
@[implicit_reducible]
def mapMapLifting {E E' : Type*} [Category E] [Abelian E] [HasDerivedCategory E] [Category E']
    [Abelian E'] [HasDerivedCategory E'] (F : E ⥤ E') [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (F' : E' ⥤ A) [F'.Additive] [PreservesFiniteLimits F']
    [PreservesFiniteColimits F'] {Ψ : DerivedCategory A ⥤ DerivedCategory B}
    (e : DerivedCategory.Q ⋙ Ψ ≅ totalisation Φ ⋙ DerivedCategory.Q) :
    Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso E (up ℤ))
      (totalisation ((F ⋙ F') ⋙ Φ) ⋙ DerivedCategory.Q)
      ((F.mapDerivedCategory ⋙ F'.mapDerivedCategory) ⋙ Ψ) :=
  ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ F'.mapDerivedCategoryFactors ≪≫
        (Functor.associator _ _ _).symm) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (totalisationPrecompIso (F ⋙ F') Φ) DerivedCategory.Q⟩

end Lifting

variable [∀ n, HasColimitsOfShape (Discrete (totalDegree n)) B]
  {R : Type*} [Ring R] {σ : Type*} {G : σ → B ⥤ ModuleCat.{w} R} [∀ i, (G i).Additive]
  [∀ i, PreservesFiniteLimits (G i)] [∀ i, PreservesFiniteColimits (G i)]
  [∀ L : HomologicalComplex₂ (ModuleCat.{w} R) (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  [∀ (i : σ) (J : Type), PreservesColimitsOfShape (Discrete J) (G i)]
  (hG : JointlyReflectIsomorphisms G)

omit [∀ n, HasColimitsOfShape (Discrete (totalDegree n)) B] in
include hG in
/-- A natural map to an exact functor in degree `0` that is a quasi-isomorphism at every object
totalises to a quasi-isomorphism at every complex. -/
theorem quasiIso_totalisationMap_toSingle [Φ.PreservesMonomorphisms] {J : A ⥤ B} [J.Additive]
    [J.PreservesMonomorphisms] (τ : Φ ⟶ J ⋙ HomologicalComplex.single B (up ℤ) 0)
    (h : ∀ M, τ.IsQuasiIsoAt M) :
    (HomologicalComplex.quasiIso B (up ℤ)).functorCategory _ (totalisationMap τ) := fun K =>
  (HomologicalComplex.mem_quasiIso_iff _).2
    (quasiIso_totalisationMap_app_of_jointlyReflect hG τ h K)

variable [∀ n, HasExactColimitsOfShape (Discrete (totalDegree n)) B] [HasDerivedCategory B]
  {E : Type*} [Category E] [Abelian E] [HasDerivedCategory E]
  (F : E ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [∀ q, PreservesFiniteLimits (Φ ⋙ HomologicalComplex.eval B (up ℤ) q)]
  [∀ q, PreservesFiniteColimits (Φ ⋙ HomologicalComplex.eval B (up ℤ) q)]
  (hΦ : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy
    (@totalisation A _ _ B _ _ _ Φ (Functor.preservesZeroMorphisms_of_additive Φ) ⋙
      DerivedCategory.Q))
  {J : E ⥤ B} [J.Additive] [PreservesFiniteLimits J] [PreservesFiniteColimits J]
  (τ : F ⋙ Φ ⟶ J ⋙ HomologicalComplex.single B (up ℤ) 0)

include hG hΦ in
/-- A natural map to an exact functor that resolves it at the cohomology objects of a bounded
object of the derived category gives an isomorphism there. -/
theorem isIso_app_of_bounded {K : DerivedCategory E}
    (hK : ∃ a b : ℤ, ∀ i, i < a ∨ b < i → IsZero ((DerivedCategory.homologyFunctor E i).obj K))
    (h : ∀ i (H : E), Nonempty (H ≅ (DerivedCategory.homologyFunctor E i).obj K) →
      τ.IsQuasiIsoAt H) {F₀ F₁ F₂ : DerivedCategory E ⥤ DerivedCategory B} (e : F₀ ≅ F₁)
    [Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso E (up ℤ))
      (totalisation (F ⋙ Φ) ⋙ DerivedCategory.Q) F₁]
    [Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso E (up ℤ))
      (J.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q) F₂] {γ : F₀ ⟶ F₂}
    (hγ : γ = e.hom ≫ Localization.liftNatTrans DerivedCategory.Q
      (HomologicalComplex.quasiIso E (up ℤ)) (totalisation (F ⋙ Φ) ⋙ DerivedCategory.Q)
      (J.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q) F₁ F₂
      (Functor.whiskerRight (totalisationMap τ ≫ (totalisationSingleIso J).hom)
        DerivedCategory.Q)) : IsIso (γ.app K) := by
  subst hγ
  obtain ⟨a, b, hab⟩ := hK
  let L := DerivedCategory.Q.objPreimage K
  let i : DerivedCategory.Q.obj L ≅ K := DerivedCategory.Q.objObjPreimageIso K
  have hH (p : ℤ) : (DerivedCategory.homologyFunctor E p).obj K ≅ L.homology p :=
    (DerivedCategory.homologyFunctor E p).mapIso i.symm ≪≫
      (DerivedCategory.homologyFunctorFactors E p).app L
  have : L.IsGE a := (CochainComplex.isGE_iff _ _).2 fun p hp =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      ((hab p (Or.inl hp)).of_iso (hH p).symm)
  have : L.IsLE b := (CochainComplex.isLE_iff _ _).2 fun p hp =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      ((hab p (Or.inr hp)).of_iso (hH p).symm)
  have : QuasiIso ((totalisationMap τ).app L) :=
    quasiIso_totalisationMap_app_of_bounded Φ hG F
      (fun f hf => (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1
        (hΦ f ((HomologicalComplex.mem_quasiIso_iff _).2 hf))) τ (a := a) (b := b) L
      fun p H ⟨j⟩ => h p H ⟨j ≪≫ (hH p).symm⟩
  have : IsIso (DerivedCategory.Q.map ((totalisationMap τ).app L)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 this
  rw [← NatTrans.isIso_app_iff_of_iso _ i, NatTrans.comp_app, Localization.liftNatTrans_app,
    Functor.whiskerRight_app, NatTrans.comp_app, Functor.map_comp]
  infer_instance

end KernelCalculus.HomologicalComplex₂
