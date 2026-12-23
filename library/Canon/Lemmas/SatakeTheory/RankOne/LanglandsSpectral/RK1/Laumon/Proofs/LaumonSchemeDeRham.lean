import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.LaumonTransform
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.SchemeDeRhamPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SchemePresentable

/-!
# Laumon's transform to the de Rham prestack of the abelian variety

Let `B` be dual to the abelian variety `A` and `S` the moduli of line bundles with connection on
`A`.  A line bundle on the product of the stack of `S` with the de Rham prestack of `A` that
restricts on `A × S` to the pullback of the Poincaré bundle, along the map that restricts points
to reduced quotients, has an equivalence as its functor.

See more: Laumon, *Transformation de Fourier généralisée*, Theorem 3.2.1.

## Main results

* `LanglandsSpectral.RankOne.isEquivalence_kernel_schemeDeRham`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack MonObj GrpObj ClassicalLanglands
  SatakeTheory.RankOne.ClassicalLanglands InfinityCat.SymmetricMonoidalInfinityCategory
  LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement.RankOne
  SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures
open SatakeTheory.RankOne.SmoothCrystalsLight (IsExtendedInverseImage)

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option synthInstance.maxHeartbeats 100000

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open SatakeTheory.RankOne

attribute [local instance] Scheme.quasicompactSeparatedGrpObj

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]

variable [IsAlgClosed k]
  {A B : (qcsSchemes k).FullSubcategory}
  [GrpObj A.obj] [IsAbelianVariety A.obj] [GrpObj B.obj] [IsAbelianVariety B.obj]
  [IsCommMonObj A.obj] [Smooth A.obj.hom]
  [A.obj.left.IsSeparated] [CompactSpace A.obj.left] [B.obj.left.IsSeparated]
  [CompactSpace B.obj.left] {V : Over B.obj.left} [GrpObj ((Over.map B.obj.hom).obj V)]
  [IsAffineHom (ClassicalLanglands.point V).left] [Flat (ClassicalLanglands.point V).left]
  [IsMonHom (ClassicalLanglands.point V)]
  [Smooth ((Over.map B.obj.hom).obj V).hom] [((Over.map B.obj.hom).obj V).left.IsSeparated]
  [CompactSpace ((Over.map B.obj.hom).obj V).left]
  {E : SSet.{u + 1}} {L : nerve (Scheme.KFlatTuple (qcsSchemes k)) ⟶ E}
  {q : E ⟶ Scheme.operatorBase (qcsSchemes k)}

/-- **Laumon's transform to the D-modules on the abelian variety is an equivalence.** -/
theorem isEquivalence_kernel_schemeDeRham (hM : IsCoCartesianFamily (moduleFamilyProj k))
    (F : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k)
    (ηF : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
    (hηF : ∀ X, IsUniversalMapTo IsDerivedStack (ηF.app X)) (D₀ : DiscreteHomotopy k)
    (h : Scheme.IsDerivedQCohFamily (qcsSchemes k) L q)
    {u : ∀ X : (qcsSchemes k).FullSubcategory,
      (Scheme.familyValue q X : SSet.{u + 1}) ⟶ (QCoh (F.obj X.obj) : SSet.{u + 1})}
    (hu : ∀ X, InfinityCat.IsEquivalence (u X))
    (hup : ∀ {X Y : (qcsSchemes k).FullSubcategory} (f : Y ⟶ X) G,
      Scheme.IsFamilyPullback q f G →
        AreNaturallyEquivalent (G ≫ u Y) (u X ≫ underlyingPullback (F.map f.hom)))
    (hut : ∀ X Tq T c, Scheme.IsFamilyTensor q X Tq →
      (qcohMonoidal hM (F.obj X.obj)).IsTensorProduct T →
        AreNaturallyEquivalent ((lift (𝟙 _) (SSet.const c) ≫ Tq) ≫ u X)
          (u X ≫ lift (𝟙 _) (SSet.const ((u X).app _ c)) ≫ T))
    (hsingle : ∀ (c : InfinityCat.RelativeLocalization.CocartesianLifts
        (Scheme.KFlatTuple.proj (P := qcsSchemes k)))
      (Λ₀ : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
        kFlatFibre X ⟶ QCohTensor (F.obj X.obj)),
      IsExtendedInverseImage (smoothStackMap F ηF) c D₀ Λ₀ →
      ∀ (X : (smoothSeparatedFiniteType k).FullSubcategory)
        (s₀ : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ kFlatFibre X),
        s₀ ≫ (operatorFibre (Scheme.KFlatTuple.proj
            (P := smoothSeparatedFiniteType k)) X).ι = nerveMap (Scheme.KFlatTuple.single X) →
        AreNaturallyEquivalentOver (qcohProj (F.obj X.obj))
          (h.modelLocalization (qcsScheme smoothSeparatedFiniteType_le_qcsSchemes X) ≫
            u (qcsScheme smoothSeparatedFiniteType_le_qcsSchemes X) ≫
              (QCoh (F.obj X.obj)).ι)
          (s₀ ≫ Λ₀ X))
    {ψ : ∀ X : (qcsSchemes k).FullSubcategory,
      X.obj.left.LineClass →* SheafClasses (F.obj X.obj)}
    (hψn : ∀ (X Y : (qcsSchemes k).FullSubcategory) (f : Y ⟶ X) (a : X.obj.left.LineClass),
      ψ Y (Scheme.LineClass.along f.hom a) = pullbackClass (F.map f.hom) (ψ X a))
    (hψu : ∀ (X : (qcsSchemes k).FullSubcategory) (M : X.obj.left.Modules) (hMi : M.IsInvertible)
      (c : (Scheme.familyValue q X : SSet.{u + 1}) _⦋0⦌), Scheme.IsPlacedSheaf q L M 0 c →
        sheafClass ((u X).app _ c) = ψ X (Scheme.LineClass.mk M hMi))
    {Pd : RigidifiedLineBundle η[A.obj] B.obj} (hPd : IsDualAbelianVariety A.obj B.obj Pd)
    (hlaw : Pd.IsTensorLaw) (Fr : InvariantFrame A.obj)
    (hg : topologicalKrullDim A.obj.left = Fr.rank)
    (P : ConnectionLineBundle A.obj ((Over.map B.obj.hom).obj V))
    (e₀ : (connectionFunctor Fr Pd.bundle.2).RepresentableBy V)
    (φ₀ : (Scheme.Modules.pullback (A.obj ◁ ClassicalLanglands.point V).left).obj Pd.bundle.1 ≅
      P.obj)
    (hpoint : (FrameDerivative.ofConnection P.connection).congrIso φ₀ = e₀.homEquiv (𝟙 V))
    (hS : qcsSchemes k ((Over.map B.obj.hom).obj V))
    (hΓ : Function.Surjective
      (((Over.map B.obj.hom).obj V).hom.appTop : _ → Γ(((Over.map B.obj.hom).obj V).left, ⊤)))
    (hW : IsPerfectArtinStack (F.obj ((Over.map B.obj.hom).obj V)))
    (hV : IsPerfectArtinStack (F.obj B.obj))
    {K : (QCoh (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) (schemeDeRham A.obj)) :
      SSet.{u + 1}) _⦋0⦌}
    (hKl : IsLineBundle (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) (schemeDeRham A.obj)) K)
    (hK : ∀ g : F.obj A.obj ⟶ schemeDeRham A.obj,
      (ηF.app A.obj).left ≫ Hom.points g = nerveMap (reduceElements A.obj) ≫
        PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k) →
      let Y : (qcsSchemes k).FullSubcategory := ⟨_, hS⟩
      let f : Y ⟶ B := ObjectProperty.homMk (ClassicalLanglands.point V)
      pullbackClass (prod.lift (F.map (snd A Y).hom) (F.map (fst A Y).hom ≫ g)) (sheafClass K) =
        ψ (A ⊗ Y) (Scheme.LineClass.along (A ◁ f).hom
          (Scheme.LineClass.mk Pd.bundle.1 Pd.bundle.2 : (A ⊗ B).obj.left.LineClass)))
    {S : underlyingQCat
        (qcohMonoidal hM (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) (schemeDeRham A.obj)))
        ⟶
      underlyingQCat (qcohMonoidal hM (schemeDeRham A.obj))}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hM (schemeDeRham A.obj))
      (D := qcohMonoidal hM (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V))
        (schemeDeRham A.obj)))
      (isSymMonFunctor_pullback hM
        (prod.snd (F.obj ((Over.map B.obj.hom).obj V)) (schemeDeRham A.obj)))) S)
    {T : (QCoh (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) (schemeDeRham A.obj)) :
       SSet.{u + 1}) ⊗
        (QCoh (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) (schemeDeRham A.obj)) :
          SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) (schemeDeRham A.obj)) :
        SSet.{u + 1})}
    (hT : (qcohMonoidal hM (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V))
      (schemeDeRham A.obj))).IsTensorProduct T) :
    InfinityCat.IsEquivalence (X := (QCoh (F.obj ((Over.map B.obj.hom).obj V)) : SSet.{u + 1}))
      (Y := (QCoh (schemeDeRham A.obj) : SSet.{u + 1}))
      (underlyingPullback (prod.fst (F.obj ((Over.map B.obj.hom).obj V)) (schemeDeRham A.obj)) ≫
        (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) := by
  have := hM.1.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  obtain ⟨s, hs⟩ := exists_isToDeRham (F.obj A.obj)
  obtain ⟨φ, hφ, hgη⟩ := exists_deRham_schemeDeRham (ηF.app A.obj)
    (isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ (hηF A.obj)) hs
  obtain ⟨hQ, hD⟩ := exists_isPresentable_qcoh_deRham_schemePrestack A.obj
  exact isEquivalence_kernel_deRham hM F ηF hηF D₀ h hu hup hut hsingle hψn hψu hPd hlaw Fr hg
    P e₀ φ₀ hpoint hS hΓ hW hV hs φ (isEquivalence_underlying_pullback_of_fibrewise φ hφ) hD hKl
    (hK _ hgη) adjS hT

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
