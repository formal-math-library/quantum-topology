import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.FourierSquare
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.KernelComparison
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.MukaiTwist
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.PointTwist
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.SelfMapSquare
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ForgetfulSquare

/-!
# Laumon's transform on stacks is an equivalence

Let `B` be dual to an abelian variety `A` and `S` the moduli of line bundles with connection, over
`B` by an affine `π`.  Let `s : F A ⟶ D` be a map of prestacks such that sheaves on `D` are the
derived category of D-modules on `A`, with `s` forgetting the connection.  If a kernel on
`F S × D` restricts on `F S × F A` to the pullback of the Poincaré bundle, its functor from the
sheaves on `S` to those on `D` is an equivalence.

See more: Laumon, *Transformation de Fourier généralisée*, Theorem 3.2.1; Rothstein, *Sheaves
with connection on abelian varieties*, Theorem 4.5.

## Main results

* `LanglandsSpectral.RankOne.isEquivalence_kernel_fourier`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack MonObj GrpObj ClassicalLanglands
  SatakeTheory.RankOne.ClassicalLanglands InfinityCat.SymmetricMonoidalInfinityCategory
open AlgebraicGeometry.Scheme.Modules (qcProp)

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option synthInstance.maxHeartbeats 100000

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open SatakeTheory.RankOne

attribute [local instance] Scheme.quasicompactSeparatedGrpObj

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {A B : (Scheme.quasicompactSeparated (AlgebraicGeometry.Spec (CommRingCat.of k))).FullSubcategory}
  [GrpObj A.obj] [IsAbelianVariety A.obj] [GrpObj B.obj] [IsAbelianVariety B.obj]
  [IsCommMonObj A.obj] [Smooth A.obj.hom]
  [A.obj.left.IsSeparated] [CompactSpace A.obj.left] [B.obj.left.IsSeparated]
  [CompactSpace B.obj.left] {V : Over B.obj.left} [GrpObj ((Over.map B.obj.hom).obj V)]
  [IsAffineHom (ClassicalLanglands.point V).left] [Flat (ClassicalLanglands.point V).left]
  [IsMonHom (ClassicalLanglands.point V)]
  [Smooth ((Over.map B.obj.hom).obj V).hom] [((Over.map B.obj.hom).obj V).left.IsSeparated]
  [CompactSpace ((Over.map B.obj.hom).obj V).left]
  {E : SSet.{u + 1}}
  {L : nerve (Scheme.KFlatTuple
    (Scheme.quasicompactSeparated (AlgebraicGeometry.Spec (CommRingCat.of k)))) ⟶ E}
  {q : E ⟶ Scheme.operatorBase
    (Scheme.quasicompactSeparated (AlgebraicGeometry.Spec (CommRingCat.of k)))}
  [HasDerivedCategory.{u + 1} (qcProp A.obj.left).FullSubcategory]
  [HasDerivedCategory.{u + 1} (qcProp B.obj.left).FullSubcategory]
  [HasDerivedCategory.{u + 1} (qcProp ((Over.map B.obj.hom).obj V).left).FullSubcategory]
  [HasDerivedCategory.{u + 1} (DModule A.obj)]
  [PreservesFiniteLimits (Scheme.Modules.qcPushforward (ClassicalLanglands.point V).left)]
  [PreservesFiniteColimits (Scheme.Modules.qcPushforward (ClassicalLanglands.point V).left)]

/-- **Laumon's transform on stacks is an equivalence**, given crystals on `A` as D-modules. -/
theorem isEquivalence_kernel_fourier (hM : IsCoCartesianFamily (moduleFamilyProj k))
    (F : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k)
    (h : Scheme.IsDerivedQCohFamily
      (Scheme.quasicompactSeparated (AlgebraicGeometry.Spec (CommRingCat.of k))) L q)
    {u : ∀ X : (Scheme.quasicompactSeparated
        (AlgebraicGeometry.Spec (CommRingCat.of k))).FullSubcategory,
      (Scheme.familyValue q X : SSet.{u + 1}) ⟶ (QCoh (F.obj X.obj) : SSet.{u + 1})}
    (hu : ∀ X, InfinityCat.IsEquivalence (u X))
    (hup : ∀ {X Y : (Scheme.quasicompactSeparated
        (AlgebraicGeometry.Spec (CommRingCat.of k))).FullSubcategory}
      (f : Y ⟶ X) G, Scheme.IsFamilyPullback q f G →
        AreNaturallyEquivalent (G ≫ u Y) (u X ≫ underlyingPullback (F.map f.hom)))
    (hut : ∀ X Tq T c, Scheme.IsFamilyTensor q X Tq →
      (qcohMonoidal hM (F.obj X.obj)).IsTensorProduct T →
        AreNaturallyEquivalent ((lift (𝟙 _) (SSet.const c) ≫ Tq) ≫ u X)
          (u X ≫ lift (𝟙 _) (SSet.const ((u X).app _ c)) ≫ T))
    (hprod : InfinityCat.IsEquivalence (underlyingPullback
      (Prestack.prod.lift (F.map (snd A.obj B.obj)) (F.map (fst A.obj B.obj)))))
    (hpt : InfinityCat.IsEquivalence (underlyingPullback (toPoint (F.obj (𝟙_ _)))))
    {Pd : RigidifiedLineBundle η[A.obj] B.obj} (hPd : IsDualAbelianVariety A.obj B.obj Pd)
    (hlaw : Pd.IsTensorLaw) (Fr : InvariantFrame A.obj)
    (hg : topologicalKrullDim A.obj.left = Fr.rank)
    (P : ConnectionLineBundle A.obj ((Over.map B.obj.hom).obj V))
    (e₀ : (connectionFunctor Fr Pd.bundle.2).RepresentableBy V)
    (φ₀ : (Scheme.Modules.pullback (A.obj ◁ ClassicalLanglands.point V).left).obj Pd.bundle.1 ≅
      P.obj)
    (hpoint : (FrameDerivative.ofConnection P.connection).congrIso φ₀ = e₀.homEquiv (𝟙 V))
    (hS : Scheme.quasicompactSeparated (AlgebraicGeometry.Spec (CommRingCat.of k))
      ((Over.map B.obj.hom).obj V))
    (hΓ : Function.Surjective
      (((Over.map B.obj.hom).obj V).hom.appTop : _ → Γ(((Over.map B.obj.hom).obj V).left, ⊤)))
    {D : Prestack k} {s : F.obj A.obj ⟶ D} {d : D ⟶ D}
    (hsd : AreNaturallyEquivalent (underlyingPullback (F.map ι[A.obj] ≫ s))
      (underlyingPullback (s ≫ d)))
    (hd : InfinityCat.IsEquivalence (underlyingPullback d))
    (Λ : DerivedCategory (DModule A.obj) ≌ hoFunctor.obj (QCoh D : SSet.{u + 1}))
    (hΛ : Nonempty (Λ.functor ⋙ (hoFunctor.map (underlyingPullback s)).toFunctor ⋙
      (homotopyEquivalenceOfScheme h A (hu A)).functor ≅
        (forgetQuasicoherent A.obj).mapDerivedCategory))
    (hW : IsPerfectArtinStack (F.obj ((Over.map B.obj.hom).obj V)))
    (hV : IsPerfectArtinStack (F.obj B.obj))
    {P' : underlyingQCat (qcohMonoidal hM (F.obj ((Over.map B.obj.hom).obj V))) ⟶
      underlyingQCat (qcohMonoidal hM (F.obj B.obj))}
    (adjP : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hM (F.obj B.obj))
      (D := qcohMonoidal hM (F.obj ((Over.map B.obj.hom).obj V)))
      (isSymMonFunctor_pullback hM (F.map (ClassicalLanglands.point V)))) P')
    {S : underlyingQCat (qcohMonoidal hM (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) D)) ⟶
      underlyingQCat (qcohMonoidal hM D)}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hM D)
      (D := qcohMonoidal hM (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) D))
      (isSymMonFunctor_pullback hM (Prestack.prod.snd (F.obj ((Over.map B.obj.hom).obj V)) D))) S)
    {T : (QCoh (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) D) : SSet.{u + 1}) ⊗
        (QCoh (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) D) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) D) : SSet.{u + 1})}
    (hT : (qcohMonoidal hM (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) D)).IsTensorProduct
      T)
    (K : (QCoh (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) D) : SSet.{u + 1}) _⦋0⦌)
    (hK : ∀ c, Scheme.IsPlacedSheaf q L (X := A ⊗ B) Pd.bundle.1 0 c →
      ∃ K₀ : (QCoh (Prestack.prod (F.obj B.obj) (F.obj A.obj)) : SSet.{u + 1}) _⦋0⦌,
        IsDualisable (qcohProj (Prestack.prod (F.obj B.obj) (F.obj A.obj))) K₀ ∧
        (∃ e : Edge ((underlyingPullback (Prestack.prod.lift (F.map (snd A B).hom)
            (F.map (fst A B).hom))).app _ K₀) ((u (A ⊗ B)).app _ c), InfinityCat.IsInvertibleEdge e)
            ∧
        ∃ e : Edge
          ((underlyingPullback (Prestack.prod.map (𝟙 (F.obj ((Over.map B.obj.hom).obj V))) s)).app
            _ K) ((underlyingPullback (Prestack.prod.map (F.map (ClassicalLanglands.point V))
              (𝟙 (F.obj A.obj)))).app _ K₀),
          InfinityCat.IsInvertibleEdge e)
    {l : underlyingQCat (qcohMonoidal hM (F.obj ((Over.map B.obj.hom).obj V))) ⟶
      underlyingQCat (qcohMonoidal hM D)}
    (hl : AreNaturallyEquivalent l.hom
      (underlyingPullback (Prestack.prod.fst (F.obj ((Over.map B.obj.hom).obj V)) D) ≫
        (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom))
    {r : underlyingQCat (qcohMonoidal hM D) ⟶
      underlyingQCat (qcohMonoidal hM (F.obj ((Over.map B.obj.hom).obj V)))}
    (al : InfinityCat.Adjunction l r) :
    InfinityCat.IsEquivalence l.hom := by
  have hq := h.isCoCartesianFibration
  have := hq.1
  have : ∀ X : (Scheme.quasicompactSeparated
      (AlgebraicGeometry.Spec (CommRingCat.of k))).FullSubcategory,
      SSet.Quasicategory (Scheme.familyValue q X : SSet.{u + 1}) := h.quasicategory_derivedQCoh
  have := fun Z : Prestack k => (underlyingQCat (qcohMonoidal hM Z)).property
  obtain ⟨c, Φ, G, y, y', hc, hΦ, heq, hGΦ, hy, htw⟩ :=
    exists_mukai_twist_stacks hM F h hu hup hut hPd hlaw hg
  obtain ⟨T', hT', hsq⟩ := exists_equivalence_fourier_forget Fr hPd P e₀ φ₀ hpoint h
    (hA := A.property) (hB := B.property) (hAB := (A ⊗ B).property) hc hΦ heq
  obtain ⟨Kf, hKf, -⟩ := Scheme.IsDerivedQCohFamily.exists_kernelFunctors h
  obtain ⟨K₀, hK₀, ⟨e₁, he₁⟩, e₂, he₂⟩ := hK c hc
  obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct (qcohMonoidal hM
      (Prestack.prod (F.obj B.obj) (F.obj A.obj)))
  obtain ⟨Tz, hTz⟩ := Operators.exists_tensorProduct (qcohMonoidal hM (F.obj (A ⊗ B).obj))
  obtain ⟨TA, hTA⟩ := Operators.exists_tensorProduct (qcohMonoidal hM (F.obj A.obj))
  obtain ⟨S₀, adjS₀, -⟩ := exists_cocontinuous_pushforward_prodSnd hM hV (F.obj A.obj)
  obtain ⟨R, hR, hker⟩ := exists_kernelFunctor_comparison hM _ hprod
    (Prestack.prod.lift_fst _ _) (Prestack.prod.lift_snd _ _) hTz e₁ he₁ hT₀ adjS₀
  obtain ⟨Θ, hΘ, hΘs⟩ := exists_twist_of_point hM hpt hy (F.map (toUnit A).hom) s hsd hd hTA
  obtain ⟨-, -, vA, hA₁, hA₂⟩ := id (hu A)
  obtain ⟨-, -, vB, hB₁, hB₂⟩ := id (hu B)
  let Y : (Scheme.quasicompactSeparated
      (AlgebraicGeometry.Spec (CommRingCat.of k))).FullSubcategory :=
    ⟨(Over.map B.obj.hom).obj V, hS⟩
  let f : Y ⟶ B := ObjectProperty.homMk (ClassicalLanglands.point V)
  have : IsAffineHom f.hom.left := inferInstanceAs (IsAffineHom (ClassicalLanglands.point V).left)
  have : Flat f.hom.left := inferInstanceAs (Flat (ClassicalLanglands.point V).left)
  have : IsMonHom f.hom := inferInstanceAs (IsMonHom (ClassicalLanglands.point V))
  have : PreservesFiniteLimits (Scheme.Modules.qcPushforward f.hom.left) :=
    inferInstanceAs (PreservesFiniteLimits (Scheme.Modules.qcPushforward
      (ClassicalLanglands.point V).left))
  have : PreservesFiniteColimits (Scheme.Modules.qcPushforward f.hom.left) :=
    inferInstanceAs (PreservesFiniteColimits (Scheme.Modules.qcPushforward
      (ClassicalLanglands.point V).left))
  have adjP₂ : InfinityCat.Adjunction (C := underlyingQCat (qcohMonoidal hM (F.obj B.obj)))
      (D := underlyingQCat (qcohMonoidal hM (F.obj Y.obj)))
      (ObjectProperty.homMk (underlyingPullback (F.map f.hom))) P' := adjP
  refine isEquivalence_of_fourier_square h hM F (X := B) (Y := Y) (Z := A) f (hu B) (hu Y) (hu A)
    (hKf f).1 (hup f _ (hKf f).1) adjP₂ hΓ (D := D) (s := s)
    (D' := DerivedCategory (DModule A.obj)) Λ _ hΛ (Φ := Φ) T' hsq al hΘ hB₂ hA₂ ?_
  -- the square
  have hs₁ := (hl.comp_right (underlyingPullback s)).trans
    (areNaturallyEquivalent_kernel_forgetful hM hW hV s (F.map (ClassicalLanglands.point V)) adjS
      adjS₀ adjP hT hT₀ K
      hK₀ e₂ he₂)
  have hs₂ := hker.symm.comp_left P'.hom
  have hs₃ := hΘs.comp_left l.hom
  have hs₄ := (hs₁.trans hs₂).comp_right
    ((lift (𝟙 _) (SSet.const ((underlyingPullback (F.map (toUnit A).hom)).app _ y)) ≫ TA) ≫
      underlyingPullback (F.map ι[A.obj]))
  have hs₅ := (htw Tz R TA hTz hR hTA).symm.comp_left (P'.hom ≫ vB)
  have hs₆ := hB₂.comp_left P'.hom
  simp only [Category.assoc, Category.comp_id] at hs₃ hs₄ hs₅ hs₆ ⊢
  have hs₇ := hs₆.comp_right
    ((underlyingPullback (F.map (snd A B).hom) ≫ (lift (𝟙 _)
      (SSet.const ((u (A ⊗ B)).app _ c)) ≫ Tz) ≫ R.hom) ≫
      (lift (𝟙 _) (SSet.const ((underlyingPullback (F.map (toUnit A).hom)).app _ y)) ≫ TA) ≫
      underlyingPullback (F.map ι[A.obj]))
  simp only [Category.assoc] at hs₇
  have hs₈ := (((hs₃.trans hs₄).trans hs₇.symm).trans hs₅).comp_right (vA ≫ Φ)
  have hs₉ := (hA₁.symm.comp_left (P'.hom ≫ vB ≫ G)).comp_right Φ
  have hs₀ := hGΦ.comp_left (P'.hom ≫ vB)
  simp only [Category.assoc, Category.comp_id] at hs₈ hs₉ hs₀ ⊢
  exact (hs₈.trans hs₉).trans hs₀

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
