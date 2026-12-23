import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.CrystalsEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.KernelEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.SchemeStackClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.SchemeStackPoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.ToDeRhamNatural
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.TwistedKernel
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.TransformExists

/-!
# Laumon's transform from the universal extension to D-modules on the abelian variety

Let `B` be dual to the abelian variety `A` and `S` the moduli of line bundles with connection on
`A`, affine over `B`.  Let `D'` have the sheaves of the de Rham prestack of the stack of `A`.  A
line bundle on `S × D'` that restricts on `A × S` to the pullback of the Poincaré bundle has an
equivalence as its functor from the sheaves on `S` to those on `D'`; nothing is asked of the
connection of that restriction.

See more: Laumon, *Transformation de Fourier généralisée*, Theorem 3.2.1; Rothstein, *Sheaves
with connection on abelian varieties*, Theorem 4.5.

## Main results

* `LanglandsSpectral.RankOne.isEquivalence_kernel_deRham`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack MonObj GrpObj ClassicalLanglands
  SatakeTheory.RankOne.ClassicalLanglands InfinityCat.SymmetricMonoidalInfinityCategory
open AlgebraicGeometry.Scheme.Modules (qcProp)
open SatakeTheory.RankOne.SmoothCrystalsLight (IsExtendedInverseImage)

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option synthInstance.maxHeartbeats 100000

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open SatakeTheory.RankOne

attribute [local instance] Scheme.quasicompactSeparatedGrpObj

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]

omit [Quasicategory (DGAlgebra k)] in
/-- Pullback of classes along an equivalence of sheaves is injective. -/
theorem injective_pullbackClass {Y Y' : Prestack k} (f : Y ⟶ Y')
    (hf : InfinityCat.IsEquivalence (underlyingPullback f)) :
    Function.Injective (pullbackClass f) := fun c d h => by
  obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
  obtain ⟨y, rfl⟩ := exists_sheafClass_eq d
  rw [pullbackClass_sheafClass, pullbackClass_sheafClass] at h
  obtain ⟨i⟩ := sheafClass_eq_iff.1 h
  have := isEquivalence_hoFunctor_map hf
  exact sheafClass_eq_iff.2 ⟨(hoFunctor.map (underlyingPullback f)).toFunctor.preimageIso i⟩

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- A product with the point has the first factor's points. -/
theorem isIso_prodFst_point (W : Prestack k) : IsIso (prod.fst W (Prestack.point k)) :=
  ⟨prod.lift (𝟙 W) (toPoint W), prod.hom_ext
    (by rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp])
    (toPoint_ext _ _), prod.lift_fst _ _⟩

omit [Quasicategory (DGAlgebra k)] in
/-- The sheaves on a perfect stack are presentable. -/
theorem exists_isPresentable_qcoh_of_isPerfectArtinStack {W : Prestack k}
    (hW : IsPerfectArtinStack W) :
    ∃ h : Quasicategory (QCoh W : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u} (QCoh W : SSet.{u + 1}) h := by
  have hpt := isCompactlyGenerated_qcoh_point (k := k)
  have := hpt.1
  obtain ⟨hP₀, hP⟩ := exists_isPresentable_qcoh_prod hW (D := Prestack.point k) hpt.isPresentable
  have := isIso_prodFst_point W
  have : IsIso (underlyingPullback (prod.fst W (Prestack.point k))) :=
    ⟨underlyingPullback (CategoryTheory.inv (prod.fst W (Prestack.point k))),
      by rw [← underlyingPullback_comp, IsIso.inv_hom_id, underlyingPullback_id],
      by rw [← underlyingPullback_comp, IsIso.hom_inv_id, underlyingPullback_id]⟩
  have hQ := (isStableCategory_qcoh W).quasicategory
  exact ⟨hQ, (isEquivalence_of_isIso_map
    (underlyingPullback (prod.fst W (Prestack.point k)))).isPresentable_iff.2 hP⟩

/-- The functor of a kernel on a product with presentable sheaves on the second factor, for a
perfect first factor, has a right adjoint. -/
theorem exists_kernel_rightAdjoint (hM : IsCoCartesianFamily (moduleFamilyProj k))
    {W D : Prestack k} (hW : IsPerfectArtinStack W) {_ : Quasicategory (QCoh D : SSet.{u + 1})}
    (hD : InfinityCat.IsPresentable.{u} (QCoh D : SSet.{u + 1}))
    {S : underlyingQCat (qcohMonoidal hM (Prestack.prod W D)) ⟶ underlyingQCat (qcohMonoidal hM D)}
    (hS : SSet.PreservesSmallColimits.{u} S.hom)
    {T : (QCoh (Prestack.prod W D) : SSet.{u + 1}) ⊗ (QCoh (Prestack.prod W D) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod W D) : SSet.{u + 1})} (hT :
      (qcohMonoidal hM (Prestack.prod W D)).IsTensorProduct T)
    (K : (QCoh (Prestack.prod W D) : SSet.{u + 1}) _⦋0⦌) :
    ∃ r, Nonempty (InfinityCat.Adjunction (C := underlyingQCat (qcohMonoidal hM W))
      (D := underlyingQCat (qcohMonoidal hM D)) (ObjectProperty.homMk
        (underlyingPullback (prod.fst W D) ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom)) r) := by
  have := (underlyingQCat (qcohMonoidal hM W)).property
  have := (underlyingQCat (qcohMonoidal hM D)).property
  obtain ⟨_, hWp⟩ := exists_isPresentable_qcoh_of_isPerfectArtinStack hW
  have hTc := preservesColimitsInEachVariable_qcoh hM
    (fun R => isSymmetricMonoidal_modProj R) exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R)
    (fun R K hK => isCompatibleWithColimitsOfShape_modProj R K hK) exists_adjunction_baseChange
    (Prestack.prod W D) hT
  have hl := PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_underlyingPullback_field (prod.fst W D))
    (PresentableObj.preservesSmallColimits_comp (hTc.1 K) hS)
  exact exists_adjunction_of_overObjects _ fun d =>
    exists_isStronglyFinal_overObjects hWp (hasSmallFillers_of_locallySmall hD.2.1) _
      ((preservesSmallColimits_iff _).1 hl) d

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

/-- **Laumon's transform to D-modules is an equivalence.** -/
theorem isEquivalence_kernel_deRham (hM : IsCoCartesianFamily (moduleFamilyProj k))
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
    {ψ : ∀ X : (qcsSchemes k).FullSubcategory, X.obj.left.LineClass →* SheafClasses (F.obj X.obj)}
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
    {s : F.obj A.obj ⟶ deRham (F.obj A.obj)} (hs : IsToDeRham s) {D' : Prestack k}
    (φ : deRham (F.obj A.obj) ⟶ D') (hφ : InfinityCat.IsEquivalence (underlyingPullback φ))
    {_ : Quasicategory (QCoh D' : SSet.{u + 1})}
    (hD : InfinityCat.IsPresentable.{u} (QCoh D' : SSet.{u + 1}))
    {K : (QCoh (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) D') : SSet.{u + 1}) _⦋0⦌}
    (hKl : IsLineBundle (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) D') K)
    (hK : let Y : (qcsSchemes k).FullSubcategory := ⟨_, hS⟩
      let f : Y ⟶ B := ObjectProperty.homMk (ClassicalLanglands.point V)
      pullbackClass (prod.lift (F.map (snd A Y).hom) (F.map (fst A Y).hom ≫ s ≫ φ))
          (sheafClass K) =
        ψ (A ⊗ Y) (Scheme.LineClass.along (A ◁ f).hom
          (Scheme.LineClass.mk Pd.bundle.1 Pd.bundle.2 : (A ⊗ B).obj.left.LineClass)))
    {S : underlyingQCat (qcohMonoidal hM (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) D')) ⟶
      underlyingQCat (qcohMonoidal hM D')}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hM D')
      (D := qcohMonoidal hM (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) D'))
      (isSymMonFunctor_pullback hM (prod.snd (F.obj ((Over.map B.obj.hom).obj V)) D'))) S)
    {T : (QCoh (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) D') : SSet.{u + 1}) ⊗
        (QCoh (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) D') : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) D') : SSet.{u + 1})}
    (hT : (qcohMonoidal hM (Prestack.prod (F.obj ((Over.map B.obj.hom).obj V)) D')).IsTensorProduct
      T) :
    InfinityCat.IsEquivalence (X := (QCoh (F.obj ((Over.map B.obj.hom).obj V)) : SSet.{u + 1}))
      (Y := (QCoh D' : SSet.{u + 1}))
      (underlyingPullback (prod.fst (F.obj ((Over.map B.obj.hom).obj V)) D') ≫
        (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) := by
  let : HasDerivedCategory.{u + 1} (qcProp A.obj.left).FullSubcategory :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (qcProp B.obj.left).FullSubcategory :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (qcProp ((Over.map B.obj.hom).obj V).left).FullSubcategory :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (DModule A.obj) := HasDerivedCategory.standard _
  have := hM.1.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hM Z)).property
  have := Scheme.Modules.preservesFiniteLimits_qcPushforward_of_isAffineHom
    (ClassicalLanglands.point V).left
  have := Scheme.Modules.preservesFiniteColimits_qcPushforward_of_isAffineHom
    (ClassicalLanglands.point V).left
  let Y : (qcsSchemes k).FullSubcategory := ⟨_, hS⟩
  let f : Y ⟶ B := ObjectProperty.homMk (ClassicalLanglands.point V)
  let W := F.obj ((Over.map B.obj.hom).obj V)
  let D := deRham (F.obj A.obj)
  -- crystals
  let X₀ : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨A.obj, inferInstance, A.property.2, A.property.1⟩
  obtain ⟨Λ, hΛ⟩ := exists_crystals_equivalence h F ηF hηF D₀ hu hsingle X₀ (s := s) hs
  -- inversion
  let d : D ⟶ D := deRhamMap (F.map ι[A.obj])
  have hdd : d ≫ d = 𝟙 D := by
    change deRhamMap (F.map ι[A.obj] ≫ F.map ι[A.obj]) = 𝟙 D
    rw [← F.map_comp, show ι[A.obj] ≫ ι[A.obj] = 𝟙 A.obj by simp, F.map_id]
    rfl
  have : IsIso (underlyingPullback d) := ⟨underlyingPullback d,
    by rw [← underlyingPullback_comp, hdd, underlyingPullback_id],
    by rw [← underlyingPullback_comp, hdd, underlyingPullback_id]⟩
  have hd : InfinityCat.IsEquivalence (underlyingPullback d) := isEquivalence_of_isIso _
  -- comparisons of products
  have hsq : ∀ Z : (qcsSchemes k).FullSubcategory,
      IsPullback (snd A Z).hom (fst A Z).hom (toUnit Z.obj) (toUnit A.obj) := fun Z =>
    IsPullback.of_isLimit' ⟨toUnit_unique _ _⟩ (Limits.PullbackCone.IsLimit.mk _
      (fun c => CartesianMonoidalCategory.lift c.snd c.fst)
      (fun c => lift_snd _ _) (fun c => lift_fst _ _)
      fun c m h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _
        (h₂.trans (lift_fst _ _).symm) (h₁.trans (lift_snd _ _).symm))
  have hprod := fun Z =>
    isEquivalence_underlyingPullback_schemeStackProduct F ηF hηF _ _ (hsq Z)
  have hpt : InfinityCat.IsEquivalence (underlyingPullback (toPoint (F.obj (𝟙_ _)))) :=
    isEquivalence_underlyingPullback_toPoint_schemeStack (hηF (𝟙_ _))
  -- the kernel over the de Rham prestack of the stack
  let K₁ := (underlyingPullback (prod.map (𝟙 W) φ)).app (op ⦋0⦌) K
  obtain ⟨S₁, adjS₁, hS₁⟩ := exists_cocontinuous_pushforward_prodSnd hM hW D
  obtain ⟨T₁, hT₁⟩ := Operators.exists_tensorProduct (qcohMonoidal hM (Prestack.prod W D))
  have := hφ.1
  have := hφ.2.1
  obtain ⟨r, ⟨al⟩⟩ := exists_kernel_rightAdjoint hM hW (D := D)
    (hφ.isPresentable_iff.1 hD) hS₁ hT₁ K₁
  have hK₁ : sheafClass K₁ = pullbackClass (prod.map (𝟙 W) φ) (sheafClass K) :=
    (pullbackClass_sheafClass _ _).symm
  have hl : InfinityCat.IsEquivalence (X := (QCoh W : SSet.{u + 1}))
      (Y := (QCoh D : SSet.{u + 1}))
      (underlyingPullback (prod.fst W D) ≫ (lift (𝟙 _) (SSet.const K₁) ≫ T₁) ≫ S₁.hom) := by
    obtain ⟨_, hVp⟩ := exists_isPresentable_qcoh_of_isPerfectArtinStack hV
    obtain ⟨P', ⟨adjP⟩⟩ := exists_adjunction_of_overObjects
      (underlyingFunctor (C := qcohMonoidal hM (F.obj B.obj))
        (D := qcohMonoidal hM (F.obj ((Over.map B.obj.hom).obj V)))
        (isSymMonFunctor_pullback hM (F.map (ClassicalLanglands.point V)))) fun c => by
      obtain ⟨_, hWp⟩ := exists_isPresentable_qcoh_of_isPerfectArtinStack hW
      exact exists_isStronglyFinal_overObjects hVp (hasSmallFillers_of_locallySmall hWp.2.1) _
        ((preservesSmallColimits_iff _).1
          (preservesSmallColimits_underlyingPullback_field (F.map (ClassicalLanglands.point V)))) c
    refine isEquivalence_kernel_fourier hM F h hu hup hut (hprod B) hpt hPd hlaw Fr hg P e₀ φ₀
      hpoint hS hΓ (areNaturallyEquivalent_underlyingPullback_toDeRham hs (F.map ι[A.obj])) hd
      Λ hΛ hW hV adjP adjS₁ hT₁ K₁ (fun c hc => ?_) (areNaturallyEquivalent_refl _) al
    -- the kernel on the schemes
    obtain ⟨K₀, j, hj⟩ := (hprod B).exists_edge_to_app ((u (A ⊗ B)).app (op ⦋0⦌) c)
    obtain ⟨j', hj'⟩ := exists_isInvertibleEdge_symm hj
    have hK₀ : pullbackClass (prod.lift (F.map (snd A B).hom) (F.map (fst A B).hom))
        (sheafClass K₀) = ψ (A ⊗ B) (Scheme.LineClass.mk Pd.bundle.1 Pd.bundle.2) := by
      rw [pullbackClass_sheafClass, ← hψu (A ⊗ B) _ Pd.bundle.2 c hc]
      exact sheafClass_eq_iff.2 ⟨@asIso _ _ _ _ _
          (isIso_homMk_of_invStruct hj'.nonempty_invStruct.some)⟩
    refine ⟨K₀, ?_, ⟨j', hj'⟩, ?_⟩
    · have hu₀ : IsUnit (ψ (A ⊗ B) (Scheme.LineClass.mk Pd.bundle.1 Pd.bundle.2)) :=
        (Group.isUnit _).map _
      obtain ⟨b, hb⟩ := hu₀.exists_right_inv
      obtain ⟨y, rfl⟩ := exists_sheafClass_eq b
      obtain ⟨z, i, hi⟩ := (hprod B).exists_edge_to_app y
      obtain ⟨i', hi'⟩ := exists_isInvertibleEdge_symm hi
      refine isDualisable_of_isUnit_sheafClass (IsUnit.of_mul_eq_one (b := sheafClass z)
        (injective_pullbackClass _ (hprod B) ?_))
      rw [map_mul, map_one, hK₀, pullbackClass_sheafClass,
        sheafClass_eq_iff.2 ⟨@asIso _ _ _ _ _
          (isIso_homMk_of_invStruct hi'.nonempty_invStruct.some)⟩]
      exact hb
    · refine RK1.exists_edge_of_sheafClass_eq hM (injective_pullbackClass
        (prod.lift (F.map (snd A Y).hom) (F.map (fst A Y).hom)) (hprod Y) ?_)
      rw [← pullbackClass_sheafClass, ← pullbackClass_sheafClass, ← pullbackClass_sheafClass,
        pullbackClass_pullbackClass, pullbackClass_pullbackClass, pullbackClass_pullbackClass]
      have e₁ : (prod.lift (F.map (snd A Y).hom) (F.map (fst A Y).hom) ≫
          prod.map (𝟙 W) s) ≫ prod.map (𝟙 W) φ =
          prod.lift (F.map (snd A Y).hom) (F.map (fst A Y).hom ≫ s ≫ φ) := by
        refine prod.hom_ext ?_ ?_
        · simp only [Category.assoc, prod.map_fst, prod.lift_fst, Category.comp_id]
          exact (congrArg _ (Category.comp_id _)).trans (prod.lift_fst _ _)
        · rw [Category.assoc, prod.map_snd, ← Category.assoc, Category.assoc _ _ (prod.snd W _),
            prod.map_snd, ← Category.assoc, prod.lift_snd, prod.lift_snd, Category.assoc]
      have e₂ : prod.lift (F.map (snd A Y).hom) (F.map (fst A Y).hom) ≫
          prod.map (F.map (ClassicalLanglands.point V)) (𝟙 (F.obj A.obj)) =
          F.map (A ◁ f).hom ≫ prod.lift (F.map (snd A B).hom) (F.map (fst A B).hom) := by
        refine prod.hom_ext ?_ ?_
        · rw [Category.assoc, prod.map_fst, Category.assoc, prod.lift_fst, ← Category.assoc,
            prod.lift_fst, ← F.map_comp, ← F.map_comp]
          exact congrArg F.map (congrArg (fun g => g.hom) (whiskerLeft_snd A f).symm)
        · rw [Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd, Category.assoc,
            prod.lift_snd, ← F.map_comp]
          exact congrArg F.map (congrArg (fun g => g.hom) (whiskerLeft_fst A f).symm)
      rw [e₁, e₂, ← pullbackClass_pullbackClass, hK₀, ← hψn]
      exact hK
  -- back to `D'`
  have hr := RK1.areNaturallyEquivalent_kernel_restrict hM hW hW φ (𝟙 W)
    (by rw [underlyingPullback_id]; exact isEquivalence_of_isIso _) adjS adjS₁ hT hT₁ hKl K₁ hK₁
  rw [underlyingPullback_id, Category.id_comp] at hr
  exact IsEquivalence.of_comp_right hφ (hl.of_areNaturallyEquivalent hr.symm)

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
