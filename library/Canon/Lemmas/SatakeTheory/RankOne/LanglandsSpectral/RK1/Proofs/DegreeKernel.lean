import Canon.Lemmas.LanglandsSpectral.RK1.Component.ConstantEndomorphisms
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.ConstantFunctionsOfKernel
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.DeRhamUnit
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.KernelRigidity
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.TwistInstance
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.UniversalExtensionGeometry
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.AtlasWeight
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ComponentKernel
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.TimesGmPresentable

/-!
# The kernel of one degree

On the part of degree `d` of the Picard stack the functor of a kernel on the product of the stack
of a scheme `W` and a derived point is an equivalence, if along a universal bundle it is
multiplicative on the Jacobian, its slices at the points of the derived point give equivalences,
and along a test map from the curve it is at no point of `W` pulled back.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13; Laumon,
*Transformation de Fourier généralisée*, §2.

## Main results

* `LanglandsSpectral.RK1.isEquivalence_kernel_degree`: the kernel of one degree.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack InfinityCat InfinityFoundations
open InfinityCat.SymmetricMonoidalInfinityCategory
open ClassicalLanglands LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
  LanglandsStatement.RankOne SatakeTheory.RankOne.LanglandsStatement.RankOne LanglandsSpectral.RankOne
  SatakeTheory.RankOne.LanglandsSpectral.RankOne
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open _root_.LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

variable [IsAlgClosed k]

-- the products of stacks are slow to unify

set_option maxHeartbeats 1000000 in
-- the products of stacks are slow to unify
/-- **The kernel of one degree is an equivalence.** -/
theorem isEquivalence_kernel_degree [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    {p : Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶ X} {d : ℤ}
    {A : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A]
    {n : ℕ} (hdim : topologicalKrullDim A.left = n)
    {r : (picardDegreeFunctor p d).RepresentableBy A} {L : (X ⊗ A).left.LineBundle}
    (hL : IsUniversal r L)
    {W : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [IsSeparated W.hom] [CompactSpace W.left]
    [LocallyOfFiniteType W.hom]
    {J : Prestack k} {θ : (schemeOrdinaryPoints k).obj W ⟶ J.obj}
    (hθ : SSet.IsUniversalMapTo IsDerivedStack θ) (u₀ : Prestack.point k ⟶ J)
    {O : Prestack k} (D : DerivedPoint hq O) (hO : IsPerfectArtinStack O)
    {K₀ : (QCoh (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hK₀ : IsLineBundle _ K₀)
    (hμ : let α : pointsDeRham A ⟶ (degreePiece X d).deRham :=
        ClassicalPrestack.deRhamMap (degreeAtlas L hL.hasFibreDegree)
      let c := pullbackClass (Prestack.prod.map (𝟙 (Prestack.prod J O)) α) (sheafClass K₀)
      pullbackClass (Prestack.prod.map (𝟙 _) (pointsDeRhamMap μ[A])) c =
        pullbackClass (Prestack.prod.map (𝟙 _) (pointsDeRhamMap (fst A A))) c *
          pullbackClass (Prestack.prod.map (𝟙 _) (pointsDeRhamMap (snd A A))) c)
    (hl : ∀ (o : Prestack.point k ⟶ O)
      (K : (QCoh (Prestack.prod J (pointsDeRham A)) : SSet.{u + 1}) _⦋0⦌),
      IsLineBundle _ K →
      sheafClass K = pullbackClass (Prestack.prod.map
        (Prestack.prod.lift (𝟙 J) (toPoint J ≫ o))
        (ClassicalPrestack.deRhamMap (degreeAtlas L hL.hasFibreDegree) :
          pointsDeRham A ⟶ (degreePiece X d).deRham)) (sheafClass K₀) →
      ∀ {S : underlyingQCat (qcohMonoidal hq (Prestack.prod J (pointsDeRham A))) ⟶
          underlyingQCat (qcohMonoidal hq (pointsDeRham A))}
        (_ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (pointsDeRham A))
          (D := qcohMonoidal hq (Prestack.prod J (pointsDeRham A)))
          (isSymMonFunctor_pullback hq (Prestack.prod.snd J (pointsDeRham A)))) S)
        {T : (QCoh (Prestack.prod J (pointsDeRham A)) : SSet.{u + 1}) ⊗
            (QCoh (Prestack.prod J (pointsDeRham A)) : SSet.{u + 1}) ⟶
          (QCoh (Prestack.prod J (pointsDeRham A)) : SSet.{u + 1})}
        (_ : (qcohMonoidal hq (Prestack.prod J (pointsDeRham A))).IsTensorProduct T),
        InfinityCat.IsEquivalence (X := (QCoh J : SSet.{u + 1}))
          (Y := (QCoh (pointsDeRham A) : SSet.{u + 1}))
          (underlyingPullback (Prestack.prod.fst J (pointsDeRham A)) ≫
            (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom))
    (t : pointsDeRham X ⟶ (degreePiece X d).deRham)
    (htwist : ∀ (σ : Prestack.point k ⟶ J) (w : SheafClasses (pointsDeRham X)),
      pullbackClass (Prestack.prod.map (Prestack.prod.lift (toPoint O ≫ σ) (𝟙 O)) t)
          (sheafClass K₀) ≠
        pullbackClass (Prestack.prod.snd O (pointsDeRham X)) w)
    {S : underlyingQCat
        (qcohMonoidal hq (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham)) ⟶
      underlyingQCat (qcohMonoidal hq (degreePiece X d).deRham)}
    (adjS : InfinityCat.Adjunction (underlyingFunctor
      (C := qcohMonoidal hq (degreePiece X d).deRham)
      (D := qcohMonoidal hq (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham))
      (isSymMonFunctor_pullback hq
        (Prestack.prod.snd (Prestack.prod J O) (degreePiece X d).deRham))) S)
    {T : (QCoh (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham) : SSet.{u + 1}) ⊗
        (QCoh (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq
      (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham)).IsTensorProduct T) :
    InfinityCat.IsEquivalence (X := (QCoh (Prestack.prod J O) : SSet.{u + 1}))
      (Y := (QCoh (degreePiece X d).deRham : SSet.{u + 1}))
      (underlyingPullback (Prestack.prod.fst (Prestack.prod J O) (degreePiece X d).deRham) ≫
        (lift (𝟙 _) (SSet.const K₀) ≫ T) ≫ S.hom) := by
  let N : ClassicalPrestack k := degreePiece X d
  let B := pointsDeRham A
  let α : B ⟶ N.deRham := ClassicalPrestack.deRhamMap (degreeAtlas L hL.hasFibreDegree)
  have := IsAbelianVariety.isIntegral A
  have := IsAbelianVariety.smooth A
  have := smoothOfRelativeDimension_of_topologicalKrullDim_eq A.hom hdim
  -- the geometry
  obtain ⟨hJ, hdiag, hJO, m, y, hy, hyU, hft⟩ := exists_finite_charts_schemeStack hθ
  have hP := isPerfectArtinStack_prod_of_perfect hJ hO
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := exists_iso_pointProduct J O
  obtain ⟨hE₀, hE⟩ := exists_isPresentable_qcoh_deRham_degreePiece (X := X) d
  let Γ := degreePieceSplit p (surjective_app_snd_left p) r
  have hΓ : InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback Γ) :=
    isEquivalence_dmodPullback_degreePieceSplit p (surjective_app_snd_left p) r
  have hα : AreNaturallyEquivalent
      (ClassicalPrestack.dmodPullback Γ ≫ underlyingPullback α)
      (ClassicalPrestack.dmodPullback (schemeToTimesGm A)) := hL.areNaturallyEquivalent_split_comp
  -- the kernel on the product over the point
  let u₁ := Prestack.prod.map (inv ψ) (𝟙 N.deRham)
  let K := (underlyingPullback u₁).app (op ⦋0⦌) K₀
  have hK : sheafClass K = pullbackClass u₁ (sheafClass K₀) := (pullbackClass_sheafClass _ _).symm
  have hKl : IsLineBundle _ K := hK₀.pullback u₁
  have hψK : pullbackClass (Prestack.prod.map ψ (𝟙 N.deRham)) (sheafClass K) = sheafClass K₀ := by
    rw [hK, pullbackClass_pullbackClass, Prestack.prod.map_map, IsIso.hom_inv_id,
      Category.comp_id, Prestack.prod.map_id_id, DerivedPoint.pullbackClass_id_apply]
  let c := pullbackClass (Prestack.prod.map (𝟙 (pointProduct J O)) α) (sheafClass K)
  let c' := pullbackClass (Prestack.prod.map (𝟙 (Prestack.prod J O)) α) (sheafClass K₀)
  have hc' : ∀ {V : Prestack k} (g : V ⟶ B),
      pullbackClass (Prestack.prod.map (𝟙 (pointProduct J O)) g) c =
        pullbackClass (Prestack.prod.map (inv ψ) (𝟙 V))
          (pullbackClass (Prestack.prod.map (𝟙 (Prestack.prod J O)) g) c') := fun {V} g => by
    simp only [c, c', hK, u₁, pullbackClass_pullbackClass, Prestack.prod.map_map,
      Category.id_comp, Category.comp_id]
  have hcu : IsUnit c := (isUnit_sheafClass hKl).map _
  -- the slices
  obtain ⟨S₁, adjS₁, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hJ B
  obtain ⟨T₁, hT₁⟩ := Operators.exists_tensorProduct (qcohMonoidal hq (Prestack.prod J B))
  have h₁ : (1 : 𝟙_ (Over (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶ A) = η[A] := by
    rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  have heq : ∀ g : A ⊗ A ⟶ A, lift η[A] η[A] ≫ g = η[A] →
      (BasePoint.baseSection k ≫ pointsDeRhamMap (lift η[A] η[A])) ≫ pointsDeRhamMap g =
        BasePoint.baseSection k ≫ pointsDeRhamMap η[A] := fun g hg => by
    refine (Category.assoc _ _ _).trans (congrArg (BasePoint.baseSection k ≫ ·) ?_)
    exact ((Scheme.schemePoints _ ⋙ functorDeRham k).map_comp _ g).symm.trans
      (congrArg (Scheme.schemePoints _ ⋙ functorDeRham k).map hg)
  have hslice : ∀ o : Prestack.point k ⟶ O,
      ∀ K₁ : (QCoh (Prestack.prod J B) : SSet.{u + 1}) _⦋0⦌, IsLineBundle _ K₁ →
        sheafClass K₁ = pullbackClass
          (Prestack.prod.map (Prestack.prod.lift (𝟙 J) (toPoint J ≫ o)) α) (sheafClass K₀) →
        pullbackClass (Prestack.prod.lift (𝟙 J)
          (toPoint J ≫ BasePoint.baseSection k ≫ pointsDeRhamMap η[A])) (sheafClass K₁) = 1 :=
    fun o K₁ hK₁l hK₁ => pullbackClass_slice_eq_one (isUnit_sheafClass hK₁l)
      (m := pointsDeRhamMap μ[A]) (p := pointsDeRhamMap (fst A A))
      (r := pointsDeRhamMap (snd A A))
      (s := BasePoint.baseSection k ≫ pointsDeRhamMap (lift η[A] η[A])) (hmul := by
      let i := Prestack.prod.lift (𝟙 J) (toPoint J ≫ o)
      have hg : ∀ g : pointsDeRham (A ⊗ A) ⟶ B,
          pullbackClass (Prestack.prod.map i (𝟙 _))
              (pullbackClass (Prestack.prod.map (𝟙 (Prestack.prod J O)) g) c') =
            pullbackClass (Prestack.prod.map (𝟙 J) g) (sheafClass K₁) := fun g => by
        rw [hK₁, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
          pullbackClass_pullbackClass, Prestack.prod.map_map, Prestack.prod.map_map,
          Prestack.prod.map_map]
        simp only [i, Category.id_comp, Category.comp_id]
      rw [← hg, ← hg, ← hg, ← map_mul]
      exact congrArg _ hμ) (hm := heq _ (by rw [← h₁, ← Hom.mul_def, one_mul]))
      (hp := heq _ (lift_fst _ _)) (hr := heq _ (lift_snd _ _))
  obtain ⟨o₀, -⟩ := D.exists_point_detecting
  let K' := (underlyingPullback
    (Prestack.prod.map (Prestack.prod.lift (𝟙 J) (toPoint J ≫ o₀)) α)).app (op ⦋0⦌) K₀
  have hK' : sheafClass K' = pullbackClass
      (Prestack.prod.map (Prestack.prod.lift (𝟙 J) (toPoint J ≫ o₀)) α) (sheafClass K₀) :=
    (pullbackClass_sheafClass _ _).symm
  have hff := full_and_faithful_of_kernel_pointsDeRham hq
    (J := A) ⟨inferInstance, inferInstance, inferInstance⟩ η[A]
    ⟨BasePoint.baseSection k, rfl⟩ adjS₁ hT₁ (hl o₀ K' (hK₀.pullback _) hK' adjS₁ hT₁)
    (hslice o₀ K' (hK₀.pullback _) hK')
  have := hff.1
  have := hff.2
  -- rigidity along the derived point
  obtain ⟨o, ho⟩ := D.exists_point_rigid A n (U := J)
  let i₀ := Prestack.prod.lift (𝟙 J) (toPoint J ≫ o)
  let u₂ := Prestack.prod.map i₀ α
  let K₁ := (underlyingPullback u₂).app (op ⦋0⦌) K₀
  have hK₁ : sheafClass K₁ = pullbackClass u₂ (sheafClass K₀) :=
    (pullbackClass_sheafClass _ _).symm
  have hK₁l : IsLineBundle _ K₁ := hK₀.pullback u₂
  have hl₁ := hl o K₁ hK₁l hK₁ adjS₁ hT₁
  have hrig := ho (IsAbelianVariety.bijective_appTop A) μ[A] u₀ (i₀ ≫ ψ) hcu
    (by rw [Category.assoc, hψ₁, Prestack.prod.lift_fst])
    (by rw [Category.assoc, hψ₂, Prestack.prod.lift_snd])
    (by rw [hc', hc', hc', ← map_mul]; exact congrArg _ hμ)
  have hK₁c : pullbackClass (Prestack.prod.map (i₀ ≫ ψ) (𝟙 B)) c = sheafClass K₁ := by
    rw [hK₁]
    simp only [c, hK, u₁, u₂, pullbackClass_pullbackClass, Prestack.prod.map_map,
      Category.id_comp, Category.comp_id, Category.assoc, IsIso.hom_inv_id]
  rw [hK₁c] at hrig
  -- the test prestack
  have : AlgebraicGeometry.IsIntegral X.left := CurveBridge.isIntegral X.hom
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  obtain ⟨φ, hφ⟩ := exists_isPointwiseEquivalence_deRham_functorDeRham
    (isUnderlyingScheme_functorPrestack (X₀ := X))
  have hpull : ∀ {Y Z : Prestack k} (f : Y ⟶ Z), IsPointwiseEquivalence f →
      InfinityCat.IsEquivalence (underlyingPullback f) :=
    isEquivalence_underlying_pullback_of_fibrewise
  obtain ⟨hneg, hend, h₀⟩ := unit_conditions_colours X hq (RK1.bijective_smul_id_structureModule X)
    (isUnderlyingScheme_functorPrestack (X₀ := X)) φ (hpull φ hφ)
  -- the kernel on the product over the point is an equivalence
  obtain ⟨S₂, adjS₂, hS₂⟩ := exists_cocontinuous_pushforward_prodSnd hq (hJO O hO) N.deRham
  obtain ⟨T₂, hT₂⟩ :=
    Operators.exists_tensorProduct (qcohMonoidal hq (Prestack.prod (pointProduct J O) N.deRham))
  have h₂ := isEquivalence_kernel_component hq A (N := N) (hW := by
      have := hΓ.1
      exact ⟨_, hΓ.isPresentable_iff.2 hE⟩)
    hΓ ⟨_, hE⟩ α hα hJ (hJO O hO) hdiag hy hyU hft D.affine D.splits adjS₂ hS₂ hT₂ hK₁l hrig
    adjS₁ hT₁ hl₁ fun {G R} adjG adj₁ σ s hs j z hz =>
      D.exists_not_isSplitMono_kernel (E := N.deRham) hJ hO (hJO O hO) hE adjS₂ hS₂ hT₂ hKl t hneg
        hend h₀ (twist_ne_pointProduct hψ₁ hψ₂ hψK htwist) adjG adj₁ σ s hs j z hz
  -- back to the product
  have hi : InfinityCat.IsEquivalence (underlyingPullback (inv ψ)) := by
    have : IsIso (underlyingPullback (inv ψ)) := ⟨underlyingPullback ψ,
      by rw [← Prestack.underlyingPullback_comp, IsIso.hom_inv_id, Prestack.underlyingPullback_id],
      by rw [← Prestack.underlyingPullback_comp, IsIso.inv_hom_id, Prestack.underlyingPullback_id]⟩
    have := (underlyingQCat (qcohMonoidal hq (Prestack.prod J O))).property
    exact isEquivalence_of_isIso _
  have hr := areNaturallyEquivalent_kernel_restrict hq (hJO O hO) hP (𝟙 N.deRham) (inv ψ) hi
    adjS adjS₂ hT hT₂ hK₀ K hK
  rw [Prestack.underlyingPullback_id, Category.comp_id] at hr
  have := (underlyingQCat (qcohMonoidal hq N.deRham)).property
  exact (hi.comp h₂).of_areNaturallyEquivalent hr.symm

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
