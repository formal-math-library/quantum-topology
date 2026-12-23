import Canon.Lemmas.LanglandsSpectral.RK1.Component.Proofs.ConstantFunctionsOfKernel
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.DerivedPointModel
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.ModelsAssembly
import Canon.Lemmas.LanglandsStatement.RankOne.TensorMaps

/-!
# Functions on the local systems of rank one

The local systems of rank one on a curve are the product of the universal extension of the dual
Jacobian, the self-intersection of a point of the affine line and the classifying stack of `𝔾ₘ`.
The functions on the universal extension are constant, by Laumon's transform: its kernel is trivial
on the slice at the origin of the Jacobian.

See more: Laumon, *Transformation de Fourier généralisée*, §2.

## Main results

* `SatakeTheory.Tori.exists_constantFunctions_model`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry DerivedGeometry.Prestack
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsSpectral.RK1
open LanglandsStatement.RankOne LanglandsSpectral.RankOne
open ClassicalLanglands.Picard
open AlgebraicSet (functionFieldAlgebra)
open CurveField (genus)
open scoped MonObj

noncomputable section

namespace SatakeTheory.Tori

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **The local systems of rank one** are the product of a perfect stack with constant functions, a
derived point and the classifying stack of the multiplicative group. -/
theorem exists_constantFunctions_model {Z : Prestack k}
    {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) :
    ∃ (J O : Prestack k) (Ψ : Prestack.prod (Prestack.prod J O) Z ⟶ localSystems X Z),
      InfinityCat.IsEquivalence (Hom.points Ψ) ∧ Nonempty (DerivedPoint hq O) ∧
        IsPerfectArtinStack J ∧ (hoPullback (toPoint J)).Full ∧
          (hoPullback (toPoint J)).Faithful := by
  obtain ⟨p⟩ := nonempty_rationalPoint X
  obtain ⟨e, hv, h⟩ := exists_localSystems_model hζ p
  obtain ⟨C, A, r, iA, iAc, iAs, D, iD, iDa, Pd, Fr, V, iV, P₁, ε, φ₀, E, e₀, Φ, S, P₀, m₀, c, σ,
    ⟨hPd, hlaw, hdim, hpoint, hπ, hflat, haff, hline, hcurve, φ, U₁, hφhom, hU₁, hφ⟩, he₀, hc,
      hcomm, hsm, hconn, hσ, hterm⟩ := exists_universalExtension_curve X p
  let _ := jacobianGrpObj C p r
  obtain ⟨hsep, hcs⟩ := isSeparated_and_compactSpace_of_isAffineHom_point V
  obtain ⟨F, θ, hθ, -, hcl⟩ := exists_schemeStacks_points k
  obtain ⟨ψ, ρ, hρ, f₁, a, hψ, -, hρc, hf₁, ha, haw, hd⟩ :=
    exists_moduliModel hσ hterm hζ e hv (hθ _)
  obtain ⟨V', hV, x, o, hx, hxB, hO, hlO, hOd⟩ := exists_deformationModel k
  have := CurveBridge.isIntegral X.hom
  obtain ⟨b, hbk, hne, -⟩ := exists_derivedPointModels Z ζ hζ p e hv hV hx hxB o
  obtain ⟨c₀, hc₀⟩ := exists_generator_pointSelfIntersection hV hx hxB o
  obtain ⟨s₀, L₁, l₀, hL₁, hl₀⟩ := exists_rankOne_shift X Z ζ hζ
  have : Smooth ((Over.map D.hom).obj V).hom :=
    let := functionFieldAlgebra X.hom
    @SmoothOfRelativeDimension.smooth _ _ _ _ hsm
  obtain ⟨Ψ, hΨ, -⟩ := h (isPostnikovLocal_of_isQuasiCompactScheme (isEquivalence_toAnimated k)
      (Prestack.isQuasiCompactScheme_of_schemeOnClassicalPoints (hθ _) (hcl _))) hlO a b haw hd hOd
    (fun T _ _ N _ _ _ _ _ _ n => injectiveOnShift_schemeStack_of_group (hθ _) n T N)
    fun T _ _ N _ _ _ _ _ _ n => positiveComponents_of_linearComponents hζ p e hv
      (F.obj _).property (Prestack.pointSelfIntersection hV o).property a b haw hd hOd hc₀ hbk
      (hne c₀ hc₀) s₀ hL₁ hl₀ T N n
  refine ⟨_, _, Ψ, hΨ.isEquivalence,
    RankOne.nonempty_derivedPoint_pointSelfIntersection hq hV o hx hxB,
    Prestack.isPerfectArtinStack_of_schemeOnClassicalPoints (hθ _) (hcl _), ?_⟩
  -- the kernel of Laumon's transform
  obtain ⟨L, hL⟩ := exists_isGeneratingLineBundle hζ
  obtain ⟨f, hf⟩ := exists_hasPointValues X
  obtain ⟨m, hm⟩ := (exists_isTensorMap X).imp fun _ h => h.hasTensorValues
  obtain ⟨T, hTl, hTm, hTf⟩ := exists_multiplicativeBundle_abelJacobi C r he₀ hc hζ (hθ _) hψ hρc
    hf₁ (a := ObjectProperty.homMk (a ≫ pathFibreProduct.fst _ e)) ha hL.1 hf hm
  obtain ⟨L₀, hL₀⟩ := exists_isUniversal r
  let α : pointsDeRham A ⟶ (picardPrestack X).deRham :=
    (ClassicalPrestack.deRhamMap (degreeAtlas L₀ hL₀.hasFibreDegree) : pointsDeRham A ⟶ _) ≫
      ClassicalPrestack.deRhamMap (degreePieceι X 0)
  let K := (underlyingPullback (Prestack.prod.map (𝟙 _) α)).app (op ⦋0⦌) T
  have hKc : sheafClass K = pullbackClass (Prestack.prod.map (𝟙 _) α) (sheafClass T) :=
    (pullbackClass_sheafClass _ _).symm
  have hKl : IsLineBundle _ K := hTl.pullback _
  have hmul : pullbackClass (Prestack.prod.map (𝟙 _) (pointsDeRhamMap μ[A])) (sheafClass K) =
      pullbackClass (Prestack.prod.map (𝟙 _) (pointsDeRhamMap (fst A A))) (sheafClass K) *
        pullbackClass (Prestack.prod.map (𝟙 _) (pointsDeRhamMap (snd A A))) (sheafClass K) := by
    rw [hKc]
    exact pullbackClass_degreeAtlas_mul C r hm hL₀ hTm
  obtain ⟨hJ, -, -, -⟩ := exists_finite_charts_schemeStack (hθ ((Over.map D.hom).obj V))
  obtain ⟨S₁, adjS, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hJ (pointsDeRham A)
  obtain ⟨T₁, hT₁⟩ :=
    Operators.exists_tensorProduct (qcohMonoidal hq (Prestack.prod (F.obj _) (pointsDeRham A)))
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  obtain ⟨ψc, h₁, h₂, h₃, hker⟩ :=
    exists_lineClasses_isEquivalence_kernel hq F θ hθ hPd hlaw hdim P₁ ε φ₀ hpoint
  have : Algebra.Smooth k (LaurentPolynomial k) := smooth_laurentPolynomial
  have := AlgebraicGeometry.isReduced_of_smooth ((Over.map D.hom).obj V).hom
  have hcurve : ∀ {U₀ : Over (Spec (CommRingCat.of k))} (j : U₀ ⟶ X) [IsOpenImmersion j.left],
      Set.range j.left.base = {p.left.base (IsLocalRing.closedPoint k)}ᶜ →
      pullbackClass (prodDeRhamMap _ (j ≫ Autoduality.curveMap r)) (sheafClass K) =
        pullbackClass (Prestack.prod.map
          (ObjectProperty.homMk (a ≫ pathFibreProduct.fst _ e) : F.obj _ ⟶ localSystems X Z)
          (ClassicalPrestack.deRhamMap (schemePrestackMap j) : schemeDeRham U₀ ⟶ schemeDeRham X))
          (sheafClass (universalBundle L)) := by
    intro U₀ j _ hj
    have h1 := pullbackClass_universalBundle_rigidified hL.1 p e a
    rw [pointSection_eq_baseSection_comp] at h1
    obtain ⟨hq₀, hj₀⟩ := pullbackClass_of_restriction hTf
    refine ((congrArg _ hKc).trans (pullbackClass_pullbackClass _ _ _)).trans ?_
    refine ((congrArg (fun g => pullbackClass g (sheafClass T)) (?_ : _ =
      Prestack.prod.map (𝟙 _) (pointsDeRhamMap (j ≫ Autoduality.curveMap r) ≫ α))).trans
      (pullbackClass_punctured_eq p r hf hm hL₀ j hj _ T hTm ?_)).trans (hj₀ _)
    · exact (Prestack.prod.map_map _ _ _ _).trans (by rw [Category.id_comp]; rfl)
    · rw [← Category.assoc (Prestack.toPoint _)]
      exact (hq₀ _).trans h1
  have hl := hker ⟨inferInstance, inferInstance⟩ ⟨inferInstance, inferInstance⟩ hKl
    (pullbackClass_reductionPair_eq_poincare C r hPd φ hU₁ hφ (point V) hline he₀ hc hζ hθ
      (a := ObjectProperty.homMk (a ≫ pathFibreProduct.fst _ e)) hρc hψ hf₁ ha L hL K hKl hmul
      hcurve ψc h₁ h₂ h₃ ⟨inferInstance, inferInstance⟩ ⟨inferInstance, inferInstance⟩) adjS hT₁
  -- it is trivial on the slice at the origin
  have h₁ : (1 : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A) = η[A] := by
    rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  have heq : ∀ g : A ⊗ A ⟶ A, lift η[A] η[A] ≫ g = η[A] →
      (BasePoint.baseSection k ≫ pointsDeRhamMap (lift η[A] η[A])) ≫ pointsDeRhamMap g =
        BasePoint.baseSection k ≫ pointsDeRhamMap η[A] := fun g hg => by
    refine (Category.assoc _ _ _).trans (congrArg (BasePoint.baseSection k ≫ ·) ?_)
    exact ((Scheme.schemePoints _ ⋙ functorDeRham k).map_comp _ g).symm.trans
      (congrArg (Scheme.schemePoints _ ⋙ functorDeRham k).map hg)
  exact full_and_faithful_of_kernel_pointsDeRham hq (J := A)
    ⟨inferInstance, inferInstance, inferInstance⟩ η[A] ⟨BasePoint.baseSection k, rfl⟩ adjS hT₁ hl
    (pullbackClass_slice_eq_one (isUnit_sheafClass hKl) hmul
      (heq _ (by rw [← h₁, ← Hom.mul_def, one_mul])) (heq _ (lift_fst _ _)) (heq _ (lift_snd _ _)))

end SatakeTheory.Tori

end
