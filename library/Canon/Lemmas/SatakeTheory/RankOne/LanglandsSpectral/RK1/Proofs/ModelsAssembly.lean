import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.AtlasMultiplicative
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.PoincareRestriction
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.PuncturedCurveClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.UniversalExtensionTransform
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.DeformationModel
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.DegreeWeightPart
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.GeneratedDeformations
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.GroupStackDeformations
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.JacobianModel
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.RankOneShiftExists
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.RigidifiedPointClass
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.TopAssembly

/-!
# The models of the local systems of rank one

The stack of the universal extension and the self-intersection of a point of the affine line are
models of the local systems of rank one rigidified at a point, so the Fourier transform is an
equivalence once a map out of the second carries a multiplicative bundle with a non-trivial class:
the deformations in degree one are linear with one generator, the atlases of the degrees are
translates compatible with the addition, and a multiplicative bundle restricting on the curve to
the universal one restricts on the first to the class of the Poincaré bundle or of its inverse,
where Laumon's transform applies.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13; Laumon,
*Transformation de Fourier généralisée*, §2 and §6.

## Main results

* `LanglandsSpectral.RK1.fourierTransform_rankOne_of_parts`: the statement from its parts.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry Simplicial
  Opposite DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
  SatakeTheory.RankOne.InfinityCat
open DGQuotient SquareZeroIdeals MonoidalCategory CartesianMonoidalCategory LanglandsStatement
open CommDGAlgCat
open SatakeTheory.RankOne.DerivedGeometry.Prestack (sheafClass pullbackClass)
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open ClassicalLanglands.Picard LanglandsStatement.RankOne
  SatakeTheory.RankOne.LanglandsStatement.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory
open SSet (overFibreMap leftFibrations)
open CurveField
open AlgebraicSet (functionFieldAlgebra)
open scoped MonObj
open LanglandsSpectral.RankOne SatakeTheory.RankOne.LanglandsSpectral.RankOne DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]

attribute [local instance] DivisionRing.toRatAlgebra

omit [IsAlgClosed k] in
/-- A class restricting along `φ` to one pulled back along `a` restricts likewise along maps into
the source of `φ`. -/
theorem pullbackClass_of_restriction {J S X Y : Prestack k} {φ : X ⟶ Y} {a : J ⟶ S}
    {t : SheafClasses (Prestack.prod J Y)} {u : SheafClasses (Prestack.prod S X)}
    (h : pullbackClass (Prestack.prod.map (𝟙 J) φ) t =
      pullbackClass (Prestack.prod.map a (𝟙 X)) u) :
    (∀ q : J ⟶ X, pullbackClass (Prestack.prod.lift (𝟙 J) (q ≫ φ)) t =
      pullbackClass (Prestack.prod.lift a q) u) ∧
    ∀ {U : Prestack k} (j : U ⟶ X), pullbackClass (Prestack.prod.map (𝟙 J) (j ≫ φ)) t =
      pullbackClass (Prestack.prod.map a j) u := by
  constructor
  · intro q
    have := congrArg (pullbackClass (Prestack.prod.lift (𝟙 J) q)) h
    rwa [pullbackClass_pullbackClass, pullbackClass_pullbackClass,
      show Prestack.prod.lift (𝟙 J) q ≫ Prestack.prod.map (𝟙 J) φ =
        Prestack.prod.lift (𝟙 J) (q ≫ φ) from Prestack.prod.hom_ext
          (by rw [Category.assoc, Prestack.prod.map_fst, Category.comp_id, Prestack.prod.lift_fst,
            Prestack.prod.lift_fst])
          (by rw [Category.assoc, Prestack.prod.map_snd, ← Category.assoc, Prestack.prod.lift_snd,
            Prestack.prod.lift_snd]),
      show Prestack.prod.lift (𝟙 J) q ≫ Prestack.prod.map a (𝟙 X) = Prestack.prod.lift a q from
        Prestack.prod.hom_ext
          (by rw [Category.assoc, Prestack.prod.map_fst, ← Category.assoc, Prestack.prod.lift_fst,
            Category.id_comp, Prestack.prod.lift_fst])
          (by rw [Category.assoc, Prestack.prod.map_snd, Category.comp_id, Prestack.prod.lift_snd,
            Prestack.prod.lift_snd])] at this
  · intro U j
    have := congrArg (pullbackClass (Prestack.prod.map (𝟙 J) j)) h
    rwa [pullbackClass_pullbackClass, pullbackClass_pullbackClass,
      show Prestack.prod.map (𝟙 J) j ≫ Prestack.prod.map (𝟙 J) φ =
        Prestack.prod.map (𝟙 J) (j ≫ φ) from Prestack.prod.hom_ext
          (by rw [Category.assoc, Prestack.prod.map_fst, Category.comp_id, Prestack.prod.map_fst,
            Prestack.prod.map_fst])
          (by rw [Category.assoc, Prestack.prod.map_snd, ← Category.assoc, Prestack.prod.map_snd,
            Prestack.prod.map_snd, Category.assoc]),
      show Prestack.prod.map (𝟙 J) j ≫ Prestack.prod.map a (𝟙 X) = Prestack.prod.map a j from
        Prestack.prod.hom_ext
          (by rw [Category.assoc, Prestack.prod.map_fst, ← Category.assoc, Prestack.prod.map_fst,
            Category.comp_id, Prestack.prod.map_fst])
          (by rw [Category.assoc, Prestack.prod.map_snd, Category.comp_id, Prestack.prod.map_snd,
            Prestack.prod.map_snd])]
      at this

-- the models are slow to unify

set_option maxHeartbeats 1000000 in
-- the models are slow to unify
/-- **The Fourier transform in rank one from the parts of its models.** -/
theorem fourierTransform_rankOne_of_parts
    (hOb : ∀ (Z : Prestack k) (ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ →
      ∀ (p : Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶ X)
        (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj),
      e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (nerveEquiv.symm (CommAlgCat.of k k))) =
        ζ.left.app (op ⦋0⦌) (trivialTorsor k (AddMonoidAlgebra k ℤ)) →
      ∀ {V : Over (animatedAlgebras k : SSet.{u + 1})} (hV : leftFibrations V.hom)
        {x : V.left _⦋0⦌} (_ : IsStronglyInitial x)
        (_ : V.hom.app _ x = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (nerveEquiv.symm (CommAlgCat.of k (Polynomial k))))
        (o : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ V),
      ∃ b : (Prestack.pointSelfIntersection hV o).obj ⟶
          pathFibreProduct (mappingFibration.evalSection (LanglandsStatement.pointSection p) Z.obj)
            e,
        (∀ s, SSet.mapπ₀ (overFibreMap b (resolvedPoint (CommDGAlgCat.ofAlgebra k k))) s =
          SSet.π₀.mk (LanglandsSpectral.sectionValue (rigidifiedUnit p e) _)) ∧
        (∀ c : (algebraFibre (Prestack.pointSelfIntersection hV o).obj
            (squareZeroShift k k k 1)) _⦋0⦌,
          IsStronglyInitial ((pullback.fst _ _ :
            _ ⟶ (Prestack.pointSelfIntersection hV o).obj.left).app _ c) →
          SSet.mapπ₀ (overFibreMap b (resolvedPoint (squareZeroShift k k k 1))) (SSet.π₀.mk c) ≠
            SSet.π₀.mk (LanglandsSpectral.sectionValue (rigidifiedUnit p e) _)) ∧
        ∀ L, Prestack.IsGeneratingLineBundle Z L →
        pullbackClass (Prestack.prod.map
            (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) :
              Prestack.pointSelfIntersection hV o ⟶ localSystems X Z)
            (𝟙 (LanglandsStatement.schemeDeRham X))) (sheafClass (universalBundle L)) ≠ 1 ∧
        ∀ f, HasPointValues (X := X) f → ∀ m, HasTensorValues (X := X) m →
          ∃ T, Prestack.IsLineBundle _ T ∧ IsMultiplicativeBundle m T ∧
            pullbackClass
                (Y := Prestack.prod (Prestack.pointSelfIntersection hV o)
                  (LanglandsStatement.schemeDeRham X))
                (Prestack.prod.map (𝟙 (Prestack.pointSelfIntersection hV o))
                  (ClassicalPrestack.deRhamMap f : LanglandsStatement.schemeDeRham X ⟶ _))
                  (sheafClass T) =
              pullbackClass (Prestack.prod.map
                  (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) :
                    Prestack.pointSelfIntersection hV o ⟶ localSystems X Z)
                  (𝟙 (LanglandsStatement.schemeDeRham X))) (sheafClass (universalBundle L))) :
    (∃ (Z : Prestack k) (ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ ∧
        ∃ L, Prestack.IsGeneratingLineBundle Z L) ∧
    (∃ a, HasPointValues (X := X) a) ∧ (∃ m, HasTensorValues (X := X) m) ∧
    ∀ (Z : Prestack k) (ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ →
    ∀ L, Prestack.IsGeneratingLineBundle Z L →
    ∀ a, HasPointValues (X := X) a → ∀ m, HasTensorValues (X := X) m →
      (∃ F, HasPoincareKernel L a m F) ∧
      ∀ F, HasPoincareKernel L a m F →
        ∃ hF : IsLinearFunctor (associativeMonoidal (Prestack.pointMonoidal k))
            (Prestack.tensoredQCohAlgebra (localSystems X Z))
            (Prestack.tensoredQCohAlgebra (picardPrestack X).deRham) F,
          InfinityCat.IsEquivalence hF.underlying ∧
          ∀ σ : Prestack.point k ⟶ localSystems X Z,
            (∃ s, Prestack.IsSkyscraper σ s) ∧
            ∀ s, Prestack.IsSkyscraper σ s →
              (∃ d, Prestack.IsImageOf F s d) ∧
              ∀ d, Prestack.IsImageOf F s d → Prestack.IsLineBundle _ d ∧
                Nonempty (SSet.hoObj ((Prestack.underlyingPullback
                  (ClassicalPrestack.deRhamMap a :
                    LanglandsStatement.schemeDeRham X ⟶ _)).app _ d) ≅
                    SSet.hoObj (bundleOfPoint L σ)) := by
  refine fourierTransform_rankOne_of_models X fun Z ζ hζ p e hv => ?_
  have hT := isEquivalence_toAnimated k
  obtain ⟨C, A, r, iA, iAc, iAs, D, iD, iDa, Pd, Fr, V, iV, P₁, ε, φ₀, E, e₀, Φ, S, P₀, m₀, c,
    σ, ⟨hPd, hlaw, hdim, hpoint, hπ, hflat, haff, hline, hcurve, φ, U₁, hφhom, hU₁,
      hφ⟩, he₀, hc, hcomm, hsm, hconn, hσ, hterm⟩ :=
    exists_universalExtension_curve X p
  let _ := jacobianGrpObj C p r
  obtain ⟨hsep, hcs⟩ := isSeparated_and_compactSpace_of_isAffineHom_point V
  let W := (Over.map D.hom).obj V
  obtain ⟨F, θ, hθ, -, hcl⟩ := exists_schemeStacks_points k
  let J := F.obj W
  obtain ⟨ψ, ρ, hρ, f₁, a, hψ, -, hρc, hf₁, ha, haw, hd⟩ :=
    exists_moduliModel hσ hterm hζ e hv (hθ W)
  obtain ⟨V', hV, x, o, hx, hxB, hO, hlO, hOd⟩ := exists_deformationModel k
  let O : Prestack k := Prestack.pointSelfIntersection hV o
  obtain ⟨b, hbk, hne, hbT⟩ := hOb Z ζ hζ p e hv hV hx hxB o
  obtain ⟨c₀, hc₀⟩ := exists_generator_pointSelfIntersection hV hx hxB o
  obtain ⟨s₀, L₁, l₀, hL₁, hl₀⟩ := exists_rankOne_shift X Z ζ hζ
  have : Smooth W.hom := by
    let := CurveBridge.isIntegral X.hom
    let := functionFieldAlgebra X.hom
    have : SmoothOfRelativeDimension (2 * genus k X.left.functionField) W.hom := hsm
    exact SmoothOfRelativeDimension.smooth (n := 2 * genus k X.left.functionField) _
  refine ⟨J, O, a, b, Prestack.isPerfectArtinStack_of_schemeOnClassicalPoints (hθ W) (hcl W), hO,
    isPostnikovLocal_of_isQuasiCompactScheme hT
      (Prestack.isQuasiCompactScheme_of_schemeOnClassicalPoints (hθ W) (hcl W)), hlO, haw, hd, hOd,
    fun T _ _ N _ _ _ _ _ _ n => injectiveOnShift_schemeStack_of_group (hθ W) n T N,
    fun T _ _ N _ _ _ _ _ _ n => positiveComponents_of_linearComponents hζ p e hv
      J.property O.property a b haw hd hOd hc₀ hbk (hne c₀ hc₀) s₀ hL₁ hl₀ T N n,
    fun L hL f hf m hm => ⟨?_, (hbT L hL).2 f hf m hm, ?_⟩⟩
  · exact exists_multiplicativeBundle_abelJacobi C r he₀ hc hζ (hθ W) hψ hρc hf₁
      (a := ObjectProperty.homMk (a ≫ pathFibreProduct.fst _ e)) ha hL.1 hf hm
  · intro g hg Ψ hU P hP d
    have := quasicategory_dgAlgebra k
    have hq := isCoCartesianFamily_moduleFamilyProj k
    obtain ⟨hJ, -, -, hJc⟩ := exists_finite_charts_schemeStack (hθ W)
    refine ⟨exists_weight_shape_degreePiece hq hζ hv C r
      ⟨inferInstance, inferInstance, inferInstance⟩ hθ hJ hO hJc
      (exists_finite_charts_pointSelfIntersection hV hx hxB o) hL hg _ _ Ψ hU hf hm hP d,
      fun K₀ hK₀ hK _ hq' S' adj T' hT' => ?_⟩
    obtain ⟨Dp⟩ := RankOne.nonempty_derivedPoint_pointSelfIntersection hq' hV o hx hxB
    refine isEquivalence_kernel_poincare X hdim r (hθ W) Dp hO a b hbk hL.1 (hbT L hL).1 hf hm
      Ψ hU (fun h => ?_) (fun L₀ hL₀ d => hL₀.exists_atlasTranslation hf hm d)
        (fun _ hL₀ _ _ _ hT => pullbackClass_degreeAtlas_mul C r hm hL₀ hT)
      (fun L₀ hL₀ T hTl hTm hTf K hK hKc _ adj₁ _ hT₁ => ?_)
      hP d hK₀ hK adj hT'
    · have hp := pullbackClass_universalBundle_rigidified hL.1 p e h
      rwa [pointSection_eq_baseSection_comp] at hp
    · have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
      obtain ⟨ψc, h₁, h₂, h₃, hker⟩ :=
        exists_lineClasses_isEquivalence_kernel hq' F θ hθ hPd hlaw hdim P₁ ε φ₀ hpoint
      have : Algebra.Smooth k (LaurentPolynomial k) := smooth_laurentPolynomial
      have : AlgebraicGeometry.IsReduced W.left := AlgebraicGeometry.isReduced_of_smooth W.hom
      refine hker ⟨inferInstance, inferInstance⟩ ⟨inferInstance, inferInstance⟩ hK
        (pullbackClass_reductionPair_eq_poincare C r hPd φ hU₁ hφ (ClassicalLanglands.point V) hline
          he₀ hc hζ hθ
          (a := ObjectProperty.homMk (a ≫ pathFibreProduct.fst _ e)) hρc hψ hf₁ ha L hL K hK ?_ ?_
          ψc h₁ h₂ h₃ ⟨inferInstance, inferInstance⟩ ⟨inferInstance, inferInstance⟩)
        adj₁ hT₁
      · refine (congrArg _ hKc).trans ?_
        refine (pullbackClass_degreeAtlas_mul C r hm hL₀ hTm).trans ?_
        exact (congrArg₂ (· * ·) (congrArg _ hKc) (congrArg _ hKc)).symm
      · intro U₀ j _ hj
        have h1 := pullbackClass_universalBundle_rigidified hL.1 p e a
        rw [pointSection_eq_baseSection_comp] at h1
        obtain ⟨hq₀, hj₀⟩ := pullbackClass_of_restriction hTf
        have hcomp : ∀ {P Q R : Prestack k} (v : P ⟶ Q) (w : Q ⟶ R),
            Prestack.prod.map (𝟙 J) v ≫ Prestack.prod.map (𝟙 J) w =
              Prestack.prod.map (𝟙 J) (v ≫ w) := fun v w =>
          Prestack.prod.hom_ext (by rw [Category.assoc, Prestack.prod.map_fst,
              Category.comp_id, Prestack.prod.map_fst, Prestack.prod.map_fst])
            (by rw [Category.assoc, Prestack.prod.map_snd, ← Category.assoc, Prestack.prod.map_snd,
              Prestack.prod.map_snd, Category.assoc])
        refine ((congrArg _ hKc).trans (pullbackClass_pullbackClass _ _ _)).trans ?_
        refine ((congrArg (fun g => pullbackClass g (sheafClass T)) (?_ : _ =
          Prestack.prod.map (𝟙 J) (pointsDeRhamMap (j ≫ Autoduality.curveMap r) ≫
            (ClassicalPrestack.deRhamMap (degreeAtlas L₀ hL₀.hasFibreDegree) :
              pointsDeRham A ⟶ _) ≫ ClassicalPrestack.deRhamMap (degreePieceι X 0)))).trans
          (pullbackClass_punctured_eq p r hf hm hL₀ j hj J T hTm ?_)).trans (hj₀ _)
        · exact hcomp _ _
        · rw [← Category.assoc (Prestack.toPoint J)]
          exact (hq₀ _).trans h1

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
