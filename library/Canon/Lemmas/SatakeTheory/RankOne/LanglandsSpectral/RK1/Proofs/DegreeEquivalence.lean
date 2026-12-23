import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.SelfIntersection
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.DegreeKernel
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.PointSlices

/-!
# A Poincaré bundle gives an equivalence on each degree

For a model `(J × O) × Z` of the local systems, `J` the stack of a scheme and `O` a derived point,
the kernel of a Poincaré bundle on the part of degree `d` is an equivalence, provided that the
atlas of degree `d` is the translate of that of degree zero, that a multiplicative bundle is
multiplicative on the Jacobian, and that one restricting on the curve to the bundle of the map of
`J` gives Laumon's equivalence.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13; Laumon,
*Transformation de Fourier généralisée*, §2 and §6.

## Main results

* `LanglandsSpectral.RK1.nonempty_point_schemeStack`: a point of the stack of a scheme.
* `LanglandsSpectral.RK1.isEquivalence_kernel_poincare`: the equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
  SatakeTheory.RankOne.InfinityCat InfinityFoundations
open InfinityCat.SymmetricMonoidalInfinityCategory LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement
open SatakeTheory.RankOne.DerivedGeometry.Prestack (sheafClass pullbackClass)
open SSet (overFibreMap)
open ClassicalLanglands LanglandsStatement.RankOne SatakeTheory.RankOne.LanglandsStatement.RankOne
  LanglandsSpectral.RankOne SatakeTheory.RankOne.LanglandsSpectral.RankOne
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- A point of a scheme gives a point of its stack. -/
theorem nonempty_point_schemeStack {W : Over (Spec (CommRingCat.of k))}
    (t : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ W)
    {J : Prestack k} (θ : (schemeOrdinaryPoints k).obj W ⟶ J.obj) :
    Nonempty (Prestack.point k ⟶ J) := by
  let n := nerveEquiv.symm (((Scheme.schemePoints (CommRingCat.of k)).obj W).elementsMk
    (CommAlgCat.of k k) t)
  obtain ⟨f, hf, -⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial J.property
    (𝟙 (animatedAlgebras k : SSet.{u + 1}))
    (isStronglyInitial_ofAlgebraFunctor_self (isEquivalence_toAnimated k))
    (θ.left.app (op ⦋0⦌) n)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w θ) (op ⦋0⦌)) n).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl)))
  exact ⟨ObjectProperty.homMk (Over.homMk f hf)⟩

variable [IsAlgClosed k]

-- the products of stacks are slow to unify

set_option maxHeartbeats 1000000 in
-- the products of stacks are slow to unify
/-- **The kernel of a Poincaré bundle on one degree is an equivalence.** -/
theorem isEquivalence_kernel_poincare [SSet.Quasicategory (DGAlgebra k)]
    {hq : IsCoCartesianFamily (moduleFamilyProj k)}
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] {Z : Prestack k}
    {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj}
    {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A]
    {n : ℕ} (hdim : topologicalKrullDim A.left = n)
    (r : (picardDegreeFunctor p 0).RepresentableBy A)
    {W : Over (Spec (CommRingCat.of k))} [GrpObj W] [IsSeparated W.hom] [CompactSpace W.left]
    [LocallyOfFiniteType W.hom]
    {J : Prestack k} {θ : (schemeOrdinaryPoints k).obj W ⟶ J.obj}
    (hθ : SSet.IsUniversalMapTo IsDerivedStack θ)
    {O : Prestack k} (D : DerivedPoint hq O) (hO : Prestack.IsPerfectArtinStack O)
    (a : J.obj ⟶ pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e)
    (b : O.obj ⟶ pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e)
    (hbk : ∀ s, SSet.mapπ₀ (overFibreMap b (resolvedPoint (CommDGAlgCat.ofAlgebra k k))) s =
      SSet.π₀.mk (LanglandsSpectral.sectionValue (rigidifiedUnit p e) _))
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : Prestack.IsLineBundle Z L)
    (hne₁ : pullbackClass (Prestack.prod.map
        (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) : O ⟶ localSystems X Z)
        (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) ≠ 1)
    {f : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hf : HasPointValues f)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m)
    (Ψ : Prestack.prod (Prestack.prod J O) Z ⟶ localSystems X Z)
    (hU : pullbackClass (Prestack.prod.map Ψ (𝟙 (schemeDeRham X)))
        (sheafClass (universalBundle L)) =
      pullbackClass (Prestack.prod.map
          (Prestack.prod.fst (Prestack.prod J O) Z ≫ Prestack.prod.fst J O ≫
            (ObjectProperty.homMk (a ≫ pathFibreProduct.fst _ e) : J ⟶ localSystems X Z))
          (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) *
        pullbackClass (Prestack.prod.map
          (Prestack.prod.fst (Prestack.prod J O) Z ≫ Prestack.prod.snd J O ≫
            (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) : O ⟶ localSystems X Z))
          (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) *
        pullbackClass
          (Prestack.prod.fst (Prestack.prod (Prestack.prod J O) Z) (schemeDeRham X) ≫
            Prestack.prod.snd (Prestack.prod J O) Z) (sheafClass L))
    -- the rigidification
    (hrig : ∀ {Q : Prestack k}
      (h : Q.obj ⟶ pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e),
      pullbackClass (Prestack.prod.lift
          (ObjectProperty.homMk (h ≫ pathFibreProduct.fst _ e) : Q ⟶ localSystems X Z)
          (Prestack.toPoint Q ≫ BasePoint.baseSection k ≫
            ClassicalPrestack.deRhamMap (schemePrestackMap p)))
        (sheafClass (universalBundle L)) = 1)
    -- the translation
    (htrans : ∀ (L₀ : (X ⊗ A).left.LineBundle) (hL₀ : IsUniversal r L₀) (d : ℤ),
      ∃ (rd : (picardDegreeFunctor p d).RepresentableBy A) (Ld : (X ⊗ A).left.LineBundle)
        (hLd : IsUniversal rd Ld), ∀ (Q : Prestack k)
        (T : (Prestack.QCoh (Prestack.prod Q (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌),
        Prestack.IsLineBundle _ T → IsMultiplicativeBundle m T →
        pullbackClass (Prestack.prod.lift (𝟙 Q) (Prestack.toPoint Q ≫
          (BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap (schemePrestackMap p)) ≫
            ClassicalPrestack.deRhamMap f)) (sheafClass T) = 1 →
        pullbackClass (Prestack.prod.map (𝟙 Q)
            ((ClassicalPrestack.deRhamMap (degreeAtlas Ld hLd.hasFibreDegree) :
              pointsDeRham A ⟶ _) ≫ ClassicalPrestack.deRhamMap (degreePieceι X d)))
              (sheafClass T) =
          pullbackClass (Prestack.prod.map (𝟙 Q)
            ((ClassicalPrestack.deRhamMap (degreeAtlas L₀ hL₀.hasFibreDegree) :
              pointsDeRham A ⟶ _) ≫ ClassicalPrestack.deRhamMap (degreePieceι X 0)))
              (sheafClass T))
    -- multiplicativity in degree zero
    (hadd : ∀ (L₀ : (X ⊗ A).left.LineBundle) (hL₀ : IsUniversal r L₀) (Q : Prestack k)
      (T : (Prestack.QCoh (Prestack.prod Q (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌),
      Prestack.IsLineBundle _ T → IsMultiplicativeBundle m T →
      let c := pullbackClass (Prestack.prod.map (𝟙 Q)
        ((ClassicalPrestack.deRhamMap (degreeAtlas L₀ hL₀.hasFibreDegree) :
          pointsDeRham A ⟶ _) ≫ ClassicalPrestack.deRhamMap (degreePieceι X 0))) (sheafClass T)
      pullbackClass (Prestack.prod.map (𝟙 Q) (pointsDeRhamMap μ[A])) c =
        pullbackClass (Prestack.prod.map (𝟙 Q) (pointsDeRhamMap (fst A A))) c *
          pullbackClass (Prestack.prod.map (𝟙 Q) (pointsDeRhamMap (snd A A))) c)
    -- Laumon's equivalence
    (hlau : ∀ (L₀ : (X ⊗ A).left.LineBundle) (hL₀ : IsUniversal r L₀)
      (T : (Prestack.QCoh (Prestack.prod J (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌),
      Prestack.IsLineBundle _ T → IsMultiplicativeBundle m T →
      pullbackClass (Prestack.prod.map (𝟙 J)
          (ClassicalPrestack.deRhamMap f : schemeDeRham X ⟶ _)) (sheafClass T) =
        pullbackClass (Prestack.prod.map
          (ObjectProperty.homMk (a ≫ pathFibreProduct.fst _ e) : J ⟶ localSystems X Z)
          (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) →
      ∀ K : (Prestack.QCoh (Prestack.prod J (pointsDeRham A)) : SSet.{u + 1}) _⦋0⦌,
      Prestack.IsLineBundle _ K →
      sheafClass K = pullbackClass (Prestack.prod.map (𝟙 J)
        ((ClassicalPrestack.deRhamMap (degreeAtlas L₀ hL₀.hasFibreDegree) :
          pointsDeRham A ⟶ _) ≫ ClassicalPrestack.deRhamMap (degreePieceι X 0)))
          (sheafClass T) →
      ∀ {S : underlyingQCat (Prestack.qcohMonoidal hq (Prestack.prod J (pointsDeRham A))) ⟶
          underlyingQCat (Prestack.qcohMonoidal hq (pointsDeRham A))}
        (_ : InfinityCat.Adjunction (underlyingFunctor
          (C := Prestack.qcohMonoidal hq (pointsDeRham A))
          (D := Prestack.qcohMonoidal hq (Prestack.prod J (pointsDeRham A)))
          (Prestack.isSymMonFunctor_pullback hq (Prestack.prod.snd J (pointsDeRham A)))) S)
        {T' : (Prestack.QCoh (Prestack.prod J (pointsDeRham A)) : SSet.{u + 1}) ⊗
            (Prestack.QCoh (Prestack.prod J (pointsDeRham A)) : SSet.{u + 1}) ⟶
          (Prestack.QCoh (Prestack.prod J (pointsDeRham A)) : SSet.{u + 1})}
        (_ : (Prestack.qcohMonoidal hq (Prestack.prod J (pointsDeRham A))).IsTensorProduct T'),
        InfinityCat.IsEquivalence (X := (Prestack.QCoh J : SSet.{u + 1}))
          (Y := (Prestack.QCoh (pointsDeRham A) : SSet.{u + 1}))
          (Prestack.underlyingPullback (Prestack.prod.fst J (pointsDeRham A)) ≫
            (lift (𝟙 _) (SSet.const K) ≫ T') ≫ S.hom))
    {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
      SSet.{u + 1}) _⦋0⦌} (hP : HasPoincareLaws L f m P) (d : ℤ)
    {K₀ : (Prestack.QCoh (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham) :
      SSet.{u + 1}) _⦋0⦌} (hK₀ : Prestack.IsLineBundle _ K₀)
    (hK : sheafClass K₀ = pullbackClass (Prestack.prod.map
      (Prestack.prod.lift (𝟙 (Prestack.prod J O))
        (Prestack.toPoint (Prestack.prod J O) ≫
          (ObjectProperty.homMk e : Prestack.point k ⟶ Z)) ≫ Ψ)
      (ClassicalPrestack.deRhamMap (degreePieceι X d))) (sheafClass P))
    {S : underlyingQCat (Prestack.qcohMonoidal hq
        (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham)) ⟶
      underlyingQCat (Prestack.qcohMonoidal hq (degreePiece X d).deRham)}
    (adjS : InfinityCat.Adjunction (underlyingFunctor
      (C := Prestack.qcohMonoidal hq (degreePiece X d).deRham)
      (D := Prestack.qcohMonoidal hq
        (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham))
      (Prestack.isSymMonFunctor_pullback hq
        (Prestack.prod.snd (Prestack.prod J O) (degreePiece X d).deRham))) S)
    {T : (Prestack.QCoh (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham) :
          SSet.{u + 1}) ⊗
        (Prestack.QCoh (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham) :
          SSet.{u + 1}) ⟶
      (Prestack.QCoh (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham) :
        SSet.{u + 1})}
    (hT : (Prestack.qcohMonoidal hq (Prestack.prod (Prestack.prod J O)
      (degreePiece X d).deRham)).IsTensorProduct T) :
    InfinityCat.IsEquivalence (X := (Prestack.QCoh (Prestack.prod J O) : SSet.{u + 1}))
      (Y := (Prestack.QCoh (degreePiece X d).deRham : SSet.{u + 1}))
      (Prestack.underlyingPullback
          (Prestack.prod.fst (Prestack.prod J O) (degreePiece X d).deRham) ≫
        (lift (𝟙 _) (SSet.const K₀) ≫ T) ≫ S.hom) := by
  obtain ⟨L₀, hL₀⟩ := exists_isUniversal r
  obtain ⟨rd, Ld, hLd, hd⟩ := htrans L₀ hL₀ d
  obtain ⟨u₀⟩ := nonempty_point_schemeStack (toUnit _ ≫ η[W]) θ
  let Pic := (picardPrestack X).deRham
  let JO := Prestack.prod J O
  let π : Prestack.point k ⟶ Z := ObjectProperty.homMk e
  let uJ : J ⟶ localSystems X Z := ObjectProperty.homMk (a ≫ pathFibreProduct.fst _ e)
  let uO : O ⟶ localSystems X Z := ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e)
  let s : JO ⟶ Prestack.prod JO Z := Prestack.prod.lift (𝟙 JO) (Prestack.toPoint JO ≫ π)
  let U := sheafClass (universalBundle (X := X) L)
  let αX : schemeDeRham X ⟶ Pic := ClassicalPrestack.deRhamMap f
  let y : Prestack.point k ⟶ schemeDeRham X :=
    BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap (schemePrestackMap p)
  -- the bundle of the model at the point of `Z`
  let V := (Prestack.underlyingPullback (Prestack.prod.map (s ≫ Ψ) (𝟙 Pic))).app (op ⦋0⦌) P
  have hV : sheafClass V = pullbackClass (Prestack.prod.map (s ≫ Ψ) (𝟙 Pic)) (sheafClass P) :=
    (Prestack.pullbackClass_sheafClass _ _).symm
  have hVl : Prestack.IsLineBundle _ V := hP.1.pullback _
  have hVm : IsMultiplicativeBundle m V := IsMultiplicativeBundle.pullback hP.2.2 (s ≫ Ψ)
  have hVι : sheafClass K₀ = pullbackClass
      (Prestack.prod.map (𝟙 JO) (ClassicalPrestack.deRhamMap (degreePieceι X d)))
      (sheafClass V) := by
    rw [hK, hV, Prestack.pullbackClass_pullbackClass, Prestack.prod.map_map, Category.id_comp,
      Category.comp_id]
  -- its restriction along the curve
  have hVf : pullbackClass (Prestack.prod.map (𝟙 JO) αX) (sheafClass V) =
      pullbackClass (Prestack.prod.map (Prestack.prod.fst J O ≫ uJ) (𝟙 (schemeDeRham X))) U *
        pullbackClass (Prestack.prod.map (Prestack.prod.snd J O ≫ uO) (𝟙 (schemeDeRham X))) U := by
    have hPf : pullbackClass (Prestack.prod.map (𝟙 (localSystems X Z)) αX) (sheafClass P) =
        sheafClass (universalBundle L) :=
      (Prestack.pullbackClass_sheafClass _ _).trans (Prestack.sheafClass_eq_iff.2 hP.2.1)
    have h := congrArg (pullbackClass (Prestack.prod.map s (𝟙 (schemeDeRham X)))) hU
    rw [map_mul, map_mul, Prestack.pullbackClass_pullbackClass,
      Prestack.pullbackClass_pullbackClass, Prestack.pullbackClass_pullbackClass,
      Prestack.pullbackClass_pullbackClass, Prestack.prod.map_map, Prestack.prod.map_map,
      Prestack.prod.map_map, Category.id_comp, ← Category.assoc s, Prestack.prod.lift_fst,
      Category.id_comp, ← Category.assoc s, Prestack.prod.lift_fst, Category.id_comp,
      ← Category.assoc (Prestack.prod.map s _), Prestack.prod.map_fst, Category.assoc,
      Prestack.prod.lift_snd, ← Prestack.pullbackClass_pullbackClass _ (Prestack.toPoint JO ≫ π),
      ← Prestack.pullbackClass_pullbackClass _ π, pullbackClass_point_eq_one hL, map_one,
      map_one, mul_one] at h
    rw [← h, hV, ← hPf, Prestack.pullbackClass_pullbackClass, Prestack.pullbackClass_pullbackClass,
      Prestack.prod.map_map, Prestack.prod.map_map, Category.id_comp, Category.id_comp,
      Category.comp_id, Category.comp_id]
  have hVp : pullbackClass (Prestack.prod.lift (𝟙 JO) (Prestack.toPoint JO ≫ y ≫ αX))
      (sheafClass V) = 1 := by
    have h := congrArg (pullbackClass (Prestack.prod.lift (𝟙 JO) (Prestack.toPoint JO ≫ y))) hVf
    rw [map_mul, Prestack.pullbackClass_pullbackClass, Prestack.pullbackClass_pullbackClass,
      Prestack.pullbackClass_pullbackClass] at h
    have e₁ : ∀ {Q : Prestack k} (g : JO ⟶ Q) (h' : Q ⟶ localSystems X Z),
        Prestack.prod.lift (𝟙 JO) (Prestack.toPoint JO ≫ y) ≫
            Prestack.prod.map (g ≫ h') (𝟙 (schemeDeRham X)) =
          g ≫ Prestack.prod.lift h' (Prestack.toPoint Q ≫ y) := fun {Q} g h' => by
      refine Prestack.prod.hom_ext ?_ ?_
      · rw [Category.assoc, Prestack.prod.map_fst, ← Category.assoc, Prestack.prod.lift_fst,
          Category.id_comp, Category.assoc, Prestack.prod.lift_fst]
      · rw [Category.assoc, Prestack.prod.map_snd, ← Category.assoc, Prestack.prod.lift_snd,
          Category.comp_id, Category.assoc, Prestack.prod.lift_snd, ← Category.assoc g,
          Prestack.toPoint_ext (g ≫ Prestack.toPoint Q) (Prestack.toPoint JO)]
    rw [e₁, e₁, ← Prestack.pullbackClass_pullbackClass (Prestack.prod.fst J O),
      ← Prestack.pullbackClass_pullbackClass (Prestack.prod.snd J O),
          show pullbackClass (Prestack.prod.lift uJ (Prestack.toPoint J ≫ y)) U = 1 from hrig a,
      show pullbackClass (Prestack.prod.lift uO (Prestack.toPoint O ≫ y)) U = 1 from hrig b,
          map_one,
      map_one, mul_one] at h
    rw [← h]
    refine congrArg (fun g => pullbackClass g (sheafClass V)) (Prestack.prod.hom_ext ?_ ?_)
    · rw [Category.assoc, Prestack.prod.map_fst, Prestack.prod.lift_fst, Category.comp_id,
        Prestack.prod.lift_fst]
    · simp only [Category.assoc, Prestack.prod.map_snd, Prestack.prod.lift_snd]
      rw [← Category.assoc (Prestack.prod.lift _ _), Prestack.prod.lift_snd, Category.assoc]
  have hVd := hd JO V hVl hVm hVp
  -- the atlases
  let α : pointsDeRham A ⟶ (degreePiece X d).deRham :=
    ClassicalPrestack.deRhamMap (degreeAtlas Ld hLd.hasFibreDegree)
  let α₀ : pointsDeRham A ⟶ Pic :=
    (ClassicalPrestack.deRhamMap (degreeAtlas L₀ hL₀.hasFibreDegree) :
      pointsDeRham A ⟶ (degreePiece X 0).deRham) ≫
      ClassicalPrestack.deRhamMap (degreePieceι X 0)
  have hKα : pullbackClass (Prestack.prod.map (𝟙 JO) α) (sheafClass K₀) =
      pullbackClass (Prestack.prod.map (𝟙 JO) α₀) (sheafClass V) := by
    rw [hVι, Prestack.pullbackClass_pullbackClass, Prestack.prod.map_map, Category.id_comp]
    exact hVd
  obtain ⟨M, δ, i, c, hc, hcB⟩ := exists_class_universalBundle hbk hL D hne₁
  obtain ⟨t, ht⟩ := exists_twist_ne (L := L) (J := J) (O := O) hf hm p d
  refine isEquivalence_kernel_degree hq X hdim hLd hθ u₀ D hO hK₀ ?_ (fun o K hKl hKc S₁ adj T₁
    hT₁ => ?_) t (fun σ w => ?_) adjS hT
  · dsimp only
    rw [hKα]
    exact hadd L₀ hL₀ JO V hVl hVm
  · let i₀ : J ⟶ JO := Prestack.prod.lift (𝟙 J) (Prestack.toPoint J ≫ o)
    let V₁ := (Prestack.underlyingPullback (Prestack.prod.map i₀ (𝟙 Pic))).app (op ⦋0⦌) V
    have hV₁ : sheafClass V₁ = pullbackClass (Prestack.prod.map i₀ (𝟙 Pic)) (sheafClass V) :=
      (Prestack.pullbackClass_sheafClass _ _).symm
    refine hlau L₀ hL₀ V₁ (hVl.pullback _) (hVm.pullback i₀) ?_ K hKl ?_ adj hT₁
    · have h := congrArg (pullbackClass (Prestack.prod.map i₀ (𝟙 (schemeDeRham X)))) hVf
      rw [map_mul, Prestack.pullbackClass_pullbackClass, Prestack.pullbackClass_pullbackClass,
        Prestack.pullbackClass_pullbackClass, Prestack.prod.map_map, Prestack.prod.map_map,
        Prestack.prod.map_map, Category.id_comp, Category.comp_id, Category.id_comp,
        ← Category.assoc i₀, Prestack.prod.lift_fst, Category.id_comp, ← Category.assoc i₀,
        Prestack.prod.lift_snd, Category.assoc,
        show Prestack.prod.map (Prestack.toPoint J ≫ o ≫ uO) (𝟙 (schemeDeRham X)) =
          Prestack.prod.map (Prestack.toPoint J) (𝟙 (schemeDeRham X)) ≫
            Prestack.prod.map (o ≫ uO) (𝟙 (schemeDeRham X)) by
          rw [Prestack.prod.map_map, Category.id_comp],
        ← Prestack.pullbackClass_pullbackClass _ (Prestack.prod.map (o ≫ uO) _),
        pullbackClass_universalBundle_point hbk hL o, map_one, mul_one] at h
      rw [hV₁, Prestack.pullbackClass_pullbackClass, Prestack.prod.map_map, Category.id_comp,
        Category.comp_id]
      exact h
    · have h := congrArg (pullbackClass (Prestack.prod.map i₀ (𝟙 (pointsDeRham A)))) hKα
      rw [Prestack.pullbackClass_pullbackClass, Prestack.pullbackClass_pullbackClass,
        Prestack.prod.map_map, Prestack.prod.map_map, Category.comp_id, Category.id_comp,
        Category.id_comp] at h
      rw [hKc, hV₁, Prestack.pullbackClass_pullbackClass, Prestack.prod.map_map,
        Category.id_comp, Category.comp_id]
      exact h
  · rw [hK]
    exact ht uJ uO Ψ hU hL hP i hc hcB π σ w

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
