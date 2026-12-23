import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiMapExists
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.AbelJacobiValues
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.Proofs.CurvePointClass
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.Proofs.ValueIndependence
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.BundleTriviality
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.SelfIntersection
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.LineBundleMaps.Proofs.DerivedPointClassMap
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.AdditiveEvaluationClass
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.DerivedPointComponents
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.MultiplicativeClassBundle

/-!
# The model of the derived point

A class of degree two of `pt/𝔾ₘ` stays non-zero along Abel–Jacobi maps evaluated at points, these
maps being trivial on suitable charts. So the class of degree two on `Pic_dR`
restricted to the curve along any Abel–Jacobi map is one non-zero class, whose bundle on `O × X_dR`
over the self-intersection `O` of a point of the affine line is trivial on affines, at the rational
point and over the closed point. So it is classified by a map of `O` into the rigidified local
systems, and the bundle of the class on `O × Pic_dR` is multiplicative and restricts to the
universal bundle of that map.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13; Laumon,
*Transformation de Fourier généralisée*, §6.

## Main results

* `LanglandsSpectral.RK1.exists_derivedPointModel`;
* `LanglandsSpectral.RK1.exists_derivedPointModels`: for every classifying stack.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite InfinityCat
  SatakeTheory.RankOne.InfinityCat InfinityFoundations
open MonoidalCategory DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack AlgebraicGeometry CommDGAlgCat
open ClassicalLanglands LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement.RankOne LanglandsSpectral.RankOne
  SatakeTheory.RankOne.LanglandsSpectral.RankOne
open SatakeTheory.RankOne.LanglandsSpectral.CurveClasses (IsTrivialisation
  exists_abelJacobi_transition pointClassPullback_abelJacobi_ne_zero)
open AlgebraicSet (functionFieldAlgebra)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours preadditive_hoSheaves quasicategory_hoSheaves
  DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [AlgebraicGeometry.IsIntegral X.left]
  {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}

/-- **Classes from `pt/𝔾ₘ` do not depend on the Abel–Jacobi map.** -/
theorem pointClassPullback_abelJacobi_eq (x : 𝟙_ (Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    ⟶ X)
    {f a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hf : HasPointValues f) (ha : HasPointValues a)
    {U₁ U₂ : X.left.Opens} [Nonempty U₁] [Nonempty U₂] [Nonempty ↑(U₁ ⊓ U₂)]
    (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂) (hW : IsAffineOpen (U₁ ⊓ U₂))
    (hcov : U₁ ⊔ U₂ = ⊤)
    {α₁ : (trivialPointGm _).obj (CurveClasses.chartPoint hU₁).1 ⟶
      (f.comp (evaluationAt x)).obj (CurveClasses.chartPoint hU₁)}
    {α₂ : (trivialPointGm _).obj (CurveClasses.chartPoint hU₂).1 ⟶
      (f.comp (evaluationAt x)).obj (CurveClasses.chartPoint hU₂)}
    (hα₁ : IsTrivialisation α₁) (hα₂ : IsTrivialisation α₂)
    (hτ : letI := functionFieldAlgebra X.hom
      ∃ τ : X.left.functionField, τ ≠ 0 ∧ τ ∈ (germAlgHom U₁).range ∧
        τ⁻¹ ∈ (germAlgHom U₂).range ∧
        (∀ w ∈ (germAlgHom U₁).range, ∃ n : ℕ, w * τ⁻¹ ^ n ∈ (germAlgHom U₂).range) ∧
        (∀ w ∈ (germAlgHom U₂).range, ∃ n : ℕ, w * τ ^ n ∈ (germAlgHom U₁).range) ∧
        ∀ w ∈ (germAlgHom (U₁ ⊓ U₂)).range, ∃ n : ℕ, w * τ ^ n ∈ (germAlgHom U₁).range)
    (c : unitSheaf (ClassicalPrestack.deRham (k := k) (classifyingGm (CommRingCat.of k))) ⟶
      (hoPullback (toPoint (ClassicalPrestack.deRham (k := k)
        (classifyingGm (CommRingCat.of k))))).obj
        L) :
    pointClassPullback (ClassicalPrestack.deRhamMap (k := k) f)
        (pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (evaluationAt x)) c) =
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k) a)
        (pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (evaluationAt x)) c) := by
  rw [pointClassPullback_deRhamMap_comp, pointClassPullback_deRhamMap_comp]
  exact pointClassPullback_eq_of_values (F := f.comp (evaluationAt x))
    (F₀ := a.comp (evaluationAt x)) (exists_vertical_evaluationAt_abelJacobi x hf ha) hU₁ hU₂ hW
    hcov hα₁ hα₂ hτ c

omit [IsAlgClosed k] in
/-- The bundle of a class is trivial along a rational point. -/
theorem pullbackClass_section_eq_one [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} {D : DerivedPoint hm O}
    {d : colourFromPoint hm D.base L ≅ D.baseTriangle.degree}
    (i : letI := hasShift_hoSheaves (Prestack.point k); L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    {Y : Prestack k} {e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L}
    {c : SheafClasses (Prestack.prod O Y)}
    (hc : D.IsBundleOfClass d (Prestack.prod.fst O Y) (Prestack.prod.snd O Y) e c)
    (g : Prestack.point k ⟶ Y) :
    pullbackClass (Prestack.prod.lift (𝟙 O) (toPoint O ≫ g)) c = 1 := by
  have h := congrArg (pullbackClass (Prestack.prod.lift (𝟙 O) (toPoint O)))
    (hc.pullback_point i g)
  rwa [pullbackClass_pullbackClass, map_one, show Prestack.prod.lift (𝟙 O) (toPoint O) ≫
      Prestack.prod.map (𝟙 O) g = Prestack.prod.lift (𝟙 O) (toPoint O ≫ g) by
    refine Prestack.prod.hom_ext ?_ ?_
    · rw [Category.assoc, Prestack.prod.map_fst, Category.comp_id, Prestack.prod.lift_fst,
        Prestack.prod.lift_fst]
    · rw [Category.assoc, Prestack.prod.map_snd, ← Category.assoc, Prestack.prod.lift_snd,
        Prestack.prod.lift_snd]] at h

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left] in
/-- Bundles of a class additive along `m`, and of its opposite, along a map from the curve: the
two candidates for a universal bundle. -/
theorem exists_bundles_of_class [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} {D : DerivedPoint hm O}
    (d : colourFromPoint hm D.base L ≅ D.baseTriangle.degree)
    (ε : unitSheaf (ClassicalPrestack.deRham (k := k) (picardPrestack X)) ⟶
      (hoPullback (toPoint (ClassicalPrestack.deRham (k := k) (picardPrestack X)))).obj L)
    (α : LanglandsStatement.schemeDeRham X ⟶ (ClassicalPrestack.deRham (k := k) (picardPrestack X)))
    (hα : pointClassPullback α ε ≠ 0) :
    ∃ c, D.IsBundleOfClass d (Prestack.prod.fst O (LanglandsStatement.schemeDeRham X))
        (Prestack.prod.snd O (LanglandsStatement.schemeDeRham X)) (pointClassPullback α ε) c ∧
      ∀ u, u = c ∨ u * c = 1 → u ≠ 1 ∧
        ∀ (β : LanglandsStatement.schemeDeRham X ⟶
          (ClassicalPrestack.deRham (k := k) (picardPrestack X))),
          pointClassPullback β ε = pointClassPullback α ε →
        ∀ m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
          pointClassPullback (ClassicalPrestack.deRhamMap (k := k) m) ε =
            pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareFst X)) ε +
              pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareSnd X)) ε →
          ∃ T, IsLineBundle _ T ∧ IsMultiplicativeBundle m T ∧
            pullbackClass (Prestack.prod.map (𝟙 O) β) (sheafClass T) = u := by
  obtain ⟨P, hP, hPg, hPm⟩ := exists_multiplicativeBundle_of_class d X ε
  obtain ⟨P', hP', hPg', hPm'⟩ := exists_multiplicativeBundle_of_class d X (-ε)
  have hn : ∀ {V W : Prestack k} (g : W ⟶ V) (u : unitSheaf V ⟶ (hoPullback (toPoint V)).obj L),
      pointClassPullback g (-u) = -pointClassPullback g u := fun g u => by
    rw [eq_neg_iff_add_eq_zero, ← pointClassPullback_add, neg_add_cancel, pointClassPullback_zero]
  have hc := hPg α
  refine ⟨_, hc, fun u hu => ?_⟩
  rcases hu with rfl | hu
  · exact ⟨fun h1 => hα (hc.eq_one_iff_prod.1 h1), fun β hβ m hadd => ⟨P, hP, hPm m hadd,
      ((hβ ▸ hPg β).unique hc)⟩⟩
  · obtain rfl : u = pullbackClass (Prestack.prod.map (𝟙 O) α) (sheafClass P') :=
      left_inv_eq_right_inv hu ((hc.mul (hPg' α)).eq_one_iff_prod.2 (by rw [hn, add_neg_cancel]))
    refine ⟨fun h1 => hα (neg_eq_zero.1 ((hn α ε).symm.trans ((hPg' α).eq_one_iff_prod.1 h1))),
      fun β hβ m hadd => ⟨P', hP', hPm' m ?_, ?_⟩⟩
    · rw [hn, hn, hn, hadd, neg_add]
    · have h : pointClassPullback β (-ε) = pointClassPullback α (-ε) := by rw [hn, hn, hβ]
      exact (h ▸ hPg' β).unique (hPg' α)

/-- **The map of the derived point into the rigidified local systems with its bundles.** -/
theorem exists_derivedPointModel
    {Z : Prestack k} {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (p : Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶ X)
    (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj)
    (hv : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm (CommAlgCat.of k k))) =
      η.left.app (op ⦋0⦌) (trivialTorsor k (AddMonoidAlgebra k ℤ)))
    {V : Over (animatedAlgebras k : SSet.{u + 1})} (hV : SSet.leftFibrations V.hom)
    {x₀ : V.left _⦋0⦌} (hx : IsStronglyInitial x₀)
    (hxB : V.hom.app _ x₀ = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k (Polynomial k))))
    (o : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ V) :
    ∃ b : (pointSelfIntersection hV o).obj ⟶
        pathFibreProduct (mappingFibration.evalSection (LanglandsStatement.pointSection p) Z.obj) e,
      (∀ s, SSet.mapπ₀ (overFibreMap b (resolvedPoint (CommDGAlgCat.ofAlgebra k k))) s =
        SSet.π₀.mk (LanglandsSpectral.sectionValue (rigidifiedUnit p e) _)) ∧
      ∀ L, IsGeneratingLineBundle Z L →
        pullbackClass (Prestack.prod.map
            (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) :
              pointSelfIntersection hV o ⟶ LanglandsStatement.localSystems X Z)
            (𝟙 (LanglandsStatement.schemeDeRham X))) (sheafClass (universalBundle L)) ≠ 1 ∧
        (∀ c : (algebraFibre (pointSelfIntersection hV o).obj (squareZeroShift k k k 1)) _⦋0⦌,
          IsStronglyInitial ((pullback.fst _ _ :
            _ ⟶ (pointSelfIntersection hV o).obj.left).app _ c) →
          SSet.mapπ₀ (overFibreMap b (resolvedPoint (squareZeroShift k k k 1))) (SSet.π₀.mk c) ≠
            SSet.π₀.mk (LanglandsSpectral.sectionValue (rigidifiedUnit p e) _)) ∧
        ∀ f, HasPointValues (X := X) f → ∀ m, HasTensorValues (X := X) m →
          ∃ T, IsLineBundle _ T ∧ IsMultiplicativeBundle m T ∧
            pullbackClass (Y := Prestack.prod (pointSelfIntersection hV o)
              (LanglandsStatement.schemeDeRham X))
                (Prestack.prod.map (𝟙 (pointSelfIntersection hV o))
                  (ClassicalPrestack.deRhamMap (k := k) f : LanglandsStatement.schemeDeRham X ⟶ _))
                  (sheafClass T) =
              pullbackClass (Prestack.prod.map
                  (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) :
                    pointSelfIntersection hV o ⟶ LanglandsStatement.localSystems X Z)
                  (𝟙 (LanglandsStatement.schemeDeRham X))) (sheafClass (universalBundle L)) := by
  let := hasShift_hoSheaves (Prestack.point k)
  have := quasicategory_dgAlgebra (k := k)
  have hm₀ := isCoCartesianFamily_moduleFamilyProj (k := k)
  obtain ⟨D⟩ := nonempty_derivedPoint_pointSelfIntersection (hm := hm₀) hV o hx hxB
  obtain ⟨d⟩ := D.nonempty_colourFromPoint_iso_degree (L := (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    (Iso.refl _)
  obtain ⟨a, ha⟩ := exists_hasPointValues X
  obtain ⟨ε, ⟨c₀, hε⟩, hεa, hεm⟩ := exists_evaluationClass p a (Iso.refl _)
    (fun c hc => pointClassPullback_abelJacobi_ne_zero p ha (Iso.refl _) c hc)
  obtain ⟨c, hc, hu⟩ := exists_bundles_of_class d ε (ClassicalPrestack.deRhamMap (k := k) a) hεa
  obtain ⟨z, hz⟩ := D.exists_point_eq_one (d := d)
  obtain ⟨b, hbk, hb⟩ := LineBundleMaps.exists_classMap_pointSelfIntersection p e hv hη hV hx hxB
    o c hc.pullback_spec_eq_one (pullbackClass_section_eq_one (Iso.refl _) hc _)
    ⟨z, hz _ _ c hc⟩
  refine ⟨b, hbk, fun M hM => ?_⟩
  obtain ⟨hne, hT⟩ := hu _ (hb M hM)
  refine ⟨hne, mapπ₀_ne_sectionValue_of_pullbackClass_ne_one p e b hM.1 hne, fun f hf m hm => ?_⟩
  refine hT (ClassicalPrestack.deRhamMap (k := k) f) ?_ m (hεm m hm)
  obtain ⟨U₁, U₂, _, _, _, hU₁, hU₂, hW, α₁, α₂, -, -, hα₁, hα₂, -, -, hcov, -, hτ, -⟩ :=
    exists_abelJacobi_transition p hf
  rw [hε]
  exact pointClassPullback_abelJacobi_eq p hf ha hU₁ hU₂ hW hcov hα₁ hα₂ hτ c₀

omit [IsAlgClosed k] in
/-- A classifying stack of `𝔾ₘ` has a generating line bundle. -/
theorem exists_isGeneratingLineBundle {Z : Prestack k}
    {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η) :
    ∃ M, IsGeneratingLineBundle Z M := by
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k (AddMonoidAlgebra k ℤ)
    (isEquivalence_toAnimated k) η
  obtain ⟨-, ⟨M, p, l, hp, hl, h⟩, ⟨M₀, p₀, l₀, hp₀, hl₀, h₀⟩, hall⟩ :=
    qcoh_classifyingStack_equiv_representations_proved k (AddMonoidAlgebra k ℤ)
  obtain ⟨F, Φ, T, J, ⟨hΦ, hlΦ⟩, -, ⟨-, -, hlJ⟩, hF, hFe, hFΦ, -⟩ :=
    hall Z η π hη hπ M p l M₀ p₀ l₀ hp hl h hp₀ hl₀ h₀
  exact exists_isGeneratingLineBundle_of_equivalence (isEquivalence_toAnimated k) hη hπ
    hp hl h h₀ hΦ.1 hlΦ hlJ hF.1 hFe hFΦ

/-- **The model of the derived point** for every classifying stack. -/
theorem exists_derivedPointModels
    (Z : Prestack k) (ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj)
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    (p : Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶ X)
    (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj)
    (hv : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm (CommAlgCat.of k k))) =
      ζ.left.app (op ⦋0⦌) (trivialTorsor k (AddMonoidAlgebra k ℤ)))
    {V : Over (animatedAlgebras k : SSet.{u + 1})} (hV : SSet.leftFibrations V.hom)
    {x₀ : V.left _⦋0⦌} (hx : IsStronglyInitial x₀)
    (hxB : V.hom.app _ x₀ = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k (Polynomial k))))
    (o : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ V) :
    ∃ b : (pointSelfIntersection hV o).obj ⟶
        pathFibreProduct (mappingFibration.evalSection (LanglandsStatement.pointSection p) Z.obj) e,
      (∀ s, SSet.mapπ₀ (overFibreMap b (resolvedPoint (CommDGAlgCat.ofAlgebra k k))) s =
        SSet.π₀.mk (LanglandsSpectral.sectionValue (rigidifiedUnit p e) _)) ∧
      (∀ c : (algebraFibre (pointSelfIntersection hV o).obj (squareZeroShift k k k 1)) _⦋0⦌,
        IsStronglyInitial ((pullback.fst _ _ :
          _ ⟶ (pointSelfIntersection hV o).obj.left).app _ c) →
        SSet.mapπ₀ (overFibreMap b (resolvedPoint (squareZeroShift k k k 1))) (SSet.π₀.mk c) ≠
          SSet.π₀.mk (LanglandsSpectral.sectionValue (rigidifiedUnit p e) _)) ∧
      ∀ L, IsGeneratingLineBundle Z L →
        pullbackClass (Prestack.prod.map
            (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) :
              pointSelfIntersection hV o ⟶ LanglandsStatement.localSystems X Z)
            (𝟙 (LanglandsStatement.schemeDeRham X))) (sheafClass (universalBundle L)) ≠ 1 ∧
        ∀ f, HasPointValues (X := X) f → ∀ m, HasTensorValues (X := X) m →
          ∃ T, IsLineBundle _ T ∧ IsMultiplicativeBundle m T ∧
            pullbackClass (Y := Prestack.prod (pointSelfIntersection hV o)
              (LanglandsStatement.schemeDeRham X))
                (Prestack.prod.map (𝟙 (pointSelfIntersection hV o))
                  (ClassicalPrestack.deRhamMap (k := k) f : LanglandsStatement.schemeDeRham X ⟶ _))
                  (sheafClass T) =
              pullbackClass (Prestack.prod.map
                  (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) :
                    pointSelfIntersection hV o ⟶ LanglandsStatement.localSystems X Z)
                  (𝟙 (LanglandsStatement.schemeDeRham X))) (sheafClass (universalBundle L)) := by
  obtain ⟨b, hbk, hb⟩ := exists_derivedPointModel hζ p e hv hV hx hxB o
  obtain ⟨M, hM⟩ := exists_isGeneratingLineBundle hζ
  exact ⟨b, hbk, (hb M hM).2.1, fun N hN => ⟨(hb N hN).1, (hb N hN).2.2⟩⟩

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
