import Canon.Lemmas.InfinityCat.ElementsMapExt
import Canon.Lemmas.InfinityCat.EquivalentOverSelf
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CoordinateFamily
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CoordinateSheaves
import Canon.Lemmas.MainEquivalence.TensorLinear.Proofs.TensoredPullback
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationClass

/-!
# Pullback to chains with a point of affine space, tensored with a sheaf

Let the chains of Hecke actions of one group with a point of affine space map to the chains of
another group, over the operations and the algebras.  Pullback of sheaves along this map, followed
by the tensor product with a sheaf on affine space at the module, is a map of families over the
operators.  It is the pullback on colours and `F ↦ q^*F ⊗ ε` on bundles, it preserves small
colimits, and `q^*F ⊗ ε` is half-twisted if `q^*F` is.

## Main results

* `MainEquivalence.exists_coordinateTensor`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory CartesianMonoidalCategory ClassicalLanglands SSet
  LanglandsTheory LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)
open SatakeTheory.MainEquivalence (comp_app_eq_σ prodFst prodSnd exists_tensoredPullback
  modulePosition)

noncomputable section

namespace MainEquivalence

/-- The colours are not the module. -/
theorem algebraEmbedding_ne_modulePosition (X : HeckeActionOperad.{u})
    (i : Fin (FactorisationOperad.toFinPtd.obj (HeckeActionOperad.algebraPart.obj X)).card) :
    HeckeActionOperad.algebraEmbedding.toFun X i ≠ modulePosition X := fun h => by
  have h₁ : (i : ℕ) = X.points.index.card + X.scalars.card := congrArg Fin.val h
  have h₂ : (i : ℕ) < X.points.index.card := i.2
  omega

/-- An edge of elements over a constant edge is constant. -/
theorem elements_eq_σ {C : Type (u + 1)} [Category.{u} C] {F : C ⥤ Type u}
    {x : (nerve F.Elements : SSet.{u + 1}) _⦋1⦌}
    (hx : (nerveMap (CategoryOfElements.π F)).app _ x = (nerve C).σ 0 ((nerve C).δ 1
      ((nerveMap (CategoryOfElements.π F)).app _ x))) :
    x = (nerve F.Elements).σ 0 ((nerve F.Elements).δ 1 x) :=
  composableArrows_elements_ext F rfl hx

/-- **The points of a prestack in sets are constant** along edges that are constant on the
algebras. -/
theorem app_eq_σ_of_algebra {k : Type u} [Field k] {K : SSet.{u + 1}}
    {F : CommAlgCat.{u} k ⥤ Type u}
    (f : K ⟶ Prestack.dgPoints (ClassicalPrestack.ofFunctor F).deRham) {e : K _⦋1⦌}
    (he : (f ≫ Prestack.dgPoints.algebra _).app _ e =
      (DGAlgebra k).σ 0 ((f ≫ Prestack.dgPoints.algebra _).app _ (K.δ 1 e))) :
    f.app _ e = (Prestack.dgPoints (ClassicalPrestack.ofFunctor F).deRham : SSet.{u + 1}).σ 0
      (f.app _ (K.δ 1 e)) := by
  let Y := ClassicalPrestack.ofFunctor F
  let D : SSet.{u + 1} := Prestack.dgPoints Y.deRham
  let c : D ⟶ Y.points := ClassicalPrestack.classicalPoints Y
  let a : D ⟶ DGAlgebra k := Prestack.dgPoints.algebra Y.deRham
  have hP := ClassicalPrestack.isPullback_classicalPoints Y
  have ha : a.app _ (f.app _ e) = a.app _ (D.σ 0 (f.app _ (K.δ 1 e))) :=
    he.trans (SSet.σ_naturality_apply a 0 _).symm
  have key {B : SSet.{u + 1}} (g : K ⟶ B) : B.σ 0 (g.app _ (K.δ 1 e)) = B.σ 0 (B.δ 1 (g.app _ e)) :=
    congrArg (B.σ 0) (SSet.δ_naturality_apply g 1 e)
  let N : SSet.{u + 1} := nerve (CommAlgCat.{u} k)
  let p : Y.points ⟶ N := Y.pointsProjection
  let r : DGAlgebra k ⟶ N := ClosedSupport.dgReducedPiZero k
  have hw : (f ≫ c) ≫ p = (f ≫ a) ≫ r :=
    (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hP.w).trans (Category.assoc _ _ _).symm)
  have h₁ := comp_app_eq_σ r he
  rw [← hw] at h₁
  have h₂ : (f ≫ c).app _ e = Y.points.σ 0 (Y.points.δ 1 ((f ≫ c).app _ e)) :=
    elements_eq_σ (h₁.trans (key _))
  have hc : c.app _ (f.app _ e) = c.app _ (D.σ 0 (f.app _ (K.δ 1 e))) :=
    h₂.trans ((key (f ≫ c)).symm.trans (SSet.σ_naturality_apply c 0 _).symm)
  refine SSet.yonedaEquiv.symm.injective (hP.hom_ext ?_ ?_)
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm hc).trans
      (SSet.yonedaEquiv_symm_comp _ _).symm)
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm ha).trans
      (SSet.yonedaEquiv_symm_comp _ _).symm)

variable {k H H₀ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H₀] [HopfAlgebra k H₀]
  [Algebra.FiniteType k H₀] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {L₀ : StackLine (bunStack X (hopfGroup k H₀))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ₀ : RatioFamily.{u, u + 1} L₀}
  {hχ₀ : IsDetRatio χ₀} {n : ℕ} {F : CommAlgCat.{u} k ⥤ Type u}
  (α : affineCoordinates k n ≅ F ⋙ uliftFunctor.{u + 1})
  (ε : (Prestack.QCoh (ClassicalPrestack.ofFunctor F).deRham : SSet.{u + 1}) _⦋0⦌)
  (b : (globalCoordinateSpace χ hχ n).left ⟶ (globalAutomorphicPoints χ₀ hχ₀).left)
  (hβ : b ≫ globalAutomorphicPoints.toAlgebras χ₀ hχ₀ =
    (globalCoordinateSpace χ hχ n).hom ≫ globalAutomorphicPoints.toAlgebras χ hχ)
  (hω : dgPointsOverMap b hβ ≫ globalOperations χ₀ hχ₀ =
    globalDatumOperations (globalCoordinateSpace χ hχ n).hom)

include hH

/-- **Pullback to chains with coordinates and tensor product with a sheaf on affine space.** -/
theorem exists_coordinateTensor :
    let q := correspondenceFamily.pullback (moduleFamilyProj k) (dgPointsOverMap b hβ) hω
      (pullback.lift_snd _ _ _)
    ∃ (t : globalHeckeSheaves χ₀ hχ₀ ⟶ globalDatumSheaves (globalCoordinateSpace χ hχ n).hom)
      (ht : t ≫ globalDatumSheaves.proj _ = correspondenceFamily.proj _ _ _),
      t ≫ globalDatumSheaves.keepColours (keptCoordinates χ hχ n) (keptCoordinates_hom χ hχ n) =
        q ≫ globalDatumSheaves.keepColours _ (keptCoordinates_hom χ hχ n) ∧
      (∀ e, IsUniversalEdge (globalDatumOperations _) (globalDatumAlgebras _) (moduleFamilyProj k)
          (q.app _ e) →
        IsCoCartesianEdge (globalDatumSheaves.proj _) (t.app _ e)) ∧
      (∀ {Y : SSet.{u + 1}} {P : Y ⟶ fibre (correspondenceFamily.proj (globalOperations χ₀ hχ₀)
          (pullback.snd _ _) (moduleFamilyProj k))
            (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0))}
        {Q T : Y ⟶ Prestack.QCoh ((squareRootGerbe L).prod (.ofFunctor F)).deRham},
        AreNaturallyEquivalent (P ≫ fibreMap q (correspondenceFamily.pullback_proj _ _ _ _) _)
          (Q ≫ coordinateSheaves χ hχ α) →
        IsTensorWith ((dmodPullback (prodSnd (squareRootGerbe L) (.ofFunctor F))).app _ ε) Q T →
        AreNaturallyEquivalent (P ≫ fibreMap t ht _) (T ≫ coordinateSheaves χ hχ α)) ∧
      (InnerFibration (correspondenceFamily.proj (globalOperations χ₀ hχ₀) (pullback.snd _ _)
          (moduleFamilyProj k)) → ∀ s, SSet.PreservesSmallColimits.{u} (fibreMap t ht s)) ∧
      ∀ x, IsHalfTwistedDatum (globalCoordinateSpace χ hχ n).hom (q.app _ x) →
        IsHalfTwistedDatum (globalCoordinateSpace χ hχ n).hom (t.app _ x) := by
  intro q
  let g := (globalCoordinateSpace χ hχ n).hom
  have hg := isAlgebraDatum_globalCoordinateSpace χ hχ n
  have hα : coordinateDgPoint χ hχ α ≫ Prestack.dgPoints.algebra _ = globalDatumAlgebras g :=
    IsPullback.lift_snd _ _ _ _
  obtain ⟨t, ht, hc, hm, hu, hs, hn⟩ := exists_tensoredPullback (dgPointsOverMap b hβ) hω
    (pullback.lift_snd _ _ _) hα (sectionMap_proj ε) fun e =>
      Prestack.isCoCartesianEdge_sectionMap ε _
  refine ⟨t, ht, ?_, fun e he => ?_, fun {Y P Q T} hQ hT => ?_,
    fun h => hs h (hg.isCoCartesianFibration hH).1, fun x hx => ?_⟩
  · exact hc HeckeActionOperad.algebraEmbedding algebraEmbedding_ne_modulePosition
      (keptDatumDgPoints _ (keptCoordinates_hom χ hχ n)) (keptDatumDgPoints_operations _ _)
        (pullback.lift_snd _ _ _)
  · exact hg.isCoCartesianEdge_of_isUniversalEdge hH (hu (leftFibrations_dgLift
      (hg.leftFibrations_lift hH)) (hg.exists_keepsProjection hH e.1) he)
  · have hp := isCoCartesianFibration_moduleFamilyProj k
    have := hp.1
    refine hm (hg.isCoCartesianFibration hH).1 eq_bunPosition.{u}
      (coordinateIdentityPoint_algebra χ hχ α) ?_ hQ hT
    refine (congrArg (AreNaturallyEquivalentOver _ _) ?_).mpr 
      (PointDModules.areNaturallyEquivalentOver_self _ _)
    exact (congrArg (coordinateIdentityPoint χ hχ α ≫ ·) (sectionMap_pullback (deRhamMap
      (prodSnd (squareRootGerbe L) (.ofFunctor F))) ε)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (coordinateIdentityPoint_snd χ hχ α)).trans (Category.assoc _ _ _)))
  · have hg' : dgPointsOverMap g rfl ≫ pullback.snd _ _ = globalDatumAlgebras g :=
      pullback.lift_snd _ _ _
    refine hn (N := {e | IsGlobalNegationLoop χ hχ ((dgPointsOverMap g rfl).app _ e)})
      (fun e he => app_eq_σ_of_algebra _ ?_) x hx
    rw [hα, ← hg']
    exact he.2.1.trans (congrArg ((DGAlgebra k).σ 0)
      (SSet.δ_naturality_apply (dgPointsOverMap g rfl ≫ pullback.snd _ _) 1 e).symm)

end MainEquivalence
