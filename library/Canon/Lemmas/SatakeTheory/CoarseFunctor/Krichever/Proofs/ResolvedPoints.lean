import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.SchemeRestriction
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.CanonicalScalars
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.Proofs.FieldPointsEquivalence
import Canon.Lemmas.SatakeTheory.Unique.ResolvedLifts

/-!
# Classical dg points lift classical points

The classical points of the de Rham prestack of a scheme are its points in the reductions of
algebras of finite type, and its classical dg points are the same points over the resolutions of
these algebras.  The comparison of algebras with their resolutions is the only one on `π₀`, as
algebras over an infinite field have no natural endomorphisms, so it joins the two.

## Main result

* `SatakeTheory.CoarseFunctor.isResolvedLift_finiteTypePoints`
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry InfinityCat
open MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry.Prestack LanglandsStatement
open LanglandsTheory (eq_id_of_natural)
open LanglandsTheory.CrystalPoint (finiteTypePoints nerveMap_toPoint_proj ofReductionPoint
  schemePrestack toDeRham toDeRham_proj)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- A map into a pullback through its legs. -/
theorem comp_lift_eq {C : Type*} [Category* C] {P A B D T T' : C} {a : P ⟶ A} {b : P ⟶ B}
    {f : A ⟶ D} {g : B ⟶ D} (sq : IsPullback a b f g) {s : T ⟶ A} {t : T ⟶ B}
    (w : s ≫ f = t ≫ g) {j : T' ⟶ T} {l : T' ⟶ P} (hs : j ≫ s = l ≫ a) (ht : j ≫ t = l ≫ b) :
    j ≫ sq.lift s t w = l :=
  sq.hom_ext (by simpa using hs) (by simpa using ht)

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- Functors isomorphic to the identity of algebras over an infinite field are joined by one
homotopy. -/
theorem eq_nerveHomotopy_of_iso [Infinite k] {P Q : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
    (p : P ≅ 𝟭 _) (q : Q ≅ 𝟭 _)
    (H : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ nerve (CommAlgCat.{u} k))
    (h₀ : ι₀ ≫ H = nerveMap P) (h₁ : ι₁ ≫ H = nerveMap Q) :
    H = nerveHomotopy (p.hom ≫ q.inv) := by
  refine (eq_nerveHomotopy H h₀ h₁).trans (congrArg nerveHomotopy ?_)
  rw [Iso.eq_comp_inv, ← Category.comp_id p.hom, ← Iso.inv_comp_eq]
  ext R : 2
  exact eq_id_of_natural (fun R => (p.inv ≫ homotopyTransformation H h₀ h₁ ≫ q.hom).app R)
    (fun f => ((p.inv ≫ homotopyTransformation H h₀ h₁ ≫ q.hom).naturality f).symm) R

variable (k) in
/-- The comparison of algebras with their resolutions, on reduced components. -/
theorem resolutionHomotopy_reducedPiZero :
    resolutionHomotopy k ≫ animatedAlgebras.reducedPiZero k =
      nerveHomotopy ((discreteReductionIso k).hom ≫ (resolvedReductionIso k).inv) := by
  have : Infinite k := inferInstance
  have h₀ : ι₀ ≫ resolutionHomotopy k ≫ animatedAlgebras.piZero k =
      nerveMap ((AlgebraPresheaf.IsProductPreserving k).lift (animatedAlgebras.componentsPoints k)
        (animatedAlgebras.isProductPreserving_componentsPoints k) ⋙
          AlgebraPresheaf.toAlgebra k) := by
    rw [← Category.assoc, ι₀_resolutionHomotopy, piZero_eq]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ nerveMap (AlgebraPresheaf.toAlgebra k))
        (ofAlgebraFunctor_componentsModel k)).trans rfl)
  have h₁ : ι₁ ≫ resolutionHomotopy k ≫ animatedAlgebras.piZero k =
      nerveMap (resolvedSemifree k ⋙ RanContractible.semifreePiZero k) := by
    rw [← Category.assoc, ι₁_resolutionHomotopy, Category.assoc]
    exact (Category.assoc _ _ _).trans
      (congrArg (nerveMap (resolvedSemifree k) ≫ ·) (RanContractible.ofNerve_piZero k))
  have key := eq_nerveHomotopy_of_iso
    (Functor.isoWhiskerRight (CentralTwistFixtures.componentsLiftIso k)
      (AlgebraPresheaf.toAlgebra k) ≪≫ AlgebraPresheaf.toAlgebraPointsIso k)
    (resolvedPiZeroIso k) _ h₀ h₁
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ nerveMap (CommAlgCat.nilradicalReduction k)) key).trans
      ((nerveHomotopy_whiskerRight _ _).trans ?_))
  exact nerveHomotopy_congr rfl rfl fun R => heq_of_eq
    (((CommAlgCat.nilradicalReduction k).map_comp _ _).trans
      (congrArg₂ (· ≫ ·) (Category.comp_id _).symm (Category.id_comp _).symm))

variable (X : Over (Spec (CommRingCat.of k)))

/-- The two points of the scheme of a classical point are joined along the comparison. -/
def pointComparison :
    toFinitePoints X ⋙ PointedPoints.incl ⋙
        elementsBaseMap (CentralTwistFixtures.discreteReduction k)
          ((Scheme.schemePoints (CommRingCat.of k)).obj X) ⟶
      ReductionPoint.toSchemePoint X where
  app z := CategoryOfElements.homMk _ _
    (((discreteReductionIso k).hom ≫ (resolvedReductionIso k).inv).app z.1.obj)
    ((Functor.map_comp_apply ((Scheme.schemePoints (CommRingCat.of k)).obj X)
        ((discreteReductionIso k).inv.app z.1.obj) _ z.2).symm.trans
      (congrArg (fun f => ((Scheme.schemePoints (CommRingCat.of k)).obj X).map f z.2)
        (NatTrans.congr_app ((discreteReductionIso k).inv_hom_id_assoc
          (resolvedReductionIso k).inv) z.1.obj)))
  naturality _ _ f := CategoryOfElements.ext _ _ _
    (((discreteReductionIso k).hom ≫ (resolvedReductionIso k).inv).naturality f.1.hom)

/-- The comparison of points lies over that of algebras. -/
theorem nerveHomotopy_pointComparison :
    nerveHomotopy (pointComparison X) ≫ (schemePrestack X).pointsProjection =
      (nerveMap (ReductionPoint.forget X) ▷ Δ[1] ≫ resolutionHomotopy k) ≫
        animatedAlgebras.reducedPiZero k := by
  rw [Category.assoc, resolutionHomotopy_reducedPiZero, nerveMap_whiskerRight_nerveHomotopy]
  exact (nerveHomotopy_whiskerRight _ _).trans (nerveHomotopy_congr rfl rfl fun _ => HEq.rfl)

/-- **The classical dg points of the de Rham prestack** lift its classical points. -/
theorem isResolvedLift_finiteTypePoints :
    IsResolvedLift (nerveMap (ReductionPoint.forget X)) (classicalPointsMap X).left
      (finiteTypePoints X) := by
  have sq := isPullback_fibreProduct (schemePrestack X).pointsProjection
    (animatedAlgebras.reducedPiZero k)
  have e : finiteTypePoints X ≫ dgPoints.point _ =
      nerveMap (ofReductionPoint X) ≫ toDeRham (schemePrestack X) :=
    (Category.assoc _ _ _).trans (congrArg (nerveMap _ ≫ ·)
      ((isPullback_dgPoints _).lift_fst _ _ (toDeRham_proj _)))
  refine ⟨?_, sq.lift _ _ (nerveHomotopy_pointComparison X), sq.lift_snd _ _ _,
    comp_lift_eq sq _ ?_ ?_, comp_lift_eq sq _ ?_ ?_⟩
  · exact (Category.assoc _ _ _).trans (congrArg (nerveMap _ ≫ ·)
      ((isPullback_dgPoints _).lift_snd _ _ (toDeRham_proj _)))
  · exact (ι₀_nerveHomotopy _).trans rfl
  · exact (ι₀_comp_assoc _ _).trans (congrArg (nerveMap _ ≫ ·) (ι₀_resolutionHomotopy k))
  · exact (ι₁_nerveHomotopy _).trans ((congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
      (congrArg (nerveMap (ofReductionPoint X) ≫ ·)
        (sq.lift_fst _ _ (nerveMap_toPoint_proj _))))).symm
  · exact ((ι₁_comp_assoc _ _).trans (congrArg (nerveMap _ ≫ ·) (ι₁_resolutionHomotopy k))).trans
      ((congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
        (congrArg (nerveMap (ofReductionPoint X) ≫ ·)
          (sq.lift_snd _ _ (nerveMap_toPoint_proj _))))).symm

end SatakeTheory.CoarseFunctor

end
