import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.StepClasses
import Canon.Lemmas.MainEquivalence.Isogeny.AutomorphicPullback
import Canon.Lemmas.MainEquivalence.Isogeny.GrassmannianMap

/-!
# Crystals on the Grassmannian along an isogeny

A crystal on the local Hecke space of a group pulls back along an isogeny and restricts to the
Beilinson–Drinfeld Grassmannian. The order of these two operations does not matter.

## Main results

* `MainEquivalence.toHeckeSpace_automorphicMap`: the maps of the spaces commute.
* `MainEquivalence.grassmannianRestriction_localHeckePullback`: so do restriction and pullback.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial AlgebraicGeometry HopfAlgebra LanglandsStatement
  DerivedGeometry
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] {φ : H₂ →ₐc[k] H₁}
  (hφ : DetTransfer.{u, u + 1} φ) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hH₂ : IsReductive k H₂) (n : ℕ)

/-- The Grassmannians map to the local Hecke spaces along an isogeny. -/
theorem toHeckeSpace_automorphicMap :
    RootedGrassmannianPoint.toHeckeSpace k H₁ X n ≫ automorphicMap hφ X =
      Prestack.Hom.points (deRhamMap (grassmannianMap hφ n hH₂)) ≫
        RootedGrassmannianPoint.toHeckeSpace k H₂ X n := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((_ ≫= pullback.lift_fst _ _ _).trans
      ((pullback.lift_fst _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (_ ≫= pullback.lift_fst _ _ _)).symm)))
    rfl
  · refine (Category.assoc _ _ _).trans ((_ ≫= pullback.lift_snd _ _ _).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans (_ ≫= pullback.lift_snd _ _ _)).symm))))
    rfl

/-- **Restriction to the Grassmannian commutes with pullback along an isogeny.** -/
theorem grassmannianRestriction_localHeckePullback (M : (localHeckeSheaves k H₂ X) _⦋0⦌)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))) :
    grassmannianRestriction ((localHeckePullback hφ X).app _ M) hM =
      (ClassicalPrestack.dmodPullback (grassmannianMap hφ n hH₂)).app _
        (grassmannianRestriction M hM) := by
  obtain ⟨σ, s, hs⟩ := M
  obtain rfl : σ = _ := hM
  refine LanglandsTheory.HeckeAction.sheaf_ext (Eq.trans ?_
    (LanglandsTheory.HeckeAction.sectionMap_underlyingPullback _ _).symm)
  refine ((Equiv.symm_apply_eq _).2 rfl : _ = grassmannianParts k H₁ X n ≫ _ ≫ s).trans
    (Eq.trans ?_ (_ ≫= ((Equiv.symm_apply_eq _).2 rfl :
      _ = grassmannianParts k H₂ X n ≫ s)).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) ?_).trans (Category.assoc _ _ _))
  refine pullback.hom_ext (((Category.assoc _ _ _).trans (_ ≫= pullback.lift_fst _ _ _)).trans
    ((pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
      ((_ ≫= pullback.lift_fst _ _ _).trans (SSet.comp_const _ _))).symm))
    (((Category.assoc _ _ _).trans ((_ ≫= pullback.lift_snd _ _ _).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _))))).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans (_ ≫= pullback.lift_snd _ _ _)).symm))
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((_ ≫= pullback.lift_fst _ _ _).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans (_ ≫= pullback.lift_fst _ _ _)).symm))))
    exact (Category.assoc _ _ _).trans (_ ≫= (Category.assoc _ _ _).trans
      (_ ≫= toHeckeSpace_automorphicMap hφ hH₂ n))
  · exact (Category.assoc _ _ _).trans ((_ ≫= pullback.lift_snd _ _ _).trans
      ((pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
        ((_ ≫= pullback.lift_snd _ _ _).trans (Prestack.dgPointsMap_algebra _))).symm))

end MainEquivalence

end
