import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.HeckeTwistRestricts

/-!
# Negated crystals along equivalences of prestacks

Let a morphism of prestacks in groupoids be an equivalence over reduced algebras and take an
involution of the points of its source to one of the points of its target.  A crystal on the target
is negated by the latter exactly when its pullback is negated by the former.

## Main results

* `SatakeTheory.ModuleFibre.isNegationEdge_comp_iff`
* `SatakeTheory.ModuleFibre.isNegatedBy_dmodPullback_iff`,
  `SatakeTheory.ModuleFibre.isNegatedBy_underlyingPullback_iff`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement LanglandsSpectral SSet
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

namespace SatakeTheory.ModuleFibre

/-- Negation of the values along a map of points at a loop is negation at its image. -/
theorem isNegationEdge_comp_iff {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}
    {P : SSet.{u + 1}} {b : P ⟶ DGAlgebra k} (j : P ⟶ Prestack.dgPoints Z)
    (hj : j ≫ Prestack.dgPoints.algebra Z = b) (N : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (e : P _⦋1⦌) :
    Prestack.IsNegationEdge (b.app _ (P.δ 1 e)) ((j ≫ Prestack.sectionMap Z N).app _ (P.δ 1 e))
        ((j ≫ Prestack.sectionMap Z N).app _ e) ↔ Prestack.IsNegatedBy Z N (j.app _ e) := by
  subst hj
  rw [Prestack.IsNegatedBy, ← δ_naturality_apply j 1 e]
  rfl

variable {k : Type u} [Field k] [CharZero k] {A B : ClassicalPrestack k}
  {F : A.toBasedCategory ⥤ᵇ B.toBasedCategory}

/-- A crystal is negated by an involution exactly when its pullback is, where pullback of crystals
is an equivalence. -/
theorem isNegatedBy_dmodPullback_iff
    (hF : InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback F))
    (β : A.baseCenter) (γ : B.baseCenter) (hβ : β * β = 1) (hγ : γ * γ = 1)
    (h : ∀ P, F.map (β.1.app P) = γ.1.app (F.obj P))
    (N : (Prestack.QCoh B.deRham : SSet.{u + 1}) _⦋0⦌) :
    (∀ e ∈ automorphismLoops β.1.app, Prestack.IsNegatedBy A.deRham
        ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap F)).app _ N) e) ↔
      ∀ e ∈ automorphismLoops γ.1.app, Prestack.IsNegatedBy B.deRham N e := by
  have hA := Prestack.isStableCategory_qcoh A.deRham
  have hB := Prestack.isStableCategory_qcoh B.deRham
  have := hA.quasicategory
  have := hB.quasicategory
  let _ := hoPreadditive hA
  let _ := hoPreadditive hB
  let Φ := (hoFunctor.map (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap F))).toFunctor
  have : Φ.Additive := additive_hoFunctor_map.{u} hB hA (Prestack.isCocomplete_qcoh B.deRham)
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  have : Φ.IsEquivalence := isEquivalence_hoFunctor_map hF
  have key := hoFunctor_map_edgeHoClass _ _ _ (underlyingPullback_actEdge F β γ h N)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at key
  refine (ClassicalPrestack.hoCentre_app_eq_neg_iff A β hβ _).symm.trans
    (Iff.trans ?_ (ClassicalPrestack.hoCentre_app_eq_neg_iff B γ hγ N))
  rw [← key]
  refine ⟨fun e => Φ.map_injective (e.trans ?_), fun e => ?_⟩
  · rw [Φ.map_neg, Φ.map_id]
    rfl
  · rw [e]
    exact (Φ.map_neg).trans (congrArg Neg.neg (Φ.map_id _))

/-- **A crystal is negated by an involution exactly when its pullback is.** -/
theorem isNegatedBy_underlyingPullback_iff
    (hF : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F R)).IsEquivalence)
    (β : A.baseCenter) (γ : B.baseCenter) (hβ : β * β = 1) (hγ : γ * γ = 1)
    (h : ∀ P, F.map (β.1.app P) = γ.1.app (F.obj P))
    (N : (Prestack.QCoh B.deRham : SSet.{u + 1}) _⦋0⦌) :
    (∀ e ∈ automorphismLoops β.1.app, Prestack.IsNegatedBy A.deRham
        ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap F)).app _ N) e) ↔
      ∀ e ∈ automorphismLoops γ.1.app, Prestack.IsNegatedBy B.deRham N e := by
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_moduleFamily (k := k)
  exact isNegatedBy_dmodPullback_iff (ClassicalPrestack.isEquivalence_pullback_deRhamMap F hF)
    β γ hβ hγ h N

end SatakeTheory.ModuleFibre

end
