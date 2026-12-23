import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreSign
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.InvolutionColimit
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.RestrictedKernel

/-!
# Colimits of crystals negated by an involution

Crystals on which an involution of the points acts by minus one are closed under small colimits, and
pullback of them preserves these.

## Main results

* `SatakeTheory.preservesSmallColimits_negatedSheaves_ι`
* `SatakeTheory.preservesSmallColimits_negatedPullback`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry InfinityCat LanglandsStatement SSet

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {A B : ClassicalPrestack k}

/-- Crystals negated by an involution contain the colimits of their small diagrams. -/
theorem isClosedUnderSmallColimits_negatedSheaves (β : A.baseCenter) (hβ : β * β = 1) :
    IsClosedUnderSmallColimits.{u} (Prestack.QCoh A.deRham : SSet.{u + 1})
      {F | ∀ e ∈ automorphismLoops β.1.app, Prestack.IsNegatedBy A.deRham F e} := by
  intro K _ p c hp hc
  have hS := Prestack.isStableCategory_qcoh A.deRham
  have := hS.quasicategory
  let _ := hoPreadditive hS
  refine (ClassicalPrestack.hoCentre_app_eq_neg_iff A β hβ _).1
    (MonoidAction.edgeHoClass_actEdge_eq_neg_of_isColimitCocone.{u, u + 1} _
      A.lift_basePoint_centreAction hS (Prestack.isCocomplete_qcoh A.deRham)
      (Prestack.isIso_id_add_id A.deRham) β hβ (isColimitCocone_of_sset hc) fun j => ?_)
  rw [ι₀_coconeCylinder]
  exact (ClassicalPrestack.hoCentre_app_eq_neg_iff A β hβ _).2 (hp j)

/-- The inclusion of crystals negated by an involution preserves small colimits. -/
theorem preservesSmallColimits_negatedSheaves_ι (β : A.baseCenter) (hβ : β * β = 1) :
    SSet.PreservesSmallColimits.{u}
      (Prestack.negatedSheaves A.deRham (automorphismLoops β.1.app)).ι :=
  have := (Prestack.isStableCategory_qcoh A.deRham).quasicategory
  (isClosedUnderSmallColimits_negatedSheaves β hβ).preservesSmallColimits_ι
    (Prestack.isCocomplete_qcoh A.deRham)

/-- Among all crystals pullback of negated ones is pullback. -/
theorem negatedPullback_ι (F : B.toBasedCategory ⥤ᵇ A.toBasedCategory) {γ : A.baseCenter}
    {δ : B.baseCenter} (h : ∀ P, F.map (δ.1.app P) = γ.1.app (F.obj P)) :
    LocalHecke.negatedPullback F h ≫ (Prestack.negatedSheaves B.deRham _).ι =
      (Prestack.negatedSheaves A.deRham _).ι ≫ ClassicalPrestack.dmodPullback F :=
  Subcomplex.lift_ι _ _

/-- **Pullback of crystals negated by an involution preserves small colimits.** -/
theorem preservesSmallColimits_negatedPullback (F : B.toBasedCategory ⥤ᵇ A.toBasedCategory)
    {γ : A.baseCenter} (hγ : γ * γ = 1) {δ : B.baseCenter}
    (h : ∀ P, F.map (δ.1.app P) = γ.1.app (F.obj P)) :
    SSet.PreservesSmallColimits.{u} (LocalHecke.negatedPullback F h) := by
  have := (Prestack.isStableCategory_qcoh B.deRham).quasicategory
  refine Generation.preservesSmallColimits_of_comp_ι _ _
    (Eq.mpr (congrArg _ (negatedPullback_ι F h)) ?_)
  exact PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_negatedSheaves_ι γ hγ)
    (Prestack.preservesSmallColimits_underlyingPullback_field _)

end SatakeTheory

end
