import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.LanglandsTheory.Proofs.PerverseShift
import Canon.Lemmas.LanglandsTheory.Rigidity.MapSpaceSpheres
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalEquivalence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Mapping spaces of crystals with values in one degree

On a smooth separated scheme of finite type there are no maps from a crystal without homology below
a degree, at the smooth charts, to one without homology from that degree on.  So the mapping spaces
between crystals with homology in one degree are discrete.

## Main results

* `SatakeTheory.subsingleton_hom_of_chartsVanish`: maps into lower degrees.
* `SatakeTheory.exists_filler_mapSpace_of_chartsVanish`: the mapping spaces are discrete.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint

noncomputable section

namespace SatakeTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]

/-- A suspension of crystals raises the degrees of vanishing at the smooth charts by one. -/
theorem chartsVanish_iff_of_isSuspension {X : Over (Spec (CommRingCat.of k))}
    {F G : (QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌} (h : InfinityCat.IsSuspension _ F G)
    (n : ℤ) : ChartsVanish G n ↔ ChartsVanish F (n - 1) := by
  refine forall_congr' fun c => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  let y := dgPoint ((ofReductionPoint X).obj c)
  exact (valueVanishes_iff_evaluation _ G y n).symm.trans
    ((valueVanishes_iff_of_isSuspension _ h y n).trans (valueVanishes_iff_evaluation _ F y (n - 1)))

variable (X : (smoothSeparatedFiniteType k).FullSubcategory)
  {F G : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌} {d : ℤ}

/-- **There are no maps of crystals into lower degrees.** -/
theorem subsingleton_hom_of_chartsVanish (hF : ∀ n < d, ChartsVanish F n)
    (hG : ∀ n, d ≤ n → ChartsVanish G n) : Subsingleton (hoObj F ⟶ hoObj G) := by
  let := HasDerivedCategory.standard (DModule X.obj)
  obtain ⟨L, hloc, hL⟩ := exists_crystalLocalisation X (isEquivalence_toAnimated k)
  obtain ⟨c, hc, -, hv⟩ := exists_dModuleComplex_localisation X hloc hL
  obtain ⟨E, hE, -, hEv⟩ := exists_crystalEquivalence X hc hv
  let K := E.objPreimage (hoObj F)
  let M := E.objPreimage (hoObj G)
  have hK : DerivedCategory.IsLE K (-d) := (DerivedCategory.isLE_iff _ _).2 fun i hi => by
    have h := (hEv K F (E.objObjPreimageIso _) (-i)).1 (hF _ (by omega))
    rwa [neg_neg] at h
  have hM : DerivedCategory.IsGE M (-d + 1) := (DerivedCategory.isGE_iff _ _).2 fun i hi => by
    have h := (hEv M G (E.objObjPreimageIso _) (-i)).1 (hG _ (by omega))
    rwa [neg_neg] at h
  have h₀ : Subsingleton (K ⟶ M) := ⟨fun f g =>
    (DerivedCategory.TStructure.t.zero f (-d) (-d + 1) (by omega)).trans
      (DerivedCategory.TStructure.t.zero g (-d) (-d + 1) (by omega)).symm⟩
  exact (((E.objObjPreimageIso (hoObj F)).homCongr (E.objObjPreimageIso (hoObj G))).symm.trans
    (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.symm).subsingleton

/-- **Mapping spaces from a crystal without homology below `d` to one without homology above `d` are
discrete.** -/
theorem exists_filler_mapSpace_of_chartsVanish (hF : ∀ n < d, ChartsVanish F n)
    (hG : ∀ n, d < n → ChartsVanish G n) (n : ℕ)
    (β : (∂Δ[n + 2] : SSet.{u + 1}) ⟶
      (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}).mapSpace F G) :
    ∃ σ : Δ[n + 2] ⟶ (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}).mapSpace F G,
      ∂Δ[n + 2].ι ≫ σ = β := by
  have hC := isStableCategory_qcoh (schemePrestack X.obj).deRham
  obtain ⟨w, hw⟩ := exists_isSuspension_to hC G
  refine exists_filler_mapSpace_of_loop hC hw (fun m => arrowsFill_of_orthogonal
    (N := {G | ∀ n, d ≤ n → ChartsVanish G n}) hC (fun y hy w hw n hn => ?_)
    (exists_isSuspension_to hC) (fun y hy => subsingleton_hom_of_chartsVanish X hF hy) ?_ m) n β
  · have h := (chartsVanish_iff_of_isSuspension hw (n + 1)).1 (hy _ (by omega))
    rwa [add_sub_cancel_right] at h
  · intro n hn
    have h := (chartsVanish_iff_of_isSuspension hw (n + 1)).1 (hG _ (by omega))
    rwa [add_sub_cancel_right] at h

end SatakeTheory

end
