import Canon.Lemmas.InfinityCat.Proofs.StableGeneration
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PrestackWindow

/-!
# Shifts of negated crystals

The suspension of a crystal is a colimit of the crystal and zero crystals, so an involution of the
points negates the positive shifts of the crystals that it negates.

## Main results

* `SatakeTheory.negatedCrystals_of_isShift`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k} {β : P.baseCenter}
  (hβ : β * β = 1) [Quasicategory (Prestack.QCoh P.deRham : SSet.{u + 1})]
  {x y : (Prestack.QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}

attribute [local instance] preadditiveCrystals

include hβ

/-- **Suspensions of negated crystals are negated.** -/
theorem negatedCrystals_of_isSuspension (h : InfinityCat.IsSuspension _ x y)
    (hx : negatedCrystals (P.hoCentre β) (hoObj x)) :
    negatedCrystals (P.hoCentre β) (hoObj y) := by
  have hS := Prestack.isStableCategory_qcoh P.deRham
  have hzero {v : (Prestack.QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (hv : IsZeroVertex _ v) :
      negatedCrystals (P.hoCentre β) (hoObj v) := by
    have := subsingleton_hom_of_isHomInitial hv.1 v
    exact Subsingleton.elim (α := (hoObj v : HoCrystals P) ⟶ hoObj v) _ _
  obtain ⟨F, hF, rfl, rfl⟩ := h
  obtain ⟨⟨h₁, hsq⟩, h₂⟩ := (mem_suspensionDiagrams_iff F).1 hF
  exact StableGeneration.prop_of_isPushoutSquare.{u, u + 1}
    (P := fun v => negatedCrystals (P.hoCentre β) (hoObj v))
    (fun _ _ _ _ hh hk => MonoidAction.edgeHoClass_actEdge_eq_neg_of_isColimitCocone.{u, u + 1} _
      P.lift_basePoint_centreAction hS (Prestack.isCocomplete_qcoh P.deRham)
      (Prestack.isIso_id_add_id P.deRham) β hβ hh hk) hsq hx (hzero h₂) (hzero h₁)

/-- **Positive shifts of negated crystals are negated.** -/
theorem negatedCrystals_of_isShift {n : ℕ}
    (h : IsShift (Prestack.QCoh P.deRham : SSet.{u + 1}) n x y)
    (hx : negatedCrystals (P.hoCentre β) (hoObj x)) :
    negatedCrystals (P.hoCentre β) (hoObj y) := by
  change IsIteratedSuspension _ n x y at h
  induction n generalizing x with
  | zero => exact (negatedCrystals _).prop_of_iso h.some hx
  | succ n ih =>
    obtain ⟨z, hz, h⟩ := h
    exact ih (negatedCrystals_of_isSuspension hβ hz hx) h

end SatakeTheory

end
