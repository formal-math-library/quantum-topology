/-
Terms of the linearised monopole equations, read backwards, which gauge transformations carry along.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PathTurns

/-!
# Gauge transforms of opposite terms

The linearised monopole equations on a cylinder, read backwards, have terms of order zero relative
to a given one. Gauge transformations of the slice carry these terms to each other. Here this is a
relation between two terms, and it is compatible with products and inverses of gauge
transformations.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.CarriesOpposite`: a gauge transformation carries a term
  of opposite operators to another one.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.carriesOpposite_iff`: this is the action on the terms of
  the operators.
* `FurtherProofs.MonopoleKnot.SliceDatum.CarriesOpposite.comp`,
  `FurtherProofs.MonopoleKnot.SliceDatum.CarriesOpposite.inv`: **products and inverses.**
-/

open FarTopology.InstantonClosed.Cylinder (completionCongr)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- The gauge transformation `u` carries the term `b` of opposite operators to `b'`. The terms are
relative to `β`. -/
def CarriesOpposite {D : SliceDatum} (β : D.ZeroTerm) (u : D.turns) (b b' : D.ZeroTerm) : Prop :=
  turnValues u ∘L b = (turnTerm u β - β) ∘L turnValues u + b' ∘L turnValues u

variable {D : SliceDatum} {β b b' b'' : D.ZeroTerm} {u u' : D.turns}

/-- In terms of the action on the terms of the operators themselves. -/
theorem carriesOpposite_iff : CarriesOpposite β u b b' ↔ turnTerm u (β - b) = β - b' := by
  have h1 : turnValues u ∘L b = (turnTerm u β - turnTerm u (β - b)) ∘L turnValues u :=
    ContinuousLinearMap.ext fun x => by
      have h := (carriesTerm_turnTerm u β).sub_apply (carriesTerm_turnTerm u (β - b)) x
      rw [sub_sub_cancel] at h
      exact h.symm
  have h2 {p q : D.ZeroTerm} (h : p ∘L turnValues u = q ∘L turnValues u) : p = q :=
    ContinuousLinearMap.ext fun x => by
      obtain ⟨x, rfl⟩ := (completionCongr (D.turnSection u)).surjective x
      exact DFunLike.congr_fun h x
  rw [CarriesOpposite, h1, ← ContinuousLinearMap.add_comp, sub_add]
  exact ⟨fun h => sub_right_injective (h2 h), fun h => by rw [h]⟩

namespace CarriesOpposite

/-- The image is determined. -/
theorem eq (h : CarriesOpposite β u b b') (h' : CarriesOpposite β u b b'') : b' = b'' :=
  sub_right_injective ((carriesOpposite_iff.1 h).symm.trans (carriesOpposite_iff.1 h'))

/-- **Products** of gauge transformations. -/
theorem comp (h : CarriesOpposite β u b b') (h' : CarriesOpposite β u' b' b'') :
    CarriesOpposite β (u' * u) b b'' :=
  carriesOpposite_iff.2 <| (carriedTerm_mul _ u' u (β - b)).trans <|
    (congrArg (turnTerm u') (carriesOpposite_iff.1 h)).trans (carriesOpposite_iff.1 h')

/-- **Inverses** of gauge transformations. -/
theorem inv (h : CarriesOpposite β u b b') : CarriesOpposite β u⁻¹ b' b :=
  carriesOpposite_iff.2 <| (congrArg (turnTerm u⁻¹) (carriesOpposite_iff.1 h)).symm.trans <|
    (carriedTerm_mul _ u⁻¹ u (β - b)).symm.trans <| by
      rw [inv_mul_cancel]
      exact carriedTerm_one _ (β - b)

end CarriesOpposite

end FurtherProofs.MonopoleKnot.SliceDatum
