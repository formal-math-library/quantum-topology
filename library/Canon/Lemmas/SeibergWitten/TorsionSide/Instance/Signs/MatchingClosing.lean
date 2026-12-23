/-
The signs of meridional closings of exteriors matched from the sphere.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Closings.Signs
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ParityNatural
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.TwistMeridional

/-!
# Meridional closings of matched exteriors

A matching of exteriors from the sphere carries a meridional closing to a meridional closing, so
the two have one parity against a field
and the field carried along.  The product of their signs therefore compares two fields of the
second exterior: the field carried and the chosen one.

## Main results

* `SeibergWitten.TorsionSide.BraidClosure.IsSphereMatching.fieldSign_map_eq`: one sign against
  fields that correspond.
* `SeibergWitten.TorsionSide.BraidClosure.IsSphereMatching.sign_mul_sign`: the product of the
  signs.
* `SeibergWitten.TorsionSide.BraidClosure.meridionalDecoration_isMeridional`: the decorated
  exteriors have meridional closings.
-/

open scoped Manifold ContDiff
open Manifold Knot

noncomputable section

namespace SeibergWitten.TorsionSide.BraidClosure

namespace IsSphereMatching

variable {d d' : Σ x, BraidClosure x} {F : EndMatching (exterior d) (exterior d')}
  (hF : IsSphereMatching F) {κ : (exterior d).Closing} {κ' : (exterior d').Closing}
  (hκ : IsMeridional d.2.tube κ) (hκ' : IsMeridional d'.2.tube κ')
include hF hκ hκ'

/-- **Matched meridional closings have one sign against fields that correspond.** -/
theorem fieldSign_map_eq (Q : (exterior d).OutwardField) :
    κ'.fieldSign (Q.map F) = κ.fieldSign Q := by
  obtain ⟨Φ, hΦo, hincl, hcore⟩ := hF.exists_sphere
  obtain ⟨Ψ, hΨ, hi, ht⟩ := hκ
  obtain ⟨Ψ', hΨ', hi', ht'⟩ := hκ'
  let Φ' : κ.space.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ κ'.space.carrier := (Ψ.trans Φ).trans Ψ'.symm
  have hΦ' : κ.space.orientation.Preserves κ'.space.orientation Φ' :=
    (Orientation.Preserves.diffeomorph_symm hΨ').comp
      (hΦo.comp hΨ (Φ.mdifferentiable (by simp)) (Ψ.mdifferentiable (by simp)))
      (Ψ'.symm.mdifferentiable (by simp)) ((Ψ.trans Φ).mdifferentiable (by simp))
  have happ : ∀ x y, Φ (Ψ x) = Ψ' y → Φ' x = y := fun x y h => by
    show Ψ'.symm (Φ (Ψ x)) = y
    exact (congrArg Ψ'.symm h).trans (Ψ'.symm_apply_apply y)
  have hnum : (exterior d').numEnds = (exterior d).numEnds := by
    simpa using Fintype.card_congr F.ends
  rw [TorusManifold.Closing.fieldSign, TorusManifold.Closing.fieldSign, hnum]
  congr 1
  refine F.closedParity_capField_eq (Φ := Φ') (fun x => happ _ _ ?_) (fun i a => happ _ _ ?_)
    (fun Ψ h X => TorusManifold.closedParity_pushField Ψ h X)
    (fun X X' => TorusManifold.closedParity_eq_of_segment X X') hΦ' Q
  · exact (congrArg Φ (hi x)).trans ((hincl x).symm.trans (hi' _).symm)
  · refine (congrArg Φ (ht _ _)).trans (Eq.trans ?_ (ht' _ _).symm)
    exact ((congrArg Φ (d.2.tube.core _ _)).trans (hcore i _)).trans (d'.2.tube.core _ _).symm

/-- **The product of the signs of matched meridional closings** compares, on the second closing,
the field carried along with the chosen one. -/
theorem sign_mul_sign (hQ : ∃ Q : (exterior d).OutwardField, Q.bound ≤ -1)
    (hQ' : ∃ Q : (exterior d').OutwardField, Q.bound ≤ -1) :
    κ.sign * κ'.sign = κ'.fieldSign (hQ.choose.map F) * κ'.fieldSign hQ'.choose := by
  rw [κ.sign_eq_fieldSign hQ, κ'.sign_eq_fieldSign hQ',
    hF.fieldSign_map_eq hκ hκ']

end IsSphereMatching

/-- The closings of the meridional decoration are meridional. -/
theorem meridionalDecoration_isMeridional
    (glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop)
    (hcentre : ∀ E : TorusManifold, ConnectedSpace E.carrier → ∃ m : E.H, E.IsCentre m)
    (d : Σ x, BraidClosure x) :
    IsMeridional d.2.tube ((meridionalDecoration glueSign hcentre).closing d) :=
  IsMeridional.ofTube d.2.tube

end SeibergWitten.TorsionSide.BraidClosure

end
