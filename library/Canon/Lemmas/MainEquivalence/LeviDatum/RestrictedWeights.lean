import Canon.Lemmas.LanglandsSpectral.LS.GroupRestriction
import Canon.Lemmas.MainEquivalence.HighestParts.Twists
import Canon.MainEquivalence.ParabolicLevel

/-!
# The weights of restrictions to an attractor

A representation of the fixed points of a one-parameter group restricts to the attractor along the
contraction.  The restriction has the same weights.

## Main results

* `MainEquivalence.IsLeviDatum.hasWeightsLE_restrictRep`
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral PositiveGradedBialgebra SatakeTheory.Parabolic

namespace MainEquivalence

/-- A representation of one weight of the fixed points has no greater weight on the attractor. -/
theorem IsLeviDatum.hasWeightsLE_restrictRep {k H B Λ : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup Λ] [CommRing B] [HopfAlgebra k B]
    {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ} {ι : ParabolicFunctions φ l →ₐc[k] B}
    {ρ : B →ₐc[k] ParabolicFunctions φ l} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}
    (hD : IsLeviDatum φ l
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction φ) l)) ι ρ ζ)
    {w : ℤ} {V : FDComod.{u, u} k B} (hV : HasWeight ζ w V) :
    HasWeightsLE (parabolicCocharacter φ l) w (restrictRep ρ V).toComod := by
  have h₁ : ζ.comp ι = parabolicCocharacter φ l :=
    HighestPart.comp_eq_parabolicCocharacter hD fun _ => rfl
  have h₂ : (parabolicCocharacter φ l).comp ρ = ζ := by
    rw [← h₁, BialgHom.comp_assoc, hD.comp_eq, BialgHom.comp_id]
  intro n hn (v : V)
  have h := FDComod.act_weightFunctional_eq ζ V (FDComod.mem_weightSpace.2 (hV v)) n
  rw [if_neg hn.ne, FDComod.act_apply] at h
  refine Eq.trans ?_ ((TensorProduct.rid k V).map_eq_zero_iff.1 h)
  rw [← h₂]
  exact (LinearMap.lTensor_comp_apply ..).symm

end MainEquivalence
