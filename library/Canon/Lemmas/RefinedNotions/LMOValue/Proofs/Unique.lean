/-
The invariant of Le, Murakami and Ohtsuki is defined: one series for every 3-manifold.
-/
import Canon.Lemmas.Links2.Proofs.LMO.Invariant

/-!
# The LMO invariant is an invariant

`LMO.IsValue M z` says that `z` is the series computed from some framed link that presents `M` by
surgery.  Every connected closed oriented 3-manifold is presented by a framed link (Lickorish and
Wallace), and all links that present it give the same series (Le, Murakami and Ohtsuki).

## Main result

* `RefinedNotions.existsUnique_isLMOValue`: a connected closed oriented 3-manifold has one value.
-/

open Jacobi Published2.Links.LMO

namespace RefinedNotions

/-- **The invariant `Z^LMO(M)` of a connected closed oriented 3-manifold** exists and does not
depend on the framed link from which it is computed. -/
theorem existsUnique_isLMOValue (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃! z : Space.Completed ℂ, LMO.IsValue M z := by
  have : ConnectedSpace M.toOther.carrier := ‹ConnectedSpace M.carrier›
  obtain ⟨F, hF⟩ := M.toOther.exists_isSurgeryPresentation_of_connected
  obtain ⟨z, hz⟩ := Canon.ClosedOrientedManifold.exists_isLMOInvariant hF
  refine ⟨series z, (isValue_iff M _).2 ⟨z, hz, rfl⟩, ?_⟩
  rintro _ ⟨k, L, hL, hM, rfl⟩
  exact (LMO.baseChange_ofTrivalentParts_eq_omegaSeries
    (@LMO.isIotaValue_iotaClass_modifiedIntegral) M hz hL hM).symm

end RefinedNotions
