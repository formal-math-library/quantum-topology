import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Components
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LeTran.TwoBridge

/-!
# Two-bridge knots meet the first conditions of Lê and Tran

A hyperbolic two-bridge knot has a reduced universal character ring at every base point, and with
two components of characters one is the abelian and the other a non-abelian one.

## Main results

* `Canon.Knot.characterConditions_of_isTwoBridge`
-/

namespace Canon.Knot

open CharacterVariety
open UnorientedVirtualTangleDiagram (denominatorClosure rationalTangle)

/-- A hyperbolic two-bridge knot with two components of characters has the abelian and one
non-abelian component, and its character ring is reduced. -/
theorem characterConditions_of_isTwoBridge {K : Knot} (h : K.1.IsTwoBridge)
    (hK : IsHyperbolicKnot K.1.sphereImage)
    (h2 : ∀ x : ↥(K.1.sphereImage)ᶜ,
      (componentIdeals (knotGroup K.1.sphereImage x)).ncard = 2) :
    (∀ x : ↥(K.1.sphereImage)ᶜ,
      HasAbelianAndNonabelianComponent (knotGroup K.1.sphereImage x)) ∧
      ∀ x : ↥(K.1.sphereImage)ᶜ, IsReduced (characterRing (knotGroup K.1.sphereImage x)) := by
  obtain ⟨l, hl⟩ := h
  have hc : 0 < (denominatorClosure (rationalTangle l)).numCrossings :=
    Nat.pos_of_ne_zero fun h0 => not_isUnknot_of_isHyperbolicKnot hK
      (hl.isUnknot_of_numCrossings_le_one (hl.numComponents_eq.trans K.2)
        (h0.le.trans zero_le_one))
  exact ⟨fun x => hasAbelianAndNonabelianComponent_of_represents hl hc x (h2 x),
    fun x => isReduced_characterRing_of_represents hl hc x⟩

end Canon.Knot
