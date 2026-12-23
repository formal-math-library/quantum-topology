import Canon.Other.Proofs.Lemmas.Manifold.SurfaceHomology.ZeroSurgeryClosed
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Minimal
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.SlabPieces
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Swap

/-!
# Non-separating sheets in zero surgery with a taut slab

In zero surgery on a knot the genus of a non-separating sheet with taut slab is least among those
of the non-separating sheets: one of least genus can be taken crossing it without discs on either,
and then the competitors in the slab compare the Euler characteristics.

## Main results

* `Canon.Sutured.le_of_isTautSlab`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A non-separating sheet of genus at least two with taut slab in zero surgery on a knot has
genus at most that of any non-separating sheet. -/
theorem le_of_isTautSlab {M : ClosedOrientedManifold 3} {K : Knot}
    (hM : IsZeroSurgery K.1.sphereImage M.carrier) {h g : ℕ} (hh : 2 ≤ h) {φ f : M.carrier → ℂ}
    (hφ : IsCircleSheet φ) (hR : IsSurfaceOfType h 0 {x | φ x = 1})
    (hRns : IsConnected {x | φ x = 1}ᶜ) (ht : IsTautSlab φ) (hirr : IsIrreducible M.carrier)
    (hf : IsCircleSheet f) (hQ : IsSurfaceOfType g 0 {x | f x = 1})
    (hQns : IsConnected {x | f x = 1}ᶜ) : h ≤ g := by
  obtain ⟨-, hN, hconn⟩ := hM.closedOrientable
  have hQc : IsConnected {x | f x = 1} := isConnected_iff_connectedSpace.2 hQ.connectedSpace
  have hRc : IsConnected {x | φ x = 1} := isConnected_iff_connectedSpace.2 hR.connectedSpace
  obtain ⟨h', hh', hRχ⟩ := hφ.exists_genus hN hRc
  obtain ⟨rfl, -⟩ := hR.unique hh'
  obtain ⟨u, g', hu, hle, huc, hul, huχ, hp⟩ :=
    exists_crossingTurn_piecesNonpos hM hN (Nat.one_le_of_lt hh) hφ hR hRns hf
      (hf.not_hasLift hQc.nonempty hQns) hQ
  have hs : SlabNonpos φ u := hu.slabNonpos hN hRc (by omega) hRχ ht huc
    (hu.isCircleSheet_turn.isEmpty_homeomorph_sphere hirr hul huc) hp
  obtain ⟨χ, hχ, hχle⟩ := hu.exists_hasEulerChar_le ht hRχ hp hs
  have := hχ.eulerCharacteristic_eq.symm.trans huχ.eulerCharacteristic_eq
  omega

end Canon.Sutured

end
