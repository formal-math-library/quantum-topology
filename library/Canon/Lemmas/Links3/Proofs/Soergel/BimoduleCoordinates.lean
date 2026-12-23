/-
The coordinates of a Soergel bimodule over its right factor.
-/
import Canon.Lemmas.Soergel.TwoStrandTower
import Canon.Published3.Soergel.BottSamelsonSplitting

/-!
# Coordinates of the bimodule `B_i`

The proofs about the homology of the torus links with two strands write an element of `B_i` by its
coordinates in the basis `1 ⊗ 1`, `x_i ⊗ 1` over the right factor. This is the inverse of the
splitting of `B_i` as a right module.

## Main results

* `Published3.Links.BimoduleCoordinates.soergelBfunEquiv_eq`
-/

namespace Published3.Links.BimoduleCoordinates

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- **The coordinates of `B_i` are the inverse of its splitting** as a graded right module. -/
theorem soergelBfunEquiv_eq :
    ⇑(_root_.Soergel.soergelBfunEquiv k n i) = (Soergel.rightSplitting k n i).1.symm := by
  refine funext fun t => ((Soergel.rightSplitting k n i).1.eq_symm_apply).2 ?_
  exact (_root_.Soergel.soergelBfunEquiv k n i).symm_apply_apply t

end Published3.Links.BimoduleCoordinates
