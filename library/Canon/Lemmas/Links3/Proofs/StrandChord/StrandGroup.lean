import Canon.Lemmas.Jacobi.Strands.BraidWord.Conjugate
import Canon.Published3.ChordDiagram.StrandGroup

/-!
# The group in which braid words of chord diagrams are multiplied

The group `StrandChord.BraidRep.Semi` of pairs of an invertible series of chord diagrams on `n`
strands and a permutation of the strands is the official group `Published3.StrandGroup`.

## Main results

* `Published3.Links.StrandGroups.semiEquiv`: the two groups are the same.
-/

namespace Published3.Links.StrandGroups

/-- **The groups agree**: the pairs of an invertible series of chord diagrams on `n` strands and a
permutation, with the same product. -/
noncomputable def semiEquiv (R : Type*) [CommRing R] (n : ℕ) :
    StrandChord.BraidRep.Semi R n ≃* StrandGroup R (Fin n) := MulEquiv.refl _

/-- The isomorphism changes neither the series nor the permutation. -/
theorem semiEquiv_apply {R : Type*} [CommRing R] {n : ℕ} (x : StrandChord.BraidRep.Semi R n) :
    semiEquiv R n x = ⟨x.left, x.right⟩ := rfl

end Published3.Links.StrandGroups
