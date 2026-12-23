import Canon.Lemmas.Soergel.Symmetrizer.RightKill

/-!
# The family of symmetrizers of a tower

A tower of symmetrizers (`Soergel.KTower`) is a family of symmetrizers (`Soergel.KFamily`): the
complexes of a tower kill the bimodules of the crossings on the left by construction and on the
right by `Soergel.KTower.contractible_tensor_soergel`, so they absorb the crossings on both
sides.

## Main definitions

* `Soergel.KTower.toKFamily`: the family of symmetrizers of a tower.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k]

/-- The family of symmetrizers of a tower: the same complexes, which absorb the crossings on both
sides because they kill the bimodules of the crossings on both sides. -/
def KTower.toKFamily (T : KTower k) : KFamily k where
  K := T.K
  rightFree l := (T.rightFree l).upToHtpy
  zero := T.zero
  one := T.one
  absorbL_pos := T.htpyEquiv_positiveEH_tensor
  absorbL_neg := T.htpyEquiv_negativeEH_tensor
  absorbR_pos := T.htpyEquiv_tensor_positiveEH
  absorbR_neg := T.htpyEquiv_tensor_negativeEH
  grow := T.grow

/-- If there is a tower of symmetrizers, there is a family of symmetrizers. -/
theorem KTower.nonempty_kFamily (h : Nonempty (KTower k)) : Nonempty (KFamily k) :=
  h.map KTower.toKFamily

end Soergel
