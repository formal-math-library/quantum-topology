import Canon.Lemmas.MainEquivalence.Deformations.Proofs.FullRepresentations
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor

/-!
# Maps of sheaves of representations

The sheaves of representations on the classifying stack of an affine group scheme have no other maps
in degree zero than those of the representations.

## Main result

* `SatakeTheory.MainEquivalence.IsRealisation.full_sheaves`
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- **Maps of sheaves of representations** are maps of representations. -/
theorem IsRealisation.full_sheaves {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {Z : Prestack k}
    {η : classifyingPoints k H ⟶ Z.obj} {G : _}
    (hG : IsRealisation η G) : hG.sheaves.Full :=
  have := quasicategory_dgAlgebra k
  full_repSheaves (hm := isCoCartesianFamily_moduleFamilyProj k) hG.isSymMon hG.isEquivalence

end SatakeTheory.MainEquivalence
