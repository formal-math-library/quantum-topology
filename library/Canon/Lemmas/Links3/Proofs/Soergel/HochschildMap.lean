import Canon.Lemmas.Soergel.TwoStrandHomology
import Canon.Published3.Soergel.HochschildMap

/-!
# Maps induced on Hochschild cohomology

The map `Soergel.BimoduleComplex.cohomologyMap` which a homogeneous map of bimodules induces in the
computation of the triply graded homology on two strands is the official one.
-/

open Soergel BimoduleComplex

namespace Published3.Links

/-- **Induced maps.** A homogeneous map of bimodules induces the official map on Hochschild
cohomology. -/
theorem cohomologyMap_agreement {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n}
    {s t : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N s t f) {a b a' b' : ℤ}
    (ha : a + s = a') (hb : b + t = b') (j : ℤ) :
    Soergel.BimoduleComplex.cohomologyMap f hf a j b a' b' ha hb =
      Published3.hochschildCohomologyMap hf ha hb j :=
  rfl

end Published3.Links
