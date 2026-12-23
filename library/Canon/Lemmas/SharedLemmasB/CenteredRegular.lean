import Canon.Lemmas.SharedLemmasB.BimoduleCells.CompactEquivalence
import Canon.PrTensor.Centered

/-!
# The identity centered bimodule category on compact objects

The identity 2-morphism of a central algebra, `PrTensor.CenteredBimod.regular`, is the algebra as a
bimodule category over itself with the half-braidings of its central structure. When the algebra is
compactly generated, the bimodule category of its compact objects is the identity 1-morphism
`HigherFusion.BimodCatC.regular` of the tensor category of compact objects, which has no centered
structure.

## Main results

* `SharedLemmasB.compactBimod_centered_regular`
-/

universe u

open PrTensor HigherFusion HigherFusion.IsInvertibleBraidedCategory

namespace SharedLemmasB

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- The compact objects of the identity centered bimodule category of a central algebra form the
identity bimodule category of the compact objects of the algebra. -/
theorem compactBimod_centered_regular (C : CentralAlg A B) (hC : IsTensor C.toTensCat) :
    compactBimod hC hC (CenteredBimod.regular C).toBimodCatB (isCompactBimod_regular hC) =
      BimodCatC.regular (compactTensor C.toTensCat hC) :=
  rfl

end SharedLemmasB
