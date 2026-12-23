/-
Existence of the centered structure of a composite of centered bimodule categories.
-/
import Canon.PrTensor.CenteredComposite

/-!
# Composites of centered bimodule categories: existence

Every presentation of a bimodule category as the relative tensor product of the bimodule
categories of two centered bimodule categories underlies a composite of centered bimodule
categories, the one on `PrTensor.CenteredBimod.ofBimodComposite`.
-/

namespace PrTensor

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}

namespace CenteredBimod

/-- Existence of composites: a presentation `c` of a bimodule category `P` as the composite
of the underlying bimodule categories of `M` and `N` presents `P`, with the composite
centered structure, as the composite of the centered bimodule categories `M` and `N`. -/
noncomputable def Composite.ofBimodComposite (M : CenteredBimod C D) (N : CenteredBimod D E)
    {P : BimodCatB C.toTensCat E.toTensCat}
    (c : BimodCatB.Composite M.toBimodCatB N.toBimodCatB P) :
    Composite M N (CenteredBimod.ofBimodComposite M N c) where
  toComposite := c
  eq_ofBimodComposite := rfl

end CenteredBimod

end PrTensor
