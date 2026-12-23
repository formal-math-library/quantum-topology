/-
The multiplicities of the members of a compatible collection.
-/
import Canon.MarkedSurface.BandGraph.Collection

/-!
# Multiplicities in a compatible collection

A compatible collection `C` of arcs and essential loops is used as a function: `C c` says how often
the class `c` of an arc or loop occurs in it.
-/

open scoped Manifold

namespace MarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {M : Finset S}

/-- The value `C c` is the multiplicity of the arc or essential loop `c` in the collection `C`. -/
instance CompatibleCollection.instFunLike :
    FunLike (CompatibleCollection I M) (Arc I M ⊕ EssentialLoop I M) ℕ where
  coe C := C.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

end MarkedSurface
