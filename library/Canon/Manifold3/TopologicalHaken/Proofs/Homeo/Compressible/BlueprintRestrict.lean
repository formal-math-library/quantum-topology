/-
Blueprints restricted to a part of the core.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Blueprint

/-!
# Parts of blueprints

An open and closed part of the core keeps the orientation, the labels of its components and their
colours.

## Main definitions

* `LowDimensionalTopology.subInteriorMap`, `LowDimensionalTopology.Blueprint.restrict`.
-/

open AlgebraicTopology Set Topology
open Canon (manifoldInterior)

noncomputable section

namespace LowDimensionalTopology

variable {K : Type} [TopologicalSpace K]

/-- The interior of an open part inside the interior. -/
def subInteriorMap {S : Set K} (hS : IsOpen S) :
    C(manifoldInterior 3 S, manifoldInterior 3 K) where
  toFun x := ⟨x.1.1, (Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff
    (@IsOpenEmbedding.toOpenPartialHomeomorph _ _ _ _ Subtype.val hS.isOpenEmbedding_subtypeVal
      ⟨x.1⟩) (mem_univ x.1)).1 x.2⟩
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The interior of an open part is open in the interior. -/
theorem isOpenEmbedding_subInteriorMap {S : Set K} (hS : IsOpen S) :
    IsOpenEmbedding (subInteriorMap hS) :=
  .of_comp _ Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
    (hS.isOpenEmbedding_subtypeVal.comp Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal)

namespace Blueprint

variable {V ι : Type}

/-- The blueprint on an open part of the core, with some of the labels and given pairs. -/
def restrict (P : Blueprint K V ι) {S : Set K} (hS : IsOpen S) (p : V → Prop)
    (G : Multiset ({v // p v} × {v // p v})) : Blueprint S {v // p v} ι where
  orient := pullbackOrientation (subInteriorMap hS) P.orient
  vert v := Subtype.val ⁻¹' P.vert v
  colour v := P.colour v
  edges := G

end Blueprint

end LowDimensionalTopology
