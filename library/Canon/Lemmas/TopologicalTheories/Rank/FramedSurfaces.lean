/-
What the rank argument uses of a framed surface.
-/
import Canon.TopManifold.FramedSurface

/-!
# Parts of a framed surface

The rank argument takes the type and the loops of a framed surface only through these lemmas, and
builds framed surfaces of depth zero only by the last one.

## Main results

* `FarTopology.Rank.exists_isOfType_of_isFramedSurface`, `FarTopology.Rank.map_mem_of_isFramedSurface`.
* `FarTopology.Rank.isFramedDerivedSurface_zero`: a surface with a tube has depth zero.
-/

open Topology TopManifold

namespace FarTopology.Rank

variable {W : Type*} [TopologicalSpace W] {S : Set W}

/-- A framed surface is a closed surface of some genus. -/
theorem exists_isOfType_of_isFramedSurface {N : ∀ x : W, Subgroup (FundamentalGroup W x)}
    (h : IsFramedSurface N S) : ∃ g : ℕ, Surface.IsOfType S g 0 0 :=
  h.1

/-- The loops on a framed surface lie in its family of subgroups. -/
theorem map_mem_of_isFramedSurface {N : ∀ x : W, Subgroup (FundamentalGroup W x)}
    (h : IsFramedSurface N S) (x : S) (γ : FundamentalGroup S x) :
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, W)) x γ ∈ N x :=
  h.2.2 x ⟨γ, rfl⟩

/-- A closed surface with an open tube is a framed surface of depth zero. -/
theorem isFramedDerivedSurface_zero (hS : ∃ g : ℕ, Surface.IsOfType S g 0 0)
    (hν : ∃ ν : S × EuclideanSpace ℝ (Fin 2) → W, IsOpenEmbedding ν ∧ ∀ s : S, ν (s, 0) = s) :
    IsFramedDerivedSurface 0 S :=
  ⟨hS, hν, fun _ => le_top.trans_eq (derivedSeries_zero _).symm⟩

end FarTopology.Rank
