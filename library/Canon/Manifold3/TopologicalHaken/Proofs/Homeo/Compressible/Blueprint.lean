/-
Blueprints: oriented cores with labelled boundary components and the graph of the bands.
-/
import Canon.Lemmas.LowDimensionalTopology.Topology.OrientationSign
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscSystem

/-!
# Manifolds built by bands

An oriented core with labelled boundary components and a multiset of pairs of labels is a
blueprint.  A coloured oriented manifold is built from it when it has a system of discs whose
core is the core, with the same orientation, with the colours of the labels, and whose bands join
the labels of the pairs.  Reassembly slides the pairs and removes balls that have one band.

## Main definitions

* `LowDimensionalTopology.interiorMap`: a homeomorphism on the interiors.
* `LowDimensionalTopology.Blueprint`, `LowDimensionalTopology.Blueprint.IsBuilt`.

## Main results

* `LowDimensionalTopology.DiscSystem.coreInteriorMap_injective`: the interior of a core is in the interior.
-/

open AlgebraicTopology Set Topology
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism on the interiors. -/
def interiorMap (h : X ≃ₜ Y) : C(manifoldInterior 3 X, manifoldInterior 3 Y) where
  toFun x := ⟨h x, (Canon.image_manifoldInterior h).subset (mem_image_of_mem h x.2)⟩
  continuous_toFun := (h.continuous.comp continuous_subtype_val).subtype_mk _

namespace DiscSystem

variable (D : DiscSystem X) (hX : IsTopologicalManifoldWithBoundary 3 X)

/-- The interior of the core inside the interior. -/
def coreInteriorMap : C(manifoldInterior 3 D.core, manifoldInterior 3 X) where
  toFun x := ⟨x.1.1, not_not.1 fun h => (D.mem_manifoldBoundary_core_iff hX).2 (Or.inl h) x.2⟩
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- It is injective. -/
theorem coreInteriorMap_injective : Function.Injective (D.coreInteriorMap hX) := fun x y h =>
  Subtype.ext (Subtype.ext (congrArg (fun z : manifoldInterior 3 X => (z : X)) h))

end DiscSystem

/-- An oriented core with labelled boundary components, a colour of each label, and bands as
pairs of labels. -/
structure Blueprint (K V ι : Type) [TopologicalSpace K] where
  /-- The orientation of the core. -/
  orient : singularChain (manifoldInterior 3 K) 3 → manifoldInterior 3 K → Prop
  /-- The boundary component of a label. -/
  vert : V → Set K
  /-- The colour of a label. -/
  colour : V → ι
  /-- The pairs joined by bands. -/
  edges : Multiset (V × V)

namespace Blueprint

variable {K V ι : Type} [TopologicalSpace K] (P : Blueprint K V ι)

/-- The core is compact and oriented and the labels name its boundary components. -/
structure IsProper : Prop where
  /-- The core is compact. -/
  compactSpace : CompactSpace K
  /-- It is a manifold. -/
  isManifold : IsTopologicalManifoldWithBoundary 3 K
  /-- It is oriented. -/
  isOrientation : IsOrientation P.orient
  /-- The labelled sets make up the boundary. -/
  isColouring : IsBoundaryColouring P.vert
  /-- They are connected. -/
  isConnected : ∀ v, IsConnected (P.vert v)
  /-- A pair has one colour. -/
  colour_eq : ∀ e ∈ P.edges, P.colour e.1 = P.colour e.2

/-- **The manifold is built from the blueprint**: a system of discs has this core with this
orientation and these colours, and its bands join the labels of the pairs. -/
def IsBuilt (hX : IsTopologicalManifoldWithBoundary 3 X)
    (O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop)
    (col : ι → Set X) : Prop :=
  ∃ (D : DiscSystem X) (φ : K ≃ₜ D.core) (g : Fin D.num → V × V),
    HasOrientationSign ((D.coreInteriorMap hX).comp (interiorMap φ)) P.orient O 1 ∧
    (∀ v, φ '' P.vert v ⊆ D.coreColour col (P.colour v)) ∧
    P.edges = (Finset.univ : Finset (Fin D.num)).val.map g ∧
    ∀ i (z : CylinderPush.Disc) (s : Bool), ∃ x ∈ P.vert (if s then (g i).1 else (g i).2),
      (φ x : X) = D.band (i, z, if s then 1 else -1)

end Blueprint

end LowDimensionalTopology
