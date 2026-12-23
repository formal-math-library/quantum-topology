/-
Orientations of the interior given by the signs of the tetrahedra.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.ListOrientation

/-!
# Orientations given by the signs

An orientation of the interior of a listed manifold is given by the signs of the tetrahedra when
at each point it is the class of their chain.  A connected listed manifold whose chain lives on
the sides has one.

## Main definitions and results

* `LowDimensionalTopology.BoundarySign.IsSignOrientation`, `exists_isSignOrientation`.
-/

open AlgebraicTopology Set Topology
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open NormalSurfaces (tetraList)
open NormalSurfaces.Conjugacy (mem_tetrahedraSpace)
open Canon (manifoldInterior)

noncomputable section

namespace LowDimensionalTopology.BoundarySign

variable {c : ℕ × List (List ℕ)} {s : List Bool}

/-- The interior in the manifold. -/
def interiorInclusion (X : Type) [TopologicalSpace X] : C(manifoldInterior 3 X, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- An orientation of the interior that is the class of the chain of the signed tetrahedra. -/
def IsSignOrientation (c : ℕ × List (List ℕ)) (s : List Bool)
    (O : singularChain (manifoldInterior 3 (tetrahedraSpace c)) 3 →
      manifoldInterior 3 (tetrahedraSpace c) → Prop) : Prop :=
  IsOrientation O ∧ MapsOrientation (interiorInclusion (tetrahedraSpace c)) O
    fun z p => HomologousRel {p}ᶜ z (signChain c s)

/-- **The signs orient the interior.** -/
theorem exists_isSignOrientation [ConnectedSpace (tetrahedraSpace c)] (hd : IsTetrahedronList c)
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c))
    (hb : boundsTest (tetraList c) s (sideList c) = true) :
    ∃ O, IsSignOrientation c s O := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (tetrahedraSpace c))
  obtain ⟨k, hk, -⟩ := mem_tetrahedraSpace.1 x.2
  exact exists_isOrientation_signChain hd hM
    (List.ne_nil_of_mem (NormalSurfaces.mem_tetraList.2 ⟨k, hk, rfl⟩)) hb

end LowDimensionalTopology.BoundarySign
