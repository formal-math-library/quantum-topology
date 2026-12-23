/-
Invertible cabling spaces.
-/
import Canon.Manifold3.DehnFilling
import Canon.TopManifold.SimplicialVolume
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# Invertible cabling spaces

* `Manifold3.IsInvertibleCablingSpace S T`: the pair of a compact oriented 3-manifold `S` with
  toral boundary and a boundary torus `T` is an invertible cabling space: `S` has simplicial
  volume zero, and some Dehn filling of it along boundary components other than `T` is the
  product of `T` with the interval.
-/

open Set TopManifold

namespace Manifold3

universe u

/-- `IsInvertibleCablingSpace S T` says that `(S, T)` is an **invertible cabling space**:

* `S` is a compact 3-manifold with boundary, every component of whose boundary is a torus, and
  `T` is one of these components;
* `S` is orientable and its simplicial volume `‖[S, ∂S]‖` is zero: some orientation of the
  interior has simplicial volume zero;
* boundary components `U i` other than `T`, possibly none, can be Dehn filled along some slopes
  so that the result is homeomorphic to `T × [0, 1]`.

See more: detcherry-kalfagianni-gromov-norm p.23; detcherry-kalfagianni-gromov-norm p.23
Convention: manifolds are topological and orientations are integral orientations of the interior; the simplicial volume does not depend on the orientation chosen, so one orientation of volume zero is asked for. The filled components may be none, as when S itself is the product of T and the closed unit interval. The relation is false when S is not such a manifold or T is not a component of its boundary. -/
def IsInvertibleCablingSpace (S : Type u) [TopologicalSpace S] (T : Set S) : Prop :=
  IsTopologicalManifold 3 S ∧ CompactSpace S ∧
    (∀ x ∈ boundary 3 S,
      Nonempty (connectedComponentIn (boundary 3 S) x ≃ₜ Circle × Circle)) ∧
    (∃ x ∈ boundary 3 S, T = connectedComponentIn (boundary 3 S) x) ∧
    (∃ μ : ROrientation ℤ 3 ↥(manifoldBoundary 3 S)ᶜ, simplicialVolume μ = 0) ∧
    ∃ (ι : Type) (_ : Finite ι) (U : ι → Set S) (c : ι → Circle → S),
      (∀ i, U i ≠ T) ∧ IsDehnFilling S U c (↥T × unitInterval)

end Manifold3
