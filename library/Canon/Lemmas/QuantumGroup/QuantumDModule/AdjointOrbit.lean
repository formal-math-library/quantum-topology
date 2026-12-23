/-
The locally finite part of a Hopf algebra consists of the elements with finite-dimensional orbits.
-/
import Canon.Lemmas.Hopf.AdjointOrbit
import Canon.QuantumGroup.QuantumDModule.LocallyFinitePart

/-!
# The orbits in the locally finite part

The locally finite part of a Hopf algebra is defined by stable subspaces of finite dimension. It
consists of the elements whose orbits under the adjoint action span such a subspace.

## Main results

* `Hopf.mem_locallyFinitePart_iff`.
-/

namespace Hopf

/-- An element `x` of a Hopf algebra `U` lies in the locally finite part exactly if `ad(U) x` is
finite-dimensional: the elements `∑ a₍₁₎ x S(a₍₂₎)`, for all `a`, span a space of finite
dimension. -/
theorem mem_locallyFinitePart_iff {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {x : U} :
    x ∈ (locallyFinitePart k U).1 ↔
      FiniteDimensional k (Submodule.span k (Set.range fun a : U => adjoint k a x)) :=
  HopfAlgebra.mem_adLocallyFinitePart_iff

end Hopf
