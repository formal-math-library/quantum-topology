/-
The topology on the representations of a group in `SU(2)` is induced from the product topology.
-/
import Canon.SU2Rep.RepSpace

/-!
# The topology of pointwise convergence on representations in `SU(2)`

`SU2Rep.homTopology Γ` is the coarsest topology for which every evaluation is continuous.

* `SU2Rep.isInducing_homTopology`: it is the topology induced from the product topology on the
  functions `Γ → SU(2)`.
-/

open Matrix

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

/-- The topology of pointwise convergence on the representations of `Γ` in `SU(2)` is induced by
the inclusion into the functions `Γ → SU(2)` with the product topology. -/
theorem isInducing_homTopology :
    @Topology.IsInducing _ _ (homTopology Γ) _
      fun (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ) => ρ γ := by
  refine @Topology.IsInducing.mk _ _ (homTopology Γ) _ _ ?_
  simp only [homTopology, Pi.topologicalSpace, induced_iInf, induced_compose]
  rfl

end SU2Rep
