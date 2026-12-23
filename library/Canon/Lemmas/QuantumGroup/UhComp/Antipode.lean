/-
The antipode axioms of the h-adic quantum group with a parameter for each component.
-/
import Canon.Hadic.Antipode
import Canon.Lemmas.QuantumGroup.UhComp.Hopf

/-!
# The antipode of the quantum group `UhComp.ofSeries`

The antipode of `QuantumGroup.UhComp.ofSeries k C t` is an antipode in the sense of
`Hadic.IsAntipode` for its coproduct and its counit: the bialgebra axioms, the two halves of the
antipode axiom and bijectivity, all proved in `Canon.Lemmas.QuantumGroup.UhComp.Hopf`, are collected
here. -/

open PowerSeries

namespace QuantumGroup.UhComp.ofSeries

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I)
  (t : C.Component → k⟦X⟧)

/-- The antipode of the quantum group `UhComp.ofSeries k C t` is an antipode for its coproduct and
its counit: these satisfy the bialgebra axioms, the antipode axiom holds and the antipode is
bijective. -/
theorem isAntipode_antipode :
    Hadic.IsAntipode k (comul k C t) (counit k C t) (antipode k C t) :=
  ⟨isBialgebra k C t, fun x => ⟨antipodeMulLeft_comul k C t x, antipodeMulRight_comul k C t x⟩,
    antipode_bijective k C t⟩

end QuantumGroup.UhComp.ofSeries
