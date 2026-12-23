/-
The topological PBW basis of the h-adic quantized enveloping algebra along a longest word.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.TopologicalBasis
import Canon.Lemmas.QuantumGroup.PBW.Theorem

/-!
# The topological PBW basis of `U_h(𝔤)` along a longest word

For a field `k` of characteristic zero, a parameter `t` with nonzero constant coefficient and a
reduced word `w` of the longest element of the Weyl group, the family `F^(m) K_m H^κ E^(n)` of
`w` is a topological basis of `U_h(𝔤)` over `k⟦X⟧`: the PBW theorem over the field of fractions
of `k⟦X⟧`, where `q = e^{t h}` is not a root of unity, supplies the hypotheses of
`QuantumGroup.UhB.isTopologicalBasis_pbwFamily`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- The family `F^(m) K_m H^κ E^(n)` of a reduced word of the longest element is a topological
basis of `U_h(𝔤)`, for a parameter `t` with nonzero constant coefficient. -/
theorem isTopologicalBasis_pbwFamily_of_isLongestWord (ht : constantCoeff t ≠ 0) {w : List I}
    (hw : C.IsLongestWord w) : Hadic.IsTopologicalBasis k (pbwFamily k C t w) := by
  classical
  have hfin : Finite I := CartanDatum.IsLongestWord.finite C hw
  let _ : Fintype I := Fintype.ofFinite I
  have hC : C.IsFiniteType := CartanDatum.IsLongestWord.isFiniteType C hw
  have hq := qFrac_pow_ne_one k t ht
  obtain ⟨hdeg, -, hE, hF⟩ :=
    Uq.linearIndependent_pbwMonomial (k := FractionRing k⟦X⟧) hC hq hw
  exact isTopologicalBasis_pbwFamily k C t hC hq w hw hE hF hdeg

end UhB

end QuantumGroup
