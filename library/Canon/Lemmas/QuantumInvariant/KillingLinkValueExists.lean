/-
Every framed link has a value of the invariant of a representation of a simple Lie algebra.
-/
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Lie.SimpleCartanDatum
import Canon.Lemmas.QuantumInvariant.KillingLinkValue
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The invariant of a representation of a simple Lie algebra exists

A simple Lie algebra over `ℂ` has Chevalley generators of the type of a Cartan datum
(`LieAlgebra.IsSimple.exists_basis_cartanDatum`) and every framed link is the framed closure of a
braid word, so `QuantumInvariant.IsKillingWordValue` holds of some power series for every link.

## Main results

* `QuantumInvariant.IsKillingWordValue.exists_of_isSimple`: existence.
-/

open scoped Manifold

noncomputable section

namespace QuantumInvariant

open QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The invariant exists**: for a representation of a simple Lie algebra over `ℂ` every framed
link in the 3-sphere has a value. -/
theorem IsKillingWordValue.exists_of_isSimple {g : Type} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃ x, IsKillingWordValue ρ L x := by
  obtain ⟨r, 𝔥, b, C, hb, hC, hC', hr⟩ := LieAlgebra.IsSimple.exists_basis_cartanDatum ℂ g
  obtain ⟨w₀, hw₀⟩ := (CartanDatum.exists_isLongestWord_iff C).2 hC
  obtain ⟨-, -, ψ, -, -, hE, hF, hH⟩ :=
    (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ ⟨0, hr⟩).2
  obtain ⟨n, w, e, hw⟩ := L.exists_isFramedClosure
  obtain ⟨x, hx⟩ := IsKillingWordValue.exists_ofPowerSeries_trace_eq ρ ψ hC w₀ w
    (UhB.rootK ℂ C (UhB.killingParameter b C ⟨0, hr⟩) (-C.twoRho) :
      UhB ℂ C (UhB.killingParameter b C ⟨0, hr⟩))
  exact ⟨x, r, 𝔥, b, C, hb, hC, hC', w₀, hw₀, ⟨0, hr⟩, ψ, ⟨hE, hF, hH⟩, n, w, e, hw, hx⟩

end QuantumInvariant
