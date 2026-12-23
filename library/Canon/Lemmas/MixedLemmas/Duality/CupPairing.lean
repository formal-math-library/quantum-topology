/-
Integral duality and the rational cup pairing.
-/
import Canon.Lemmas.Duality.Oriented.EndPages
import Canon.Lemmas.Knot.HalfSolvable.RationalCochains
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.MixedLemmas.Duality.Basic

/-!
# Integral duality and the rational cup pairing

The cup pairing of rational cocycles with an integral cocycle dual to a cycle is their value on this
cycle.

## Main results

* `MixedLemmas.Duality.IsDual.cupPairing_eq`.
-/

open AlgebraicTopology Set

noncomputable section

namespace MixedLemmas.Duality

variable {M : Type} [TopologicalSpace M] [T2Space M] {n p q : ℕ}
  {O : singularChain M n → M → Prop} {W : Set M} {α : singularCochain M ℤ q}
  {z : singularChain M p}

omit [T2Space M] in
/-- An integral cocycle dual to a cycle is a rational cocycle with compact support. -/
theorem IsDual.ratCochain_mem (h : IsDual O W p q α z) :
    ratCochain α ∈ compactSupportCocycles W q := by
  obtain ⟨K, hK, hKW, hα, -⟩ := h
  refine mem_compactSupportCocycles.2
    ⟨⟨K, hK, hKW, (mem_relativeCochains_iff_isVanishingOn.1 hα.1).ratCochain⟩, ?_⟩
  rw [← ratCochain_singularCoboundary, show singularCoboundary ℤ M ℤ q α = 0 from hα.2]
  exact funext fun σ => Int.cast_zero

/-- **The pairing with a dual cocycle** is the value on the cycle. -/
theorem IsDual.cupPairing_eq (h : IsDual O W p q α z) (hO : IsOrientation O) (hW : IsOpen W)
    (hpq : p + q = n) {ψ : singularCochain M ℚ p} (hψ : ψ ∈ cocyclesOn W p) :
    Oriented.cupPairing O W ψ (ratCochain α) = Finsupp.linearCombination ℤ ψ z := by
  have hc := (mem_compactSupportCocycles.1 h.ratCochain_mem).2
  obtain ⟨K, hK, hKW, hα, μ, hμW, hμ, w, hw, hwα⟩ := h
  rw [Oriented.cupPairing_eq hO hW hpq hψ hc hK hKW
    (mem_relativeCochains_iff_isVanishingOn.1 hα.1).ratCochain hμW hμ,
    ← linearCombination_eq_of_boundary_eq_sub hψ hw hwα, linearCombination_capChain]
  refine congrArg (fun f => Finsupp.linearCombination ℤ f μ) (funext fun σ => ?_)
  rw [cochainCupAux_apply]
  simp [ratCochain, mul_comm]

end MixedLemmas.Duality
