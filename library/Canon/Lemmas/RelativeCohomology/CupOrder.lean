/-
The two orders of the product of a relative and an absolute cocycle of degree two.
-/
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.StableMappingClass.Recon.Comparison.Supported

/-!
# The order of the factors of a product

The products of a relative and an absolute cocycle of degree two, in the two orders, have the same
value on a relative cycle.

## Main result

* `AlgebraicTopology.linearCombination_cochainCup_comm`
-/

namespace AlgebraicTopology

/-- The products of a relative and an absolute cocycle in the two orders have the same value on a
relative cycle. -/
theorem linearCombination_cochainCup_comm {R : Type*} [CommRing R] {M : Type} [TopologicalSpace M]
    {S : Set M} {z : singularChain M (2 + 2)}
    (hz : singularChainBoundary M (2 + 2) z ∈ singularChainsIn M S 3)
    {x y : singularCochain M R 2} (hx : x ∈ relativeCocycles R M R S 2)
    (hy : singularCoboundary R M R 2 y = 0) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 2 2 y x) z =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 2 2 x y) z := by
  have h := StableMappingClass.cochainCupAux_sub_mem_relativeCoboundaries_of_left
    (LinearMap.mul R R) hx (mem_singularCocycles_iff.2 hy)
  obtain ⟨ζ, hζ, e⟩ := mem_relativeCoboundaries_iff.1 h
  have h0 := linearCombination_eq_zero_of_mem_relativeCochains hζ hz
  rw [← linearCombination_singularCoboundaryTo (R := R), e, linearCombination_sub_cochain,
    show (-1 : ℤ) ^ (2 * 2) = 1 by norm_num, one_smul, sub_eq_zero,
    show (LinearMap.mul R R).flip = LinearMap.mul R R from
      LinearMap.ext₂ fun a b => mul_comm b a] at h0
  exact h0.symm

end AlgebraicTopology
