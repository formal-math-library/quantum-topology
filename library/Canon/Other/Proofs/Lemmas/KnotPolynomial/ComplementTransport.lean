import Canon.Other.Proofs.Knot.Concordance.KnotInHomologySphere
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AlexanderTransport
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Alexander polynomials depend on the complement of the knot only

A homeomorphism between the complements of two knots carries the Alexander polynomials of the one
to those of the other.

## Main results

* `Canon.IsAlexanderPolynomialIn.of_homeomorph_compl`
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon

universe u

/-- Knots with homeomorphic complements have the same Alexander polynomials. -/
theorem IsAlexanderPolynomialIn.of_homeomorph_compl {Y Y' : Type u} [TopologicalSpace Y]
    [TopologicalSpace Y'] {K : Set Y} {K' : Set Y'} {Δ : ℤ[T;T⁻¹]}
    (h : IsAlexanderPolynomialIn Y K Δ) (φ : {y : Y // y ∉ K} ≃ₜ {y : Y' // y ∉ K'}) :
    IsAlexanderPolynomialIn Y' K' Δ := by
  obtain ⟨x, t, ht, hord⟩ := h
  let ψ := MulEquiv.ofBijective (FundamentalGroup.map ⟨φ, φ.continuous⟩ x)
    (show Function.Bijective (FundamentalGroup.map ⟨φ, φ.continuous⟩ x) from
      (FundamentalGroupoidFunctor.equivOfHomotopyEquiv φ.toHomotopyEquiv).fullyFaithfulFunctor
        |>.map_bijective _ _)
  refine ⟨φ x, ψ t, (Subgroup.eq_top_iff' _).2 fun a => ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ a
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1
      (ht ▸ Subgroup.mem_top (Abelianization.of (ψ.symm g)) :
        Abelianization.of (ψ.symm g) ∈ Subgroup.zpowers (Abelianization.of t))
    refine ⟨i, ?_⟩
    have e := congrArg (Abelianization.map ψ.toMonoidHom) hi
    rw [map_zpow, Abelianization.map_of, Abelianization.map_of] at e
    show Abelianization.of (ψ t) ^ i = Abelianization.of g
    simpa using e
  · unfold IsGroupAlexanderPolynomial IsModuleOrder at hord ⊢
    rwa [AlexanderModule.fittingIdeal_mulEquiv ψ t]

end Canon

end
