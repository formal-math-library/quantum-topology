import Canon.Lemmas.StableMappingClass.RationalLoop.EvenModel
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The dimension of the polynomials of one weight

The polynomials of weight `d` in variables of weights `2, 4, 6, …` have as many dimensions as there
are monomials of that weight.

## Main definitions

* `StableMappingClass.RationalLoop.polynomialPart`: the polynomials of one weight.

## Main results

* `StableMappingClass.RationalLoop.finrank_polynomialPart`: it is the number of monomials.
* `StableMappingClass.RationalLoop.bijective_of_injective_of_rank_le`: an injective map into a
  space of at most that rank is bijective.
-/

noncomputable section

namespace StableMappingClass.RationalLoop

/-- The polynomials of weight `d` in variables of weights `2`, `4`, `6`, …. -/
abbrev polynomialPart (d : ℕ) : Submodule ℚ (MvPolynomial ℕ ℚ) :=
  MvPolynomial.weightedHomogeneousSubmodule ℚ (fun j : ℕ => 2 * (j + 1)) d

/-- The polynomials of a weight as combinations of the monomials. -/
def polynomialPartEquiv (d : ℕ) : polynomialPart d ≃ₗ[ℚ]
    ({s : ℕ →₀ ℕ | Finsupp.weight (fun j : ℕ => 2 * (j + 1)) s = d} →₀ ℚ) :=
  (LinearEquiv.ofEq _ _ (MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported
      _ _ d)).trans
    (AddMonoidAlgebra.supportedEquivFinsupp _)

/-- The dimension is the number of monomials. -/
theorem finrank_polynomialPart (d : ℕ) :
    Module.finrank ℚ (polynomialPart d) = monomialCount d := by
  have := finite_monomial d
  have : Finite {s : ℕ →₀ ℕ | Finsupp.weight (fun j : ℕ => 2 * (j + 1)) s = d} := this
  have := Fintype.ofFinite {s : ℕ →₀ ℕ | Finsupp.weight (fun j : ℕ => 2 * (j + 1)) s = d}
  rw [(polynomialPartEquiv d).finrank_eq, Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card]
  rfl

/-- The polynomials of a weight form a finite dimensional space. -/
theorem finite_polynomialPart (d : ℕ) : Module.Finite ℚ (polynomialPart d) :=
  have := finite_monomial d
  have : Finite {s : ℕ →₀ ℕ | Finsupp.weight (fun j : ℕ => 2 * (j + 1)) s = d} := this
  Module.Finite.equiv (polynomialPartEquiv d).symm

/-- **An injective map into a space of no larger rank is bijective.** -/
theorem bijective_of_injective_of_rank_le {d : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]
    (f : polynomialPart d →ₗ[ℚ] V) (hf : Function.Injective f)
    (hV : Module.rank ℚ V ≤ (monomialCount d : Cardinal)) : Function.Bijective f := by
  have := finite_polynomialPart d
  have : Module.Finite ℚ V :=
    Module.rank_lt_aleph0_iff.1 (hV.trans_lt Cardinal.natCast_lt_aleph0)
  refine ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
    (LinearMap.finrank_le_finrank_of_injective hf) ?_)).1 hf⟩
  rw [finrank_polynomialPart]
  exact_mod_cast (Module.finrank_eq_rank ℚ V).le.trans hV

end StableMappingClass.RationalLoop
