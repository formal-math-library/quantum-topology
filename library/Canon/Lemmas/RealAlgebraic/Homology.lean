/-
Homology of compact real algebraic sets.
-/
import Canon.Lemmas.RealAlgebraic.AlgebraicSet
import Canon.Lemmas.SingularCohomology.CompactRetractFinite

/-!
# Homology of compact real algebraic sets

A compact real algebraic set is a retract of a neighbourhood, so its homology is of finite type.

## Main results

* `RealAlgebraic.exists_isHomologyFinite_zeroSet`.
-/

open Set AlgebraicTopology

namespace RealAlgebraic

/-- **A compact real algebraic set has homology of finite type.** -/
theorem exists_isHomologyFinite_zeroSet {n : ℕ} (P : Finset (MvPolynomial (Fin n) ℝ))
    (h : IsCompact {x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0}) :
    ∃ N, IsHomologyFinite ↥{x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0} N := by
  obtain ⟨U, hU, hAU, r, hr, hrm, hrid⟩ := isNbhdRetract_zeroSet P
  exact exists_isHomologyFinite_of_retraction h hU hAU
    ⟨fun p => ⟨r p, hrm p.2⟩, hr.domRestrict.subtype_mk _⟩ fun p => Subtype.ext (hrid p.2)

end RealAlgebraic
