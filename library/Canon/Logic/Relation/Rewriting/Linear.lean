import Canon.Algebra.Module.LinearRewriting

namespace LinearReductionRule

variable {R V I : Type*} [Ring R]

/-- The set `V_irr ⊆ V` of irreducible elements for a family of `R`-linear reduction rules
`Sᵢ : vᵢ → Σ r v` on `V`: an element `X ∈ V` is irreducible if none of the rules applies to it,
that is `X ≠ vᵢ` for every `i` (for `R` nontrivial a rule `vᵢ → ρ` applies to `X ∈ V` exactly
when `X = vᵢ`).
Not claimed: that `V_irr` is nonempty, or, for terminal rules, that `V_irr` spans
`RV / R(Sᵢ, i ∈ I)`. Nor is it claimed here that `X ∈ V_irr` iff the basis vector of `X` is
irreducible in `RV` (true for `R` nontrivial, false over the zero ring), or that the irreducible
elements of `RV` are the span of `V_irr`; neither is part of this definition.
See more: Sikora–Westbury, Confluence theory for graphs, §2.1 (unnumbered, prose), p. 6.
Catalogue: qt-def-normal-form-rewriting-theory. -/
def irreducibles (S : I → LinearReductionRule R V) : Set V :=
  {X | ∀ i, X ≠ (S i).lhs}

end LinearReductionRule
