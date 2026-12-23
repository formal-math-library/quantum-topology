import Canon.Manifold3.FiniteType.Filtrations.Statements
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.AsTransfer
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.DegreeComparison
import Canon.Bridge.Proofs.Manifold3.YFiltration.Straight

/-!
# Ohtsuki's degree `3 n` and the Y-graph degree `2 n`: proof

## Main results

* `Manifold3.asFiltration_three_mul_eq_yFiltration_two_mul_proved`
-/

noncomputable section

namespace Manifold3

/-- `F^as_{3n} = F^Y_{2n}` for the rational span of integral homology spheres.

Route: one inclusion is the leaf argument (Garoufalidis–Goussarov–Polyak; Habiro),
`Canon.algebraicallySplitFiltration_le_yGraphFiltration`. For the converse the odd steps by Y-graphs
are trivial, as Garoufalidis and Levine showed for blinks
(`Canon.yGraphFiltration_two_mul_add_one_eq`); the graded piece of the degree `2 n` is spanned by
trivalent configurations, each a combination of brackets of `3 n` components
(`Canon.yGraphFiltration_two_mul_le_sup`); and a deep step lies in the step `3 n` by split links
(`Canon.BraidGroup.yGraphFiltration_two_mul_le_algebraicallySplitFiltration`).
Departure: the source passes through the filtration by blinks of Garoufalidis and Levine; here the
two filtrations are compared directly, and pure braids with rings and twist circles replace clasper
calculus; `Manifold3.map_asFiltration_eq` and `Clasper.map_yFiltration_eq` move the equality. -/
theorem asFiltration_three_mul_eq_yFiltration_two_mul_proved (n : ℕ) :
    asFiltration ℚ (3 * n) = yFiltration ℚ (2 * n) := by
  refine Submodule.map_injective_of_injective
    (f := Finsupp.lmapDomain ℚ ℚ HomologySphereClass.otherEquiv)
    (Finsupp.mapDomain_injective HomologySphereClass.otherEquiv.injective) ?_
  rw [map_asFiltration_eq, Clasper.map_yFiltration_eq]
  exact Canon.algebraicallySplitFiltration_three_mul_eq n

end Manifold3
