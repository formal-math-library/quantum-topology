import Canon.Manifold3.FiniteType.Filtrations.Proofs.OddFiltration
import Canon.Manifold3.FiniteType.Filtrations.Statements
import Canon.FurtherTheorems.HomologySphereFiltration.Proofs
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.FiltrationZero

/-!
# The odd steps of the filtration by Y-graphs: proof

The odd steps of the rational filtration are those of the filtration by the standard Y-graphs in the
handlebody.  The integral form, on the `Y`-equivalence of the spheres themselves to the 3-sphere, is
proved by the calculus of tree claspers.

## Main results

* `Manifold3.yFiltration_two_mul_add_one_eq_proved`
-/

noncomputable section

namespace Manifold3

open Canon Canon.BraidGroup Manifold Metric

/-- `Y_{2n+1} = Y_{2n+2}` in the chain `Y_0 = ℚℳ ⊇ Y_1 ⊇ ⋯` on the rational span of integral
homology spheres; and, from `n = 1` on, an integral homology sphere that is `Y_{2n+1}`-equivalent to
the 3-sphere is `Y_{2n+2}`-equivalent to it.

Route: the surjection of trivalent graphs onto the graded pieces (Goussarov, Habiro; Ohtsuki's
Problems, §10.3) is `Canon.BraidGroup.yGraphFiltration_le_span_matchingBracket`, with no matching
for an odd number of slots (`Canon.BraidGroup.yGraphFiltration_odd_le`); it applies as insertions
respect the weight (`Canon.BraidGroup.respectsWeight`) and span the filtration
(`Canon.yGraphFiltration_le_span_insertionBrackets`). The reverse inclusion is
`Canon.antitone_yGraphFiltration`; that step zero is everything is
`Canon.yGraphFiltration_zero_eq_top`. Departure: pure braids with Borromean insertions replace
clasper calculus; `Clasper.map_yFiltration_eq` moves the equality to embedded Y-claspers.  The
clause on the spheres themselves, which the source takes from Habiro's calculus of claspers, is
`FurtherTheorems.HomologySphereFiltration.ydEquivalent_sphere_of_ydEquivalent_sphere_proved`. -/
theorem yFiltration_two_mul_add_one_eq_proved (n : ℕ) :
    yFiltration ℚ 0 = ⊤ ∧ (∀ k, yFiltration ℚ (k + 1) ≤ yFiltration ℚ k) ∧
      yFiltration ℚ (2 * n + 1) = yFiltration ℚ (2 * n + 2) ∧
      (1 ≤ n → ∀ M : OrientedManifold.{0} (𝓡 3), IsIntegralHomologySphere (𝓡 3) M.carrier →
        YdEquivalent (2 * n + 1) M
          ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphereOrientation 3⟩ →
        YdEquivalent (2 * n + 2) M
          ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphereOrientation 3⟩) := by
  have hinj := Finsupp.mapDomain_injective (M := ℚ) HomologySphereClass.otherEquiv.injective
  refine ⟨Submodule.map_injective_of_injective
      (f := Finsupp.lmapDomain ℚ ℚ HomologySphereClass.otherEquiv) hinj ?_, fun k => ?_,
    yFiltration_two_mul_add_one_eq_add_two n, fun hn M hM h =>
    (FurtherTheorems.HomologySphereFiltration.ydEquivalent_sphere_of_ydEquivalent_sphere_proved
      (n + 1) (Nat.lt_succ_of_le hn)).1 M hM h⟩
  · rw [Clasper.map_yFiltration_eq, yGraphFiltration_zero_eq_top, Submodule.map_top,
      eq_comm, LinearMap.range_eq_top]
    exact Finsupp.mapDomain_surjective HomologySphereClass.otherEquiv.surjective
  · refine (Submodule.map_le_map_iff_of_injective
      (f := Finsupp.lmapDomain ℚ ℚ HomologySphereClass.otherEquiv) hinj _ _).1 ?_
    simpa only [Clasper.map_yFiltration_eq] using antitone_yGraphFiltration (Nat.le_succ k)

end Manifold3

end
