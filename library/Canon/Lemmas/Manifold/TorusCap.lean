import Canon.Lemmas.AlgebraicTopology.CapChain
import Canon.Lemmas.Manifold.TorusPeriods

/-!
# Cap products of the winding cocycles of the torus with the square

On the torus `ℝ² / ℤ²`, the cap product of a `1`-cochain `α` with the cycle of the unit square
is the lower side of the square, taken `α (left side)` times, minus the left side, taken
`α (lower side)` times.  So the cap product of the second winding cocycle with the square is the
lower side, a loop in the first direction, and that of the first winding cocycle is the negative
of the left side, a loop in the second direction.

## Main results

* `Manifold.FlatTorus.capChain_fundamentalCycle`: the cap product of a `1`-cochain with the
  square.
* `Manifold.FlatTorus.capChain_windingCocycleTwo_fundamentalCycle`,
  `Manifold.FlatTorus.capChain_windingCocycleOne_fundamentalCycle`: the cap products of the two
  winding cocycles with the square.
-/

open AlgebraicTopology

namespace Manifold.FlatTorus

/-- **The cap product of a `1`-cochain with the square**: the lower side with the value of the
cochain on the left side as a coefficient, minus the left side with the value on the lower side
as a coefficient. -/
theorem capChain_fundamentalCycle (α : singularCochain (FlatTorus 2) ℤ 1) :
    capChain 1 1 2 α fundamentalCycle =
      α (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 1)) •
          affineChain (projMap 2) ![pt 0 0, pt 1 0] -
        α (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0)) •
          affineChain (projMap 2) ![pt 0 0, pt 0 1] := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_linearCombination_eq_zero _
    fun (φ : singularCochain (FlatTorus 2) ℤ 1) => ?_
  rw [map_sub, linearCombination_capChain_eq_cochainCupAux, ← cochainCup_eq_cochainCupAux,
    linearCombination_cochainCup_fundamentalCycle, map_sub, map_zsmul, map_zsmul, affineChain,
    affineChain, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
    one_smul, smul_eq_mul, smul_eq_mul]
  change φ (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0)) * _ -
    φ (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 1)) * _ -
    (_ * φ (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0)) -
      _ * φ (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 1))) = 0
  ring

/-- The cap product of the second winding cocycle of the torus with the square is the lower
side of the square: a loop in the first direction. -/
theorem capChain_windingCocycleTwo_fundamentalCycle :
    capChain 1 1 2 (windingCocycleTwo ℤ).1 fundamentalCycle =
      affineChain (projMap 2) ![pt 0 0, pt 1 0] := by
  rw [capChain_fundamentalCycle, windingCocycleTwo_left, windingCocycleTwo_lower, one_smul,
    zero_smul, sub_zero]

/-- The cap product of the first winding cocycle of the torus with the square is the negative
of the left side of the square: a loop in the second direction, run backwards. -/
theorem capChain_windingCocycleOne_fundamentalCycle :
    capChain 1 1 2 (windingCocycleOne ℤ).1 fundamentalCycle =
      -affineChain (projMap 2) ![pt 0 0, pt 0 1] := by
  rw [capChain_fundamentalCycle, windingCocycleOne_left, windingCocycleOne_lower, one_smul,
    zero_smul, zero_sub]

end Manifold.FlatTorus
