/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.OblomkovRozansky.KnorrerFunctor
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.CrossingRow
import Canon.OblomkovRozansky.KoszulMatrices.Inclusion

/-!
# Straight strands and the crossing of two strands

## Main definitions

* `FurtherTheory.straightStrands n`: the factorization of the straight strands.
* `FurtherTheory.reducedCrossing`: the crossing of two strands on the reduced space.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky

namespace FurtherTheory

/-- The factorization `C_∥ = Φ_n(i_* 𝒪)` of the straight strands, with the inclusion `i` of the
points `(X, g, Y)` where `g` lies in `B`. -/
def straightStrands (n : ℕ) : MixedFactorization (configurationSpace n 2) (potential n) :=
  ((knorrerFunctor n).obj ((Quotient.functor _).obj (reducedStrands n))).as

/-- The factorization of the Koszul matrix `[g₂₁ y₁₂ / Δ | g₁₁ (x₁₁ - x₂₂) + g₂₁ x₁₂]` on the
reduced space of two strands, with `Δ = det g`. -/
def reducedCrossing : MixedFactorization (reducedSpace 2) fun z => -reducedPotential 2 z :=
  strictKoszul (ι := Root 2 1) (ρ := crossingAction)
    (a := fun _ z => z.g.val 1 0 * z.Y 0 1 / z.g.val.det)
    (b := fun _ z => z.g.val 0 0 * (z.X 0 0 - z.X 1 1) + z.g.val 1 0 * z.X 0 1)
    crossingAction_rational (fun _ => crossingLeft_mem) (fun _ => crossingRight_mem)
    crossingLeft_smul crossingRight_smul crossingLeft_mul_crossingRight

end FurtherTheory

end
