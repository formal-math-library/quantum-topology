import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.CrossingModel

/-!
# A self-crossing over the disc of a crossing circle

A component of a link in crossing position passes twice through the cylinder over the unit disc,
once upwards and once downwards, as two straight strands tilted against each other, and nothing
else of the link enters the cylinder. The unit circle then has linking number zero with the
component, and a full twist in the cylinder changes the crossing of the strands.

## Main definitions

* `Canon.CassonHeegaard.IsCrossingPosition`
-/

noncomputable section

open Canon.CrossingModel

namespace Canon.CassonHeegaard

/-- The component `i` of `L` runs up through the cylinder along the first strand at the parameters
near `t₀` and down along the second at those near `u₀`, and the link meets the cylinder of half
height `3 / 2` only there. -/
structure IsCrossingPosition (m : ℤ) (L : Link) (i : Fin L.numComponents) (t₀ u₀ c : ℝ) : Prop
    where
  sign : m = 1 ∨ m = -1
  pos : 0 < c
  small : c < 1
  first : ∀ z, |z| ≤ 2 → L.curve i (t₀ + c * z / 16) = point m (-(straight z / 2)) z
  second : ∀ z, |z| ≤ 2 → L.curve i (u₀ - c * z / 16) = point m (straight z / 2) z
  meets : ∀ k t, L.curve k t 0 ^ 2 + L.curve k t 1 ^ 2 ≤ 1 → |L.curve k t 2| ≤ 3 / 2 →
    k = i ∧ ∃ j : ℤ, t = t₀ + c * L.curve k t 2 / 16 + j ∨ t = u₀ - c * L.curve k t 2 / 16 + j

end Canon.CassonHeegaard

end
