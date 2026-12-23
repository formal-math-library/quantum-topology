import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Assembly.Core
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Assembly.Reduction

/-!
# Zero surgery on a knotted knot is irreducible

Thin position of the knot and the graphs on a reducing sphere and a level sphere.

## Main results

* `Canon.IsZeroSurgery.isIrreducible_of_not_isUnknotInSphere`
-/

noncomputable section

namespace Canon

/-- Zero surgery on a tame knot that is not unknotted is irreducible. -/
theorem IsZeroSurgery.isIrreducible_of_not_isUnknotInSphere {K : Set SphereThree} {N : Type}
    [TopologicalSpace N] (hN : IsZeroSurgery K N) (hK : IsTameKnot K)
    (hnt : ¬ IsUnknotInSphere K) : IsIrreducible N := by
  by_contra hred
  obtain ⟨L, S, hL, hLu, hS, -⟩ :=
    PropertyR.exists_thin_isMinimal_of_not_isIrreducible hK hnt hN hred
  exact S.not_isMinimal_of_isThin hL hLu hS

end Canon

end
