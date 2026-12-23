/-
Steps between the sides of a based three-manifold which are at rest about the tube of a knot.
-/
import Canon.Knot.Tube
import Canon.Lemmas.FurtherTheory.FloerNaturality.BasedIsotopy
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.Proofs.SideFunctor

/-!
# Steps off a tube

Between two sides that leave the closed tube of a knot in the part above, a step off the tube is a
bend or an isotopy that fixes the basepoint and the points near the tube. The Morse functions of the
two sides have a given germ about the tube, so that another solid torus can take its place.

## Main definition

* `RefinedNotions.IsTubeStep`: the steps.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace RefinedNotions

open FloerAnalysis FurtherTheory.FloerNaturality

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}

/-- A step from the side `U` to the side `V`, both below the closed tube of `T` for Morse functions
with the germ of `f` about it: a bend in a chart off the tube and the basepoint, or an isotopy that
fixes the basepoint and moves nothing near the tube. -/
def IsTubeStep (f : X.carrier → ℝ) (T : Knot.Tube K) (U V : BasedSide X) : Prop :=
  U.IsBelow f T.closedTube ∧ V.IsBelow f T.closedTube ∧
    ((∃ ψ, IsBendIn ψ U.carrier V.carrier ∧
        Disjoint ψ.source (insert X.basepoint T.closedTube)) ∨
      ∃ (L : Set X.carrier) (Ψ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier), IsClosed L ∧
        Disjoint L T.closedTube ∧ IsIsotopyOn L {X.basepoint} Ψ ∧ Ψ 1 '' U.carrier = V.carrier)

end RefinedNotions

end
